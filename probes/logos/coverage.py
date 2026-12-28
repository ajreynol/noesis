#!/usr/bin/env python3
"""Measure what the proven checks cover on directories of SMT-LIB files.

The `coverage` mode of each runner builds its integration and then starts this script:

    probes/telos/run.sh TELOS_VERIFICATION theories coverage [OPTIONS] CVC5 DIRECTORY...
    probes/eremos/run.sh EREMOS_VERIFICATION coverage [OPTIONS] CVC5 DIRECTORY...
    probes/kairos/run.sh KAIROS_VERIFICATION theories coverage [OPTIONS] CVC5 DIRECTORY...

For Telos and Eremos it compares the terms that each reads with those that Noesis reads, except
where the proof about its parser covers the file. For Kairos it asks cvc5 for proofs in safe
mode and checks them against the original text. It prints tables in Markdown, with a cause for
each kind of failure.

Only problems that cvc5 accepts in safe mode count, with one query, no `push`, `pop`, `reset` or
`:named`, and one expected answer of `sat` or `unsat`. The answer comes from an `; EXPECT:` line, as in cvc5's regressions, or else
from `:status`. Options that a cvc5 regression gives on its `COMMAND-LINE` are not used. The answer of a file
that sets `strings-alpha-card` is not checked, since that option gives cvc5 an alphabet that is not SMT-LIB's.
"""

import argparse
import collections
import concurrent.futures
import os
import pathlib
import re
import select
import subprocess
import sys
import tempfile
import threading
import time

TOKEN = re.compile(r';[^\n]*|"(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s()";|]+')
LARGEST = 300_000  # bytes in a problem file
STACK = 200_000  # kB for a Lean process, since long terms need deep recursion
START = 120  # seconds for a Lean process to load its modules
SAT = "`sat`, unlike the file's answer"
ALPHABET = 'strings-alpha-card'  # a cvc5 option that makes the alphabet smaller than SMT-LIB's
SAFE = ['--safe-mode=safe', '--dump-proofs', '--dag-thresh=0', '--proof-print-reference']


# Problems

def scan(text):
    """The names of the commands, whether an `and` or `or` has one argument, and whether there is
    a `:named`, which is out of Noesis's scope."""
    commands, short, named, open_lists = [], False, False, []
    for match in TOKEN.finditer(text):
        token = match[0]
        if token[0] == ';':
            continue
        named |= token == ':named'
        if token == ')':
            if open_lists:
                head, size = open_lists.pop()
                short |= head in ('and', 'or') and size == 2
            continue
        if open_lists:
            if open_lists[-1][1] == 0:
                open_lists[-1][0] = token
                if len(open_lists) == 1:
                    commands.append(token)
            open_lists[-1][1] += 1
        if token == '(':
            open_lists.append([None, 0])
    return commands, short, named


def expected(text):
    """The answer that the file states, if it states one."""
    for pattern in (r'^; ?EXPECT: (\S+)', r'\(\s*set-info\s+:status\s+(\w+)'):
        answers = {a for a in re.findall(pattern, text, re.M) if a in ('sat', 'unsat')}
        if answers:
            return answers.pop() if len(answers) == 1 else None
    return None


def select_problems(directories):
    """The expected answer of each problem that counts."""
    problems = {}
    for directory in directories:
        for path in sorted(pathlib.Path(directory).resolve().rglob('*.smt2')):
            if path.stat().st_size > LARGEST:
                continue
            try:
                text = path.read_text(encoding='utf-8')
            except UnicodeDecodeError:
                continue
            answer = expected(text)
            if answer is None:
                continue
            commands, _, named = scan(text)
            queries = commands.count('check-sat') + commands.count('check-sat-assuming')
            if not named and queries == 1 and not {
                    'push', 'pop', 'reset', 'reset-assertions'} & set(commands):
                problems[path] = answer
    return problems


def accepts(cvc5, path, options):
    """Whether cvc5's safe mode accepts the problem, that is, gives no error before an answer.
    It refuses what it does not support soon after it starts, so a short run is enough."""
    try:
        run = subprocess.run(
            limited([cvc5, '--safe-mode=safe', '--tlimit=500', path], options.cvc5_memory * 1000),
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors='replace', timeout=10)
    except subprocess.TimeoutExpired:
        return True
    for line in run.stdout.split('\n'):
        if line in ('sat', 'unsat', 'unknown'):
            return True
        if line.startswith('(error '):
            return 'Expected result' in line  # cvc5's answer is not the file's `:status`
    return True


# Processes

def limited(command, memory=None, stack=None):
    """The command with limits, in kB, on its address space and its stack."""
    limits = 'ulimit -c 0; '
    if memory:
        limits += f'ulimit -v {memory}; '
    if stack:
        limits += f'ulimit -s {stack} 2>/dev/null; '
    return ['bash', '-c', limits + 'exec "$@"', 'bash', *map(str, command)]


class Lean:
    """A Lean program that answers a line for each request. Lean cannot stop a computation, so a
    program that takes too long is killed, and a new one answers the next request."""

    def __init__(self, program, memory):
        self.command = limited(
            ['lean', '-M', memory, f'--tstack={STACK}', '--run', program], stack=STACK)
        self.process = None

    def start(self):
        with tempfile.TemporaryFile() as errors:
            self.process = subprocess.Popen(
                self.command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors,
                text=True, errors='replace')
            first = self.line(START)
            if first == 'ready\n':
                return
            self.process.kill()  # Otherwise it may wait for a request, and `read` for its output.
            rest = self.process.stdout.read() if first else ''
            self.stop()
            errors.seek(0)
            sys.exit(f'{self.command[-1]} did not start:\n{first or ""}{rest}'
                     + errors.read().decode(errors='replace'))

    def line(self, seconds):
        ready, _, _ = select.select([self.process.stdout], [], [], seconds)
        return self.process.stdout.readline() if ready else None

    def ask(self, seconds, *fields):
        """The fields of the answer, or `slow` or `stopped`."""
        if self.process and self.process.poll() is not None:
            self.stop()
        if self.process is None:
            self.start()
        self.process.stdin.write('\t'.join(map(str, fields)) + '\n')
        self.process.stdin.flush()
        answer = self.line(seconds)
        if answer:
            return answer.rstrip('\n').split('\t')
        self.stop()
        return ['slow' if answer is None else 'stopped']

    def stop(self):
        if self.process:
            self.process.kill()
            self.process.wait()
            self.process.stdin.close()
            self.process.stdout.close()
            self.process = None


class Pool:
    """Lean programs that share a list of requests."""

    def __init__(self, program, options):
        self.program, self.options = program, options
        self.local, self.programs = threading.local(), []

    def ask(self, *fields):
        if not hasattr(self.local, 'lean'):
            self.local.lean = Lean(self.program, self.options.memory)
            self.programs.append(self.local.lean)
        return self.local.lean.ask(self.options.time, *fields)

    def __enter__(self):
        return self

    def __exit__(self, *_):
        for lean in self.programs:
            lean.stop()


def each(function, items, options, what):
    """The results of the function on the items, by item."""
    items, start = list(items), time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(options.jobs) as executor:
        try:
            results = dict(zip(items, executor.map(function, items)))
        except BaseException:
            executor.shutdown(wait=False, cancel_futures=True)
            raise
    print(f'{what}: {len(items):,} in {time.monotonic() - start:.0f} s', file=sys.stderr)
    return results


# Results

def table(kind, rows, order=()):
    """Print how many files each result has."""
    counts = collections.Counter(rows)
    first = [r for r in order if counts[r]]
    print(f'\n| result | {kind} |\n| --- | ---: |')
    for result in first + [r for r, _ in counts.most_common() if r not in first]:
        print(f'| {result} | {counts[result]:,} |')


def causes(results, least=1):
    """Print the causes of each result that has some."""
    groups = collections.defaultdict(collections.Counter)
    for result, cause in results:
        if cause:
            groups[result][short(cause)] += 1
    for result, counts in groups.items():
        shown = [(cause, count) for cause, count in counts.most_common() if count >= least]
        if shown:
            print(f'\n{result[0].upper()}{result[1:]}:')
        for cause, count in shown:
            print(f'- {count:,}: {cause}')


def short(message):
    """A message without the names and numbers that differ from file to file."""
    message = re.sub(r'\s+', ' ', message).strip()
    message = re.sub(r'(?<=.) ?Error: failed to parse.*', '', message)
    message = re.sub(r'(unknown identifier) .*', r'\1', message)
    message = re.sub(r'^.*?(?=unsupported)', '', message)
    message = re.sub(r'"[^"]*"|\|[^|]*\||(?<![\w.])\d+(?![\w.])', '…', message)
    message = re.sub(r'^(unknown function|unsupported:) (\S+): .*', r'\1 \2', message)
    message = re.sub(r'\((_ \S+|\S+) .*\)', r'(\1 …)', message)
    return message[:120]


def finish(results, options):
    """Write the result of each file, and compare with an earlier run."""
    if options.out:
        with open(options.out / 'results.tsv', 'w', encoding='utf-8') as output:
            for path, (result, cause) in results.items():
                output.write(f'{result}\t{" ".join(cause.split())[:500]}\t{path}\n')
        print(f'\nThe result of each file is in {options.out / "results.tsv"}.')
    if options.compare:
        changes = collections.defaultdict(list)
        with open(options.compare, encoding='utf-8') as earlier:
            for line in earlier:
                result, _, path = line.rstrip('\n').split('\t')
                now = results.get(pathlib.Path(path), ('not in this run', ''))[0]
                if now != result:
                    changes[result, now].append(path)
        print(f'\nChanges since {options.compare}:' if changes else
              f'\nNo result changed since {options.compare}.')
        for (before, now), paths in sorted(changes.items(), key=lambda c: -len(c[1])):
            print(f'- {len(paths):,}: {before} → {now}, such as {paths[0]}')


# Telos and Eremos

def readings(name, program, problems, options):
    names = {
        'proved': f'{name} is proved to read the same terms as Noesis',
        'same': f'Noesis and {name} read the same terms',
        'neither': 'neither reads the file',
        'only Noesis': 'only Noesis refuses the file',
        'only checker': f'only {name} refuses the file',
        'differ': 'the terms differ, so Noesis refuses',
        'too large': 'too large once every `let` is written out, so Noesis refuses',
        'slow': f'not finished in {options.time} seconds',
        'stopped': 'the program ran out of memory or stack',
    }

    def read(path):
        result, *cause = pool.ask('read', path)
        cause = cause[0].removeprefix(f'{name} cannot read this problem: ') if cause else ''
        return names.get(result, result), cause

    wrong, other = 0, 0
    with Pool(program, options) as pool:
        results = each(read, problems, options, 'readings')
        table('files', (r for r, _ in results.values()), names.values())
        causes(results.values(), least=10)
        if options.solve:
            same = [p for p, (r, _) in results.items() if r in (names['proved'], names['same'])]
            answers = each(lambda path: pool.ask('solve', path), same, options, 'answers')
            answers = {p: (names.get(a, a), *cause, '')[:2] for p, (a, *cause) in answers.items()}
            table('answers', (a for a, _ in answers.values()), ('unsat', 'sat', 'unknown'))
            causes(answers.values())
            results.update(answers)
            for path, (answer, _) in answers.items():
                if answer in ('sat', 'unsat') and answer != problems[path]:
                    if ALPHABET in path.read_text(encoding='utf-8'):
                        other += 1
                        continue
                    wrong += 1
                    print(f'\n**{path} should be {problems[path]}, not {answer}.**')
            if other:
                print(f"\n{other} files have another answer because of `{ALPHABET}`.")
    finish(results, options)
    if wrong:
        sys.exit(1)


# Kairos

def first_proof(raw, proof):
    """Copy the first proof from cvc5's output, since a problem can ask for it again."""
    with open(raw, encoding='utf-8', errors='replace') as source:
        if source.readline() != 'unsat\n':
            return False
        with open(proof, 'w', encoding='utf-8') as target:
            for line in source:
                if line == ')\n':
                    return True
                if line != '(\n':
                    target.write(line)
    proof.unlink()
    return False


def prove(cvc5, path, proof, options):
    """Ask cvc5 for a proof. The result is `a proof`, or what cvc5 gave instead, and a cause."""
    raw = proof.with_suffix('.raw')
    try:
        with open(raw, 'wb') as output:
            subprocess.run(limited([cvc5, *SAFE, path], memory=options.cvc5_memory * 1000),
                           stdout=output, stderr=subprocess.DEVNULL, timeout=options.cvc5_time)
        if first_proof(raw, proof):
            return 'a proof', ''
        with open(raw, encoding='utf-8', errors='replace') as output:
            line = output.readline().strip()
        if line in ('sat', 'unknown'):
            return '`unknown`' if line == 'unknown' else SAT, ''
        return 'an error', line.removeprefix('(error "').removesuffix('")') or 'no output'
    except subprocess.TimeoutExpired:
        return f'no answer in {options.cvc5_time} seconds', ''
    finally:
        raw.unlink(missing_ok=True)


VERIFIED = 'verified'
RULE = 'the proof uses a rule that Kairos does not have'
REJECTED = 'Kairos rejects the proof or cannot read it'
DIFFER = 'Noesis and Kairos read the problem differently'
UNREAD = 'Noesis refuses the problem'


def failure(message, text):
    """The kind and the cause of a message from `KairosTheories.check`."""
    if rule := re.search(r'unknown rule (\S+)', message):
        return RULE, f'`{rule[1]}`'
    if message.startswith('Noesis and Kairos'):
        return DIFFER, ''
    if message.startswith(('Noesis', 'this problem')):
        return UNREAD, message
    if 'absent from the reference' in message and scan(text)[1]:
        message += ', and the problem has an `and` or `or` with one argument'
    return REJECTED, message


def difference(words):
    """The cause of a difference between a word of Kairos's term and one of Noesis's."""
    if words[0] in ('error', 'slow', 'stopped'):
        return 'the difference was not found'
    if len(words) != 2:
        return words[0]
    theirs, ours = (w.removeprefix('Smtm.SmtTerm.').removeprefix('Smtm.SmtType.') for w in words)
    if ours == 'to_real' or (theirs, ours) == ('Numeral', 'Rational'):
        return 'Kairos leaves an integer in a real position'
    if theirs == 'None':
        return 'a part of the problem has no meaning as Kairos reads it'
    return f'Kairos has `{theirs}` and Noesis `{ours}`'


def proofs(program, cvc5, problems, options):
    unsat = [p for p, answer in problems.items() if answer == 'unsat']
    slow = f'the check did not finish in {options.time} seconds'
    with tempfile.TemporaryDirectory() as temporary, Pool(program, options) as pool:
        folder = (options.out or pathlib.Path(temporary)) / 'proofs'
        root = os.path.commonpath([p.parent for p in unsat]) if unsat else '/'
        files = {p: folder / p.relative_to(root).with_suffix('.cpc') for p in unsat}
        for file in files.values():
            file.parent.mkdir(parents=True, exist_ok=True)
        gave = each(lambda p: prove(cvc5, p, files[p], options), unsat, options, 'cvc5')

        def check(path):
            result, *message = pool.ask('check', path, files[path])
            if result == 'verified':
                return VERIFIED, ''
            if result in ('slow', 'stopped'):
                return slow if result == 'slow' else 'the check ran out of memory or stack', ''
            kind, cause = failure(message[0], path.read_text(encoding='utf-8'))
            if kind == DIFFER:
                cause = difference(pool.ask('difference', path, files[path]))
            return kind, cause

        results = each(check, [p for p in unsat if gave[p][0] == 'a proof'], options, 'checks')
    print(f'\ncvc5 on the {len(unsat):,} problems that are `unsat`:')
    table('problems', (r for r, _ in gave.values()), ('a proof',))
    causes(gave.values(), least=10)
    if odd := [p for p, (r, _) in gave.items() if r == SAT]:
        print(f'\n{SAT[0].upper()}{SAT[1:]}:', *(f'- {p}' for p in odd), sep='\n')
    print('\nKairos and Noesis on the proofs:')
    table('proofs', (r for r, _ in results.values()), (VERIFIED,))
    causes(results.values())
    marked = sum(result != VERIFIED and 'DISABLE-TESTER: cpc-reference' in
                 path.read_text(encoding='utf-8') for path, (result, _) in results.items())
    if marked:
        print(f"\ncvc5's regressions exclude {marked:,} of the failures from the same comparison "
              '(`DISABLE-TESTER: cpc-reference`).')
    finish(results, options)


def revision(path):
    """The commit of a checkout, with `+` if it has changes."""
    def git(*command):
        return subprocess.run(['git', '-C', path, *command], capture_output=True, text=True).stdout
    commit = git('rev-parse', '--short', 'HEAD').strip()
    return (commit + '+' * bool(git('status', '--porcelain', '-uno'))) if commit else 'unknown'


def main():
    parser = argparse.ArgumentParser(
        prog='coverage', description=__doc__.split('\n')[0],
        epilog="A Lean process's memory includes the modules it loads, about 5 GB, which all "
               'the processes share.')
    parser.add_argument('checker', choices=('Telos', 'Eremos', 'Kairos'), help=argparse.SUPPRESS)
    parser.add_argument('verification', type=pathlib.Path, help=argparse.SUPPRESS)
    parser.add_argument('program', type=pathlib.Path, help=argparse.SUPPRESS)
    parser.add_argument('paths', nargs='+', type=pathlib.Path, metavar='PATH',
                        help='the cvc5 program, and then directories of problems')
    parser.add_argument('--jobs', type=int, default=4, help='processes at a time (default: 4)')
    parser.add_argument('--time', type=int, default=30, metavar='SECONDS',
                        help='limit for each reading, answer or check (default: 30)')
    parser.add_argument('--memory', type=int, default=7000, metavar='MB',
                        help='limit for each Lean process (default: 7000)')
    parser.add_argument('--cvc5-time', type=int, default=3, metavar='SECONDS',
                        help='limit for each proof (default: 3)')
    parser.add_argument('--cvc5-memory', type=int, default=3000, metavar='MB',
                        help='limit for each cvc5 process (default: 3000)')
    parser.add_argument('--solve', action='store_true',
                        help='with Telos or Eremos, also solve the problems read the same, '
                             'whose results are then the answers')
    parser.add_argument('--out', type=pathlib.Path, metavar='DIRECTORY',
                        help='keep the proofs and the result of each file here')
    parser.add_argument('--compare', type=pathlib.Path, metavar='RESULTS',
                        help='print what changed since this results.tsv')
    options = parser.parse_args()
    sys.stdout.reconfigure(line_buffering=True)
    cvc5, *directories = options.paths
    if not os.access(cvc5, os.X_OK) or cvc5.is_dir():
        parser.error(f'{cvc5} is not the cvc5 program')
    cvc5 = cvc5.resolve()
    if not directories or not all(d.is_dir() for d in directories):
        parser.error('expected directories of problems')
    if options.out:
        options.out.mkdir(parents=True, exist_ok=True)

    print(f'Noesis `{revision(pathlib.Path(__file__).parent)}`, '
          f'{options.checker} `{revision(options.verification)}`, '
          f'problems `{revision(directories[0])}`')
    version = subprocess.run([cvc5, '--version'], capture_output=True, text=True).stdout
    print(version.split('\n')[0])
    found = select_problems(directories)
    safe = each(lambda path: accepts(cvc5, path, options), found, options, 'safe mode')
    problems = {path: answer for path, answer in found.items() if safe[path]}
    if not problems:
        parser.error('found no problems that count')
    print(f'{len(problems):,} problems that safe mode accepts, of {len(found):,}: ' + ', '.join(
        f'{n:,} `{a}`' for a, n in sorted(collections.Counter(problems.values()).items())))
    if options.checker == 'Kairos':
        proofs(options.program, cvc5, problems, options)
    else:
        readings(options.checker, options.program, problems, options)


if __name__ == '__main__':
    main()
