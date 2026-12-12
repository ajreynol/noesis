#!/usr/bin/env python3
"""Compare the terms the Eunoia definition gives a proof's assumptions with ethos's.

For each proof, `noesis proof` prints the term of each assumption the definition
reads. Ethos has no command that prints a term, but it prints one in a type
error, as anoieu's tests/oracle_desugar.py found. So for each assumption, a copy
of the proof is cut off before it, and the assumption is put in a `define` whose
`:type` cannot hold:

    (declare-sort @NoesisProbe 0)
    (define @noesis_probe () F :type @NoesisProbe)

Ethos then prints `Expression: ...`. Both terms are un-curried, `(_ (f a) b)`
being `(f a b)`, and compared as text.

A proof that noesis takes more than `--noesis-timeout` seconds to read is
reported and left out. The definition types a term by walking it as a tree, so a
proof whose `define`s share subterms can take exponential time.

usage: compare.py ETHOS NOESIS SIGNATURE PROOF... [--verbose] [--noesis-timeout N]
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile

# A string in the term may run over several lines, so the term ends at `Type:`.
EXPR = re.compile(r"^Expression: (.*?)\n\s*Type: ", re.MULTILINE | re.DOTALL)
ERROR_LINE = re.compile(r"^Error: [^\n]*?:(\d+)\.\d+: ", re.MULTILINE)
# The commands of a proof that ethos needs to read an assumption. Other
# assumptions are left out: they declare nothing, and ethos may reject one.
KEEP = {"declare-const", "declare-sort", "define", "declare-datatype",
        "declare-datatypes"}


def tokens(text, raw_strings=False):
    """The tokens of `text`, as the lexical grammar splits it, with their positions.

    Ethos prints a string literal without doubling the quotes in it: the string
    of one quote is printed as three quotes. With `raw_strings`, a string ends
    at a quote that a delimiter follows, and is given back with its quotes
    doubled."""
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif c == ";":
            while i < n and text[i] != "\n":
                i += 1
        elif c in "()":
            yield c, i, i + 1
            i += 1
        elif c == "|":
            j = text.index("|", i + 1) + 1
            yield text[i:j], i, j
            i = j
        elif c == '"' and raw_strings:
            j = i + 1
            while True:
                j = text.index('"', j) + 1
                if j == n or text[j] in " \t\n()":
                    break
            yield '"' + text[i + 1:j - 1].replace('"', '""') + '"', i, j
            i = j
        elif c == '"':
            j = i + 1
            while True:
                j = text.index('"', j) + 1
                if j < n and text[j] == '"':
                    j += 1
                else:
                    break
            yield text[i:j], i, j
            i = j
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in '()|";':
                j += 1
            yield text[i:j], i, j
            i = j


def parse(text, raw_strings=False):
    """The s-expressions of `text`: a string is an atom, a list an expression.
    Each top-level one comes with its span."""
    out, stack, starts = [], [[]], []
    for tok, i, j in tokens(text, raw_strings):
        if tok == "(":
            stack.append([])
            starts.append(i)
        elif tok == ")":
            done = stack.pop()
            start = starts.pop()
            if len(stack) == 1:
                out.append((done, start, j))
            else:
                stack[-1].append(done)
        elif len(stack) == 1:
            out.append((tok, i, j))
        else:
            stack[-1].append(tok)
    return out


def uncurry(x):
    if isinstance(x, str):
        return x[1:-1] if len(x) >= 2 and x[0] == "|" and x[-1] == "|" else x
    items = [uncurry(c) for c in x]
    if len(items) >= 2 and items[0] == "_":
        items = items[1:]
    while items and isinstance(items[0], list) and items[0] and items[0][0] != "eo::var":
        items = items[0] + items[1:]
    return items


def show(x):
    return x if isinstance(x, str) else "(" + " ".join(show(c) for c in x) + ")"


def normalize(text, raw_strings=False):
    """The term `text` writes, un-curried, or the text itself, marked, if it
    does not parse."""
    try:
        forms = parse(text, raw_strings)
    except (ValueError, IndexError):
        return "UNPARSED " + text
    return show(uncurry(forms[0][0])) if forms else None


def escape(text):
    """As `noesis` escapes a term, so that it fits on one line."""
    return (text.replace("\\", "\\\\").replace("\n", "\\n").replace("\r", "\\r")
            .replace("\t", "\\t"))


def ethos_term(ethos, signature, text, cmds, index, unread):
    """The term ethos builds for the assumption at `cmds[index]`. The commands
    before it that the definition kept are kept; `unread` names the others."""
    body = [text[s:e] for (c, s, e) in cmds[:index]
            if isinstance(c, list) and c and c[0] in KEEP
            and (c[0], c[1] if len(c) > 1 and isinstance(c[1], str) else "") not in unread]
    assumption = cmds[index][0]
    formula_text = show(assumption[2])
    src = (f'(include "{os.path.abspath(signature)}")\n' + "\n".join(body) +
           "\n(declare-sort @NoesisProbe 0)\n"
           f"(define @noesis_probe () {formula_text} :type @NoesisProbe)\n")
    with tempfile.NamedTemporaryFile("w", suffix=".cpc", delete=False) as f:
        f.write(src)
        path = f.name
    try:
        p = subprocess.run([ethos, "--no-print-dag", path], capture_output=True, text=True,
                           timeout=60)
        out = p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return None, "ethos timed out"
    finally:
        os.unlink(path)
    m = EXPR.search(out)
    where = ERROR_LINE.search(out)
    probe_line = src.count("\n")
    if not m or not where or int(where.group(1)) != probe_line:
        lines = [l for l in out.splitlines() if l.startswith("Error")]
        return None, lines[0] if lines else "ethos printed no term"
    return escape(m.group(1).strip()), ""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ethos")
    ap.add_argument("noesis")
    ap.add_argument("signature")
    ap.add_argument("proofs", nargs="+")
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--noesis-timeout", type=float, default=300)
    a = ap.parse_args()
    total = read = agree = 0
    # The assumptions of proofs the definition reads whole. The others were
    # read after a command with no meaning was stepped over, which the
    # definition itself does not do.
    whole_read = whole_agree = 0
    differ, ethos_failed, proofs_whole, slow = [], [], 0, []
    for proof in a.proofs:
        text = open(proof, encoding="utf-8").read()
        cmds = parse(text)
        where = {c[1]: k for k, (c, _, _) in enumerate(cmds)
                 if isinstance(c, list) and len(c) == 3 and c[0] == "assume"}
        total += len(where)
        try:
            p = subprocess.run([a.noesis, "proof", "--signature", a.signature, proof],
                               capture_output=True, text=True, timeout=a.noesis_timeout)
        except subprocess.TimeoutExpired:
            print(f"noesis timed out on {proof}")
            slow.append(proof)
            continue
        if p.returncode != 0:
            print(f"noesis failed on {proof}: {p.stderr.strip()}")
            continue
        lines = [l.split("\t") for l in p.stdout.splitlines() if not l.startswith("#")]
        unread = {(l[1], l[2]) for l in lines if l[0] == "none"}
        whole = not unread
        if whole:
            proofs_whole += 1
        for l in lines:
            if l[0] != "assume":
                continue
            read += 1
            whole_read += whole
            name, mine = l[1], normalize(l[2])
            theirs_text, why = ethos_term(a.ethos, a.signature, text, cmds, where[name], unread)
            if theirs_text is None:
                ethos_failed.append((proof, name, why))
                continue
            theirs = normalize(theirs_text, raw_strings=True)
            if mine == theirs:
                agree += 1
                whole_agree += whole
                if a.verbose:
                    print(f"ok      {proof} {name} {mine}")
            else:
                differ.append((proof, name, mine, theirs))
    for proof, name, mine, theirs in differ:
        print(f"DIFFERS {proof} {name}\n  noesis: {mine}\n  ethos:  {theirs}")
    for proof, name, why in ethos_failed:
        print(f"ETHOS   {proof} {name}: {why}")
    print(f"{len(a.proofs)} proofs, {proofs_whole} read whole; {total} assumptions, "
          f"{read} read by the definition: {agree} agree with ethos, {len(differ)} differ, "
          f"{len(ethos_failed)} not printed by ethos; of the proofs read whole, "
          f"{whole_agree} of {whole_read} agree"
          + (f"; noesis timed out on {len(slow)} proofs" if slow else ""))
    return 1 if differ else 0


if __name__ == "__main__":
    sys.exit(main())
