#!/usr/bin/env python3
"""Check that a proof's assumptions are among its problem's assertions.

A checker given the problem compares each assumption of the proof with the
problem's assertions, as terms. `noesis proof` gives the assumptions' terms and
`noesis problem` the assertions'. Where the problem reader reads an assertion,
an assumption the proof reader reads should be one of them, term for term.

Usage: compare.py NOESIS SIGNATURE PROOF...

Each PROOF is named as probes/terms/cvc5-proofs.sh names it: the problem's path
with `/` written `__`, and `.cpc` for `.smt2`.
"""

import os
import subprocess
import sys


def problem_of(proof):
    name = os.path.basename(proof)[: -len(".cpc")]
    return "/" + name.replace("__", "/") + ".smt2"


def run(cmd):
    """The lines `cmd` prints, or none if it takes more than five minutes: the
    definition types a term by walking it as a tree, so a proof whose `define`s
    share subterms can take exponential time."""
    try:
        out = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
    except subprocess.TimeoutExpired:
        print(f"TIMEOUT\t{cmd[-1]}")
        return []
    return out.stdout.splitlines()


def main():
    noesis, sig, proofs = sys.argv[1], sys.argv[2], sys.argv[3:]
    problems = whole = 0
    assumed = found = 0
    whole_assumed = whole_found = 0
    missing = []
    for proof in proofs:
        problem = problem_of(proof)
        if not os.path.exists(problem):
            print(f"NOPROBLEM\t{proof}")
            continue
        problems += 1
        lines = run([noesis, "problem", "--signature", sig, problem])
        asserted = {l.split("\t", 1)[1] for l in lines if l.startswith("assert\t")}
        is_whole = any(l.endswith("whole problem: yes.") for l in lines)
        whole += is_whole
        for l in run([noesis, "proof", "--signature", sig, proof]):
            if not l.startswith("assume\t"):
                continue
            _, name, term = l.split("\t", 2)
            assumed += 1
            whole_assumed += is_whole
            if term in asserted:
                found += 1
                whole_found += is_whole
            elif is_whole:
                missing.append((proof, name, term))
    for proof, name, term in missing:
        print(f"MISSING\t{proof}\t{name}\t{term}")
    print(f"{problems} problems, {whole} read whole; {assumed} assumptions the proof reader "
          f"reads: {found} are among the problem's assertions; in the problems read whole, "
          f"{whole_found} of {whole_assumed}")
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main())
