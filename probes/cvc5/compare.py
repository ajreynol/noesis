#!/usr/bin/env python3
"""Compare acceptance and typed trees against the pinned parser API probe."""

import pathlib
import subprocess
import sys
import tempfile


PREAMBLE = """(set-logic QF_UFLIA)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(declare-fun f (Int Bool) Bool)
"""

ACCEPTED = (
    "(= (+ x y) (* y z))",
    "(= (+ x y z) (* x y z) (- x y z))",
    "(= (- x) (- x y))",
    "(and p q r)",
    "(or p q r)",
    "(=> p q)",
    "(=> p q r)",
    "(distinct x y z)",
    "(distinct p q)",
    "(< x y z)",
    "(<= x y z)",
    "(> x y z)",
    "(>= x y z)",
    "(= x (and y) (or z))",
    "(and p)",
    "(or q)",
    "(f x q)",
    "(let ((p q) (q r)) (f x (=> p q)))",
    "(let ((p (let ((q r)) q))) (not p))",
    "(let ((p true) (p false)) p)",
)

REJECTED = (
    "(and)",
    "(or)",
    "(and x)",
    "(and x p)",
    "(not p q)",
    "(= (+ x) z)",
    "(= (* x) z)",
    "(= (-) z)",
    "(= (+ p x) z)",
    "(= y)",
    "(= y p)",
    "(distinct x)",
    "(distinct x p)",
    "(=> p)",
    "(<= x p)",
    "(f x)",
    "(f p x)",
    "(f x q r)",
    "(let ((p x) (q p)) (f q p))",
    "(= 01 1)",
)


def run(command, path):
    return subprocess.run([*command, str(path)], capture_output=True, text=True, timeout=15)


def main():
    if len(sys.argv) != 4:
        sys.exit("usage: compare.py NOESIS CVC5_TERMS SIGNATURE")
    noesis, cvc5, signature = sys.argv[1:]
    if not pathlib.Path(signature).is_file():
        sys.exit(f"signature file not found: {signature}")
    version = subprocess.check_output([cvc5, "--version"], text=True).strip()
    if "a307c0f79e" not in version:
        sys.exit(f"expected cvc5 a307c0f79e, got {version}")

    tests = [
        (f"{PREAMBLE}(assert {term})\n(check-sat)\n", expected)
        for expected, terms in ((True, ACCEPTED), (False, REJECTED))
        for term in terms
    ]
    tests += [
        ("(set-logic QF_UF) (declare-const |p q| Bool) (assert |p q|) (check-sat)", True),
        ("(set-logic QF_UF) (assert (= 0 0)) (check-sat)", True),
        ("(set-logic QF_UF) (declare-const x Int) (check-sat)", False),
        ("(set-logic QF_LIA) (declare-fun t (Int) Bool) (check-sat)", False),
        ("(set-logic QF_LIA) (declare-const |+| Int) (check-sat)", False),
        ("(set-logic QF_LIA) (assert true) (check-sat) (check-sat)", False),
        ("(set-logic QF_LIA) (assert true)", False),
        ("(set-logic QF_LIA) (assert true) (check-sat) (exit)", True),
    ]

    mismatches = 0
    with tempfile.TemporaryDirectory() as directory:
        path = pathlib.Path(directory) / "case.smt2"
        for text, expected in tests:
            path.write_text(text)
            expected_status = 0 if expected else 1
            cpp = run([cvc5], path)
            lean = run([noesis, "cvc5"], path)
            if (cpp.returncode, lean.returncode) != (expected_status, expected_status) or (
                expected and cpp.stdout != lean.stdout
            ):
                mismatches += 1
                print(text, end="\n")
                print(f"cvc5 ({cpp.returncode})\n{cpp.stdout}{cpp.stderr}")
                print(f"Noesis ({lean.returncode})\n{lean.stdout}{lean.stderr}")
                continue
            if expected:
                lowered = run([noesis, "cvc5", "--signature", signature], path)
                if lowered.returncode != 0:
                    mismatches += 1
                    print(f"CPC lowering rejected a parsed case\n{text}\n{lowered.stderr}")

    print(f"{len(tests) - mismatches}/{len(tests)} cases agree with {version}")
    return bool(mismatches)


if __name__ == "__main__":
    sys.exit(main())
