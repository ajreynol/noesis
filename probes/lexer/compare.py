#!/usr/bin/env python3
"""Compare noesis's lexical grammar with ethos's lexer.

Each file, and each random text, is read in both lexicons by both programs. They
agree when both refuse it, or both accept it with the same tokens.

usage: compare.py ETHOS_TOKENS NOESIS [--fuzz N] [--seed S] [FILE...]
"""
import argparse
import os
import random
import subprocess
import sys
import tempfile

MODES = ["--signature", "--proof"]

# Single characters, and fragments where tokens meet or nearly meet.
CHARS = list("()|\"#bx:;-./019aAfz@=+ \t\r\n\\{'") + ["é", "\x7f", "\x01", "\x00"]
FRAGMENTS = ["#b", "#x", "#b01", "#xAf", "|a b|", "\"\"", "\"a\"\"b\"", "1.", "1/",
             "1.5", "2/3", ".5", "-5", "-1.5", "-/5", ":a", ":", "eo::add", "a::b",
             "; c\n", ";", "007", "(", ")", "@var", "|", "\""]


def tokens(cmd, mode, path, noesis):
    p = subprocess.run([cmd, mode, path] if not noesis else [cmd, "tokens", mode, path],
                       capture_output=True)
    if noesis and p.returncode == 2:
        sys.exit(f"noesis could not run on {path}: {p.stderr.decode(errors='replace')}")
    return p.stdout if p.returncode == 0 else None


def compare(ethos, noesis, path, label):
    differs = 0
    for mode in MODES:
        e = tokens(ethos, mode, path, False)
        n = tokens(noesis, mode, path, True)
        if e != n:
            differs += 1
            print(f"DIFFERS {label} {mode}")
            print("  ethos: ", "refused" if e is None else e.decode(errors="replace").split("\n")[:12])
            print("  noesis:", "refused" if n is None else n.decode(errors="replace").split("\n")[:12])
    return differs


def random_text(rng):
    parts = []
    for _ in range(rng.randint(0, 12)):
        parts.append(rng.choice(FRAGMENTS) if rng.random() < 0.5 else rng.choice(CHARS))
    return "".join(parts)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ethos")
    ap.add_argument("noesis")
    ap.add_argument("--fuzz", type=int, default=0)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("files", nargs="*")
    a = ap.parse_args()
    differs = 0
    for f in a.files:
        differs += compare(a.ethos, a.noesis, f, f)
    rng = random.Random(a.seed)
    accepted = 0
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "fuzz.txt")
        for i in range(a.fuzz):
            text = random_text(rng)
            with open(path, "wb") as h:
                h.write(text.encode("utf-8"))
            d0 = compare(a.ethos, a.noesis, path, f"fuzz #{i} {text!r}")
            differs += d0
            if d0 == 0 and tokens(a.noesis, "--proof", path, True) is not None:
                accepted += 1
    print(f"{len(a.files)} files and {a.fuzz} random texts ({accepted} of them read as proofs), "
          f"each in both lexicons: {differs} differences")
    return 1 if differs else 0


if __name__ == "__main__":
    sys.exit(main())
