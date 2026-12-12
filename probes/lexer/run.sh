#!/usr/bin/env bash
# Compare noesis's lexical grammar (Noesis/Lexer.lean) with ethos's own lexer,
# on the files given and on random text, each read as a signature and as a proof.
# Usage: probes/lexer/run.sh path/to/ethos-checkout [FILE...]
# The checkout must be built, with its objects in build/ as ethos's configure.sh
# puts them. FUZZ (default 2000) sets how many random texts, SEED their seed.
set -eu
ethos=$(cd "${1:?usage: $0 path/to/ethos-checkout [FILE...]}" && pwd)
shift
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
objs=$ethos/build/src/CMakeFiles/ethos.dir
g++ -std=c++20 -O1 -I"$ethos/src" -I"$ethos/build/src" "$here/ethos-tokens.cpp" \
  "$objs/lexer.cpp.o" "$objs/input.cpp.o" "$objs/tokens.cpp.o" \
  "$objs/base/check.cpp.o" "$objs/base/output.cpp.o" -o "$work/ethos-tokens"
(cd "$root" && lake build noesis >/dev/null)
python3 "$here/compare.py" "$work/ethos-tokens" "$root/.lake/build/bin/noesis" \
  --fuzz "${FUZZ:-2000}" --seed "${SEED:-0}" "$@"
