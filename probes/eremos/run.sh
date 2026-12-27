#!/usr/bin/env bash
# Check Eremos answers against problem text using its prebuilt verification project.
set -euo pipefail

usage() {
  echo "usage: $0 EREMOS_VERIFICATION {solve PROBLEM...|test|coverage CVC5 DIRECTORY...}" >&2
  exit 2
}
if (( $# < 2 )); then usage; fi
case "$2" in
  solve) main=SolveTheories ;;
  test) main=TheoryTests ;;
  coverage) main=Coverage ;;
  *) usage ;;
esac
source "$(dirname "$0")/../logos/env.sh"
prepare_logos_build "$1"
verification=$1
shift 2
src="$root/probes/eremos"
# `solve` uses the proof that Eremos reads the right terms, so every mode needs its modules.
modules=("${logos_reader[@]}" "$reader_syntax" "$datatype_syntax"
  "$src"/Eremos{Lexer,Words,Texts,Terms,Theories,Nodes,Sorts,Names,Syntax,Blocks,Literals,Typing,Steps}.lean
  "$src"/Eremos{Operators,WordOperators,Frames,OperatorFrames,TextFrames,TextOperators,Expressions,Tasks,Calls,Patterns,Datatypes}.lean
  "$src"/Eremos{Reader,Assertions,BlockCommands,Definitions,Commands,Answers}.lean)
build_modules "${modules[@]}"
if [[ "$main" == Coverage ]]; then
  run_coverage Eremos "$verification" "$src/Coverage.lean" "$@"
  exit
fi
if [[ "$main" == TheoryTests ]]; then lean "$src/ReaderAxioms.lean"; fi
lean --run "$src/$main.lean" "$@"
