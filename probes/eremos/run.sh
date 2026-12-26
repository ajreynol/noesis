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
modules=("${logos_reader[@]}" "$src"/Eremos{Lexer,Words,Terms,Theories}.lean)
if [[ "$main" == TheoryTests ]]; then
  # Proofs about Eremos's reader, which the answers do not need yet.
  modules+=("$reader_syntax" "$src"/Eremos{Nodes,Sorts,Names,Syntax,Literals,Typing,Steps,Operators}.lean
    "$src"/Eremos{WordOperators,Frames,OperatorFrames,TextFrames,Tasks,Patterns,Reader}.lean
    "$src"/Eremos{Assertions,Commands}.lean)
fi
build_modules "${modules[@]}"
if [[ "$main" == Coverage ]]; then
  run_coverage Eremos "$verification" "$src/Coverage.lean" "$@"
  exit
fi
if [[ "$main" == TheoryTests ]]; then lean "$src/ReaderAxioms.lean"; fi
lean --run "$src/$main.lean" "$@"
