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
build_logos_reader
modules=(EremosLexer EremosWords EremosTerms EremosTheories)
# Proofs about Eremos's reader, which the answers do not need yet.
if [[ "$main" == TheoryTests ]]; then
  modules+=(EremosNodes EremosSorts EremosNames EremosCommands)
fi
for module in "${modules[@]}"; do
  lean -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
if [[ "$main" == Coverage ]]; then
  run_coverage Eremos "$verification" "$src/Coverage.lean" "$@"
  exit
fi
lean --run "$src/$main.lean" "$@"
