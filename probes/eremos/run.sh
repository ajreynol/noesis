#!/usr/bin/env bash
# Check Eremos answers against problem text using its prebuilt verification project.
set -euo pipefail

usage() {
  echo "usage: $0 EREMOS_VERIFICATION {solve PROBLEM...|test}" >&2
  exit 2
}
if (( $# < 2 )); then usage; fi
case "$2" in
  solve) main=SolveTheories ;;
  test) main=TheoryTests ;;
  *) usage ;;
esac
source "$(dirname "$0")/../logos/env.sh"
prepare_logos_build "$1"
shift 2
src="$root/probes/eremos"
build_logos_reader
for module in EremosWords EremosTerms EremosTheories; do
  lean -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
lean --run "$src/$main.lean" "$@"
