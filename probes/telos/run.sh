#!/usr/bin/env bash
# Check Telos answers against problem text using its prebuilt verification project.
set -euo pipefail

if (( $# < 3 )); then
  echo "usage: $0 TELOS_VERIFICATION {solve|test} SIGNATURE [PROBLEM...]" >&2
  echo "       $0 TELOS_VERIFICATION theories {solve PROBLEM...|test|coverage CVC5 DIRECTORY...}" >&2
  exit 2
fi
case "$2" in
  solve) main=Solve ;;
  test) main=SolverTests ;;
  theories) ;;
  *) echo "unknown mode: $2" >&2; exit 2 ;;
esac
theories=
if [[ "$2" == theories ]]; then
  theories=1
  case "$3" in
    solve) main=SolveTheories ;;
    test) main=TheoryTests ;;
    coverage) main=Coverage ;;
    *) echo "unknown mode: theories $3" >&2; exit 2 ;;
  esac
fi
source "$(dirname "$0")/../logos/env.sh"
prepare_logos_build "$1"
verification=$1
shift 2
src="$root/probes/telos"
build_logos_bridge
lean -R "$src" -o "$out/TelosSolver.olean" "$src/TelosSolver.lean"
if [[ $theories ]]; then
  shift
  build_logos_reader
  build_logos_instances
  lean -R "$src" -o "$out/TelosTheories.olean" "$src/TelosTheories.lean"
fi
if [[ "$main" == Coverage ]]; then
  run_coverage Telos "$verification" "$src/Coverage.lean" "$@"
  exit
fi
lean --run "$src/$main.lean" "$@"
