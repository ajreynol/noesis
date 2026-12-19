#!/usr/bin/env bash
# Check Telos answers against problem text using its prebuilt verification project.
set -euo pipefail

if (( $# < 3 )); then
  echo "usage: $0 TELOS_VERIFICATION {solve|test} SIGNATURE [PROBLEM...]" >&2
  exit 2
fi
case "$2" in
  solve) main=Solve ;;
  test) main=SolverTests ;;
  *) echo "unknown mode: $2" >&2; exit 2 ;;
esac
source "$(dirname "$0")/../logos/env.sh"
prepare_logos_build "$1"
shift 2
src="$root/probes/telos"
build_logos_bridge
lean -R "$src" -o "$out/TelosSolver.olean" "$src/TelosSolver.lean"
lean --run "$src/$main.lean" "$@"
