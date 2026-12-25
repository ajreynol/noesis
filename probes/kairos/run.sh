#!/usr/bin/env bash
# Build the optional integration against an already built Kairos verification project.
set -euo pipefail

if (( $# < 3 )); then
  echo "usage: $0 KAIROS_VERIFICATION {reference|standalone|assumptions|test} SIGNATURE [FILES...]" >&2
  echo "       $0 KAIROS_VERIFICATION theories {check PROBLEM PROOF|test|coverage CVC5 DIRECTORY...}" >&2
  exit 2
fi
source "$(dirname "$0")/../logos/env.sh"
prepare_logos_build "$1"
verification=$1
mode=$2
shift 2
src="$root/probes/kairos"
case "$mode" in
  assumptions) lean --run "$src/Assumptions.lean" "$@"; exit ;;
  reference|standalone|test|theories) ;;
  *) echo "unknown mode: $mode" >&2; exit 2 ;;
esac
build_logos_bridge
lean -R "$src" -o "$out/KairosBridge.olean" "$src/KairosBridge.lean"
if [[ "$mode" == theories ]]; then
  case "$1" in
    check) main=CheckTheories ;;
    test) main=TheoryTests ;;
    coverage) main=Coverage ;;
    *) echo "unknown mode: theories $1" >&2; exit 2 ;;
  esac
  shift
  build_logos_reader
  build_logos_instances
  for module in Codes Definitions Extension Transport Asserted KairosTheories; do
    lean -R "$src" -o "$out/$module.olean" "$src/$module.lean"
  done
  if [[ "$main" == Coverage ]]; then
    run_coverage Kairos "$verification" "$src/Coverage.lean" "$@"
  else
    lean --run "$src/$main.lean" "$@"
  fi
  exit
fi
if [[ "$mode" == standalone ]]; then
  lean --run "$src/Standalone.lean" "$@"
else
  lean -R "$src" -o "$out/Reference.olean" "$src/Reference.lean"
  if [[ "$mode" == test ]]; then
    lean --run "$src/ReferenceTests.lean" "$@"
  else
    lean --run "$src/CheckReference.lean" "$@"
  fi
fi
