#!/usr/bin/env bash
# Build the optional integration against an already built Kairos verification project.
set -euo pipefail

if (( $# < 3 )); then
  echo "usage: $0 KAIROS_VERIFICATION {standalone|assumptions} SIGNATURE PROOF..." >&2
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
  assumptions) lean --run "$src/Assumptions.lean" "$@" ;;
  standalone)
    build_modules "$logos_bridge" "$src/KairosBridge.lean"
    lean --run "$src/Standalone.lean" "$@" ;;
  theories)
    case "$1" in
      check) main=CheckTheories ;;
      test) main=TheoryTests ;;
      coverage) main=Coverage ;;
      *) echo "unknown mode: theories $1" >&2; exit 2 ;;
    esac
    shift
    build_modules "${logos_reader[@]}" "$logos_instances" \
      "$src"/{Codes,Definitions,Extension,Transport,Asserted,KairosTheories}.lean
    if [[ "$main" == Coverage ]]; then
      run_coverage Kairos "$verification" "$src/Coverage.lean" "$@"
    else
      lean --run "$src/$main.lean" "$@"
    fi ;;
  *) echo "unknown mode: $mode" >&2; exit 2 ;;
esac
