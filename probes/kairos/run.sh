#!/usr/bin/env bash
# Build the optional integration against an already built Kairos verification project.
set -euo pipefail

if (( $# < 3 )); then
  echo "usage: $0 KAIROS_VERIFICATION {reference|standalone|assumptions|test} SIGNATURE [FILES...]" >&2
  exit 2
fi
source "$(dirname "$0")/../logos/env.sh"
prepare_logos_build "$1"
mode=$2
shift 2
src="$root/probes/kairos"
case "$mode" in
  assumptions) lean --run "$src/Assumptions.lean" "$@"; exit ;;
  reference|standalone|test) ;;
  *) echo "unknown mode: $mode" >&2; exit 2 ;;
esac
build_logos_bridge
lean -R "$src" -o "$out/KairosBridge.olean" "$src/KairosBridge.lean"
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
