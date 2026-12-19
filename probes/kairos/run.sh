#!/usr/bin/env bash
# Build the optional integration against an already built Kairos verification project.
set -euo pipefail

if (( $# < 3 )); then
  echo "usage: $0 KAIROS_VERIFICATION {reference|standalone|assumptions|test} SIGNATURE [FILES...]" >&2
  exit 2
fi
verification=$(cd "$1" && pwd)
mode=$2
shift 2
root=$(cd "$(dirname "$0")/../.." && pwd)
kairos_libs=$(cd "$verification" && lake env printenv LEAN_PATH)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
# Lean resolves the first Cpc directory on LEAN_PATH. Logos may split it
# between the executable and verification builds. Merge only module links.
logos="$verification/.lake/packages/LogosVerification"
for lib in "$logos" "$logos/verification"; do
  if [[ -d "$lib/.lake/build/lib/lean/Cpc" ]]; then
    mkdir -p "$out/Cpc"
    for module in "$lib"/.lake/build/lib/lean/Cpc/*; do
      [[ -e "$out/Cpc/${module##*/}" ]] || ln -s "$module" "$out/Cpc/"
    done
  fi
done
export LEAN_PATH="$root/.lake/build/lib/lean:$out:$kairos_libs"
export ELAN_TOOLCHAIN="$(cat "$root/lean-toolchain")"
src="$root/probes/kairos"
case "$mode" in
  assumptions) lean --run "$src/Assumptions.lean" "$@"; exit ;;
  reference|standalone|test) ;;
  *) echo "unknown mode: $mode" >&2; exit 2 ;;
esac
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
