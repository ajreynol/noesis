# Source from the optional checker runners. Use the verification project's
# own dependencies and put temporary Lean modules outside the checkout.
prepare_logos_build() {
  local verification packages libs lib module
  verification=$(cd "$1" && pwd)
  root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
  libs=$(cd "$verification" && lake env printenv LEAN_PATH)
  out=$(mktemp -d)
  trap 'rm -rf -- "$out"' EXIT

  # Lean resolves only the first Cpc directory. The definitions and proofs
  # can live in different packages, or in two builds of the same checkout.
  packages="$verification/.lake/packages"
  mkdir "$out/Cpc"
  for lib in "$packages/Cpc" "$packages/LogosVerification" "$packages/LogosVerification/verification"; do
    if [[ -d "$lib/.lake/build/lib/lean/Cpc" ]]; then
      local links=()
      for module in "$lib"/.lake/build/lib/lean/Cpc/*; do
        [[ -e "$out/Cpc/${module##*/}" ]] || links+=("$module")
      done
      if (( ${#links[@]} )); then ln -s "${links[@]}" "$out/Cpc/"; fi
    fi
  done
  export LEAN_PATH="$root/.lake/build/lib/lean:$out:$libs"
  export ELAN_TOOLCHAIN="$(cat "$root/lean-toolchain")"
}

build_logos_bridge() {
  lean -R "$root/probes/logos" -o "$out/LogosBridge.olean" "$root/probes/logos/LogosBridge.lean"
}

# The theories that Logos defines, and the reader of problem texts in them.
build_logos_reader() {
  local module
  for module in Theories ReaderTerms ReaderOperators Reader; do
    lean -R "$root/probes/logos" -o "$out/$module.olean" "$root/probes/logos/$module.lean"
  done
}

# The search for the instances of sort symbols, in the terms of a checker of CPC proofs.
build_logos_instances() {
  lean -R "$root/probes/logos" -o "$out/Instances.olean" "$root/probes/logos/Instances.lean"
}

# Measure what a checker covers: NAME VERIFICATION PROGRAM ARGUMENTS...
run_coverage() {
  lean -R "$root/probes/logos" -o "$out/Serve.olean" "$root/probes/logos/Serve.lean"
  python3 "$root/probes/logos/coverage.py" "$@"
}
