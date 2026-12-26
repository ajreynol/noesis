# Source from the optional checker runners. Use the verification project's
# own dependencies and put temporary Lean modules outside the checkout.
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)

prepare_logos_build() {
  local verification packages libs lib module
  verification=$(cd "$1" && pwd)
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

# Compile modules, up to four at a time: FILE... Each one waits for those that it imports. A module
# that says so in its comment has no limit on the number of steps.
build_modules() {
  local file module import limit names=" "
  for file in "$@"; do
    module=${file##*/}
    names+="${module%.lean} "
  done
  {
    printf 'all:'
    printf " $out/%s.olean" $names
    for file in "$@"; do
      module=${file##*/}
      printf '\n%s:' "$out/${module%.lean}.olean"
      while read -r _ import; do
        if [[ "$names" == *" $import "* ]]; then printf ' %s' "$out/$import.olean"; fi
      done < <(grep '^import ' "$file")
      limit=
      if grep -q 'checks this module without that limit' "$file"; then limit=-DmaxHeartbeats=0; fi
      printf '\n\tlean %s -R "%s" -o "$@" "%s"' "$limit" "${file%/*}" "$file"
    done
    echo
  } > "$out/modules.mk"
  make --silent --jobs=4 --file="$out/modules.mk"
}

logos_bridge="$root/probes/logos/LogosBridge.lean"
# The theories that Logos defines, and the reader of problem texts in them.
logos_reader=("$root"/probes/logos/{Theories,ReaderTerms,ReaderOperators,Reader}.lean)
# What the proofs about the readers of Telos and Eremos share.
reader_syntax="$root/probes/logos/ReaderSyntax.lean"
# How a text declares datatypes. So far only the proof about Telos's reader uses it.
datatype_syntax="$root/probes/logos/DatatypeSyntax.lean"
# What a text means without the sorts that it defines. Only the proof about Telos's reader uses it.
sort_definitions="$root/probes/logos/SortDefinitions.lean"
# The search for the instances of sort symbols, in the terms of a checker of CPC proofs.
logos_instances="$root/probes/logos/Instances.lean"

# Measure what a checker covers: NAME VERIFICATION PROGRAM ARGUMENTS...
run_coverage() {
  lean -R "$root/probes/logos" -o "$out/Serve.olean" "$root/probes/logos/Serve.lean"
  python3 "$root/probes/logos/coverage.py" "$@"
}
