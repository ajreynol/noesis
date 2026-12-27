# Source from the optional checker runners. Use the verification project's
# own dependencies. Compiled modules stay in .lake/build/probes, so that the next run compiles
# only what changed. Deleting that folder is safe.
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)

prepare_logos_build() {
  local verification packages libs lib module
  verification=$(cd "$1" && pwd)
  libs=$(cd "$verification" && lake env printenv LEAN_PATH)
  # `$cache` is for every run with this verification project, and `$out` for this run alone.
  cache="$root/.lake/build/probes/$(cksum <<< "$verification" | cut -d ' ' -f 1)"
  mkdir -p "$cache"
  out=$(mktemp -d "$cache/run.XXXXXX")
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
  libraries="$root/.lake/build/lib/lean:$libs"
  export LEAN_PATH="$root/.lake/build/lib/lean:$out:$libs"
  export ELAN_TOOLCHAIN="$(cat "$root/lean-toolchain")"
}

# What the modules are compiled with. Lake keeps a hash of each module that it compiled.
compiled_with() {
  local folder folders
  cat "$root/lean-toolchain" "$root/probes/logos/env.sh"
  echo "$libraries"
  IFS=: read -ra folders <<< "$libraries"
  for folder in "${folders[@]}"; do
    if [[ -d "$folder" ]]; then find -L "$folder" -name '*.olean.hash' -exec cat {} +; fi
  done
}

# Move a file from `$out` to `$cache`, unless the same is there: NAME
keep() {
  if cmp -s "$out/$1" "$cache/$1"; then rm "$out/$1"; else mv "$out/$1" "$cache/$1"; fi
}

# Compile the modules that changed, up to four at a time: FILE... Each one waits for those that it
# imports. A module that says so in its comment has no limit on the number of steps. A compiled
# module gets the time at which its compilation began, so that `make` sees any later change.
build_modules() {
  local file module import limit names=" "
  compiled_with > "$out/compiled-with"
  keep compiled-with
  for file in "$@"; do
    module=${file##*/}
    names+="${module%.lean} "
    cp "$file" "$out/$module"
    keep "$module"
  done
  {
    printf 'all:'
    printf ' %s.olean' $names
    for file in "$@"; do
      module=${file##*/}
      module=${module%.lean}
      printf '\n%s.olean: %s.lean compiled-with' "$module" "$module"
      while read -r _ import; do
        if [[ "$names" == *" $import "* ]]; then
          printf ' %s.olean' "$import"
        elif [[ -e "$cache/$import.olean" ]]; then
          echo "$module needs $import, which this runner does not compile" >&2
          exit 1
        fi
      done < <(grep '^import ' "$cache/$module.lean")
      limit=
      if grep -q 'checks this module without that limit' "$cache/$module.lean"; then limit=-DmaxHeartbeats=0; fi
      printf '\n\ttouch "%s.start"' "$out/$module"
      printf '\n\tlean %s -o "%s" %s.lean' "$limit" "$out/$module.olean" "$module"
      printf '\n\ttouch -r "%s.start" "%s.olean"' "$out/$module" "$out/$module"
      printf '\n\tmv "%s.olean" $@' "$out/$module"
    done
    echo
  } > "$out/modules.mk"
  LEAN_PATH="$cache:$LEAN_PATH" make --silent --jobs=4 --directory="$cache" --file="$out/modules.mk" || exit 1
  # Another run may replace a module, and this one then still has its own.
  for module in $names; do ln "$cache/$module.olean" "$out/"; done
}

logos_bridge="$root/probes/logos/LogosBridge.lean"
# The theories that Logos defines, and the reader of problem texts in them.
logos_reader=("$root"/probes/logos/{Theories,ReaderTerms,ReaderOperators,Reader}.lean)
# What the proofs about the readers of Telos and Eremos share.
reader_syntax="$root/probes/logos/ReaderSyntax.lean"
# How a text declares datatypes. The proofs about the readers of Telos and Eremos use it.
datatype_syntax="$root/probes/logos/DatatypeSyntax.lean"
# The same for datatypes with parameters. Only the proof about Telos's reader uses it.
generic_syntax="$root/probes/logos/GenericSyntax.lean"
# What a text means without the sorts that it defines. Only the proof about Telos's reader uses it.
sort_definitions="$root/probes/logos/SortDefinitions.lean"
# The search for the instances of sort symbols, in the terms of a checker of CPC proofs.
logos_instances="$root/probes/logos/Instances.lean"

# Measure what a checker covers: NAME VERIFICATION PROGRAM ARGUMENTS...
run_coverage() {
  lean -R "$root/probes/logos" -o "$out/Serve.olean" "$root/probes/logos/Serve.lean"
  python3 "$root/probes/logos/coverage.py" "$@"
}
