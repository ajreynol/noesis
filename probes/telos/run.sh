#!/usr/bin/env bash
# Check Telos answers against problem text using its prebuilt verification project.
set -euo pipefail

usage() {
  echo "usage: $0 TELOS_VERIFICATION theories {solve PROBLEM...|test|coverage CVC5 DIRECTORY...}" >&2
  exit 2
}
if (( $# < 3 )) || [[ "$2" != theories ]]; then usage; fi
case "$3" in
  solve) main=SolveTheories ;;
  test) main=TheoryTests ;;
  coverage) main=Coverage ;;
  *) usage ;;
esac
source "$(dirname "$0")/../logos/env.sh"
prepare_logos_build "$1"
verification=$1
shift 3
src="$root/probes/telos"
# `solve` uses the proof that Telos reads the right terms, so every mode needs its modules.
modules=("${logos_reader[@]}" "$logos_instances" "$reader_syntax" "$datatype_syntax" "$generic_syntax" "$sort_definitions"
  "$src"/Telos{Theories,Tables,ReaderTables,TermTables,CommandTables,Instances}.lean
  "$src"/Telos{Sexp,Lexer,State,Nodes,Operators,Tuples,Table,Literals,Apply,Functions}.lean
  "$src"/Telos{Types,Names,Typing,Clashes,Atoms,Applications,Constants,Quantifiers,Scopes,Variables,Terms}.lean
  "$src"/Telos{Datatypes,Testers,Ascriptions,Blocks,Binds,Constructors,Fields,Sorts,BlockCommands,Inference,GenericBlocks}.lean
  "$src"/Telos{Declarations,Commands,Definitions,Inputs,SortDefinitions,Script,Answers}.lean)
build_modules "${modules[@]}"
if [[ "$main" == Coverage ]]; then
  run_coverage Telos "$verification" "$src/Coverage.lean" "$@"
  exit
fi
if [[ "$main" == TheoryTests ]]; then lean "$src/ReaderAxioms.lean"; fi
lean --run "$src/$main.lean" "$@"
