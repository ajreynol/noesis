#!/usr/bin/env bash
# Compare the terms the Eunoia definition gives a proof's assumptions with the
# terms ethos builds, read out of a type error. Usage:
#   probes/terms/run.sh path/to/ethos SIGNATURE PROOF...
# For example, with CPC's signature, literals.cpc, or proofs that
# cvc5-proofs.sh wrote; with anoieu's tests/desugar/context.eo, anoieu-cases.cpc.
set -eu
ethos=${1:?usage: $0 path/to/ethos SIGNATURE PROOF...}
signature=${2:?usage: $0 path/to/ethos SIGNATURE PROOF...}
shift 2
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
(cd "$root" && lake build noesis >/dev/null)
python3 "$here/compare.py" "$ethos" "$root/.lake/build/bin/noesis" "$signature" "$@"
