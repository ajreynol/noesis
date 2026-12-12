#!/usr/bin/env bash
# Write the CPC proof cvc5 gives each problem into OUTDIR, as NAME.cpc, for the
# problems cvc5 finds unsat within LIMIT milliseconds (default 5000). A problem
# with more than one query, or an incremental or get- command, is skipped.
# Usage: probes/terms/cvc5-proofs.sh path/to/cvc5 OUTDIR FILE.smt2...
# --dag-thresh=0 keeps cvc5 from printing `let`, which a proof may not use.
set -u
cvc5=${1:?usage: $0 path/to/cvc5 OUTDIR FILE.smt2...}
out=${2:?usage: $0 path/to/cvc5 OUTDIR FILE.smt2...}
shift 2
mkdir -p "$out"
for f in "$@"; do
  # One query and nothing incremental, so that the proof is all cvc5 prints.
  [ "$(grep -c '(check-sat' "$f")" = 1 ] || continue
  grep -q '(push\|(pop\|(reset\|(get-\|(check-sat-assuming' "$f" && continue
  name=$(printf '%s' "$f" | sed 's|^/||; s|/|__|g; s|\.smt2$||')
  text=$("$cvc5" --dump-proofs --proof-format-mode=cpc --dag-thresh=0 \
    --tlimit="${LIMIT:-5000}" "$f" 2>/dev/null) || continue
  # cvc5 prints `unsat`, then the proof between a line `(` and a line `)`.
  if [ "$(printf '%s\n' "$text" | head -1)" = unsat ] &&
     [ "$(printf '%s\n' "$text" | sed -n 2p)" = "(" ]; then
    printf '%s\n' "$text" | sed '1,2d;$d' > "$out/$name.cpc"
  fi
done
