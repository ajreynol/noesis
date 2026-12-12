#!/usr/bin/env bash
# Run each probe through ethos and compare its verdict with the one on its first
# line. Usage: probes/binding/run.sh path/to/ethos
set -u
ethos=${1:?usage: $0 path/to/ethos}
cd "$(dirname "$0")"
status=0
for f in [0-9]-*.cpc; do
  expect=$(sed -n '1s/^; expect: //p' "$f")
  out=$("$ethos" "$f" 2>&1)
  if [ "$out" = correct ]; then got=correct; else got=error; fi
  if [ "$got" = "$expect" ]; then mark=ok; else mark=DIFFERS; status=1; fi
  printf '%-8s %-32s expected %-8s got %s\n' "$mark" "$f" "$expect" "$got"
done
exit $status
