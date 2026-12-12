# Upstream requests

## Kairos: show how to generate a proof for `--reference`

**Draft.** Add a cvc5 generation example to the Kairos reference guide. A
standalone CPC proof normally redeclares the problem's constants. Kairos gives
those declarations fresh identities, so the proof's assumptions no longer
match the corresponding assertions. cvc5 can emit a proof that uses the
reference's declarations directly.

```sh
cvc5 --safe-mode=safe --dump-proofs --check-proofs --dag-thresh=0 \
  --proof-print-reference problem.smt2
```

For a single `unsat` response, save the commands inside the outer parentheses
as `proof.cpc` and run `kairos --reference=problem.smt2 proof.cpc`. A minimal
`problem.smt2` is below.

```smt2
(set-logic QF_UF)
(declare-const p Bool)
(assert p)
(assert (not p))
(check-sat)
```

With cvc5 `a307c0f79e` and Kairos built against Logos `7d6ace3`, this returned
`correct` for Boolean, integer and quantified predicate inputs. The same
inputs with standalone CPC output failed the membership check.
[Standalone CPC reader](spec.md#standalone-cpc-reader)

## Logos: expose the proof parser's declarations for term comparison

**Design request.** Offer an API that returns the source name and actual typed
term of each declaration alongside the parsed assumptions and commands. The
standalone Noesis probe can reconstruct the numbering of fresh constants. For
broader CPC coverage and reference inputs, a caller should be able to compare
assumptions in the same declaration environment without reconstructing parser
state. Ordered declarations would also preserve the identities of shadowed
names. The current APIs provide the assumptions and commands. A useful first
version would expose the bindings from `declare-const` and `declare-fun` with
a regression for a reference-declared symbol used in a CPC assumption.
