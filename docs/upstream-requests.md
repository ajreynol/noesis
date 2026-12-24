# Upstream requests

## Kairos request for reading reference assertions

**Optional performance improvement.** The [Noesis reference checker](../probes/kairos/Reference.lean)
already works with `Kairos.Soundness.correct___kairos_input`. The only terms
Noesis needs to read back are `p.toLogos.assertions`. At
[Kairos `7169328`](https://github.com/ajreynol/kairos/blob/71693286a469e6668909cd5fb28753a2088b4ea9/Kairos/Checker/Input.lean#L80-L115),
`Input.terms` visits the entire store and `Input.toLogos` also constructs the
assumption and command lists. A short problem can have a very long proof.

Please expose `Kairos.Input.referenceAssertions (p : Input) : List Eo.Term`
and prove the following equality for every input.

```lean
theorem referenceAssertions_eq (p : Input) :
    p.referenceAssertions = p.toLogos.assertions
```

Ideally decode only nodes reachable from the reference roots, sharing work
on repeated subterms. Preserve assertion order, duplicates, typed constant
identities, the empty list for an absent reference and `.Stuck` for invalid
roots. A regression could compare the two results on repeated roots in a
store with many proof-only nodes. Noesis can then use the equality to reuse
the current soundness theorem unchanged.

## Generating a proof for reference checking

**Resolved.** The [Kairos reference guide](https://github.com/ajreynol/kairos/blob/main/docs/internal.md#checking-against-the-input-problem)
includes the generation command. A standalone CPC proof normally redeclares
the problem's constants. Kairos gives those declarations fresh identities, so
the proof's assumptions fail the membership check. The generation option
below makes cvc5 use the reference's declarations directly.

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
The [Noesis reference checker](spec.md#kairos-reference-checking) uses this proof format.

## Logos: expose the proof parser's declarations for term comparison

**Design request.** Offer an API that returns the source name and actual typed
term of each declaration alongside the parsed assumptions and commands.
Both Kairos integrations in Noesis currently reconstruct and check the numbering
of fresh constants. For broader CPC coverage, a caller should be able to compare
assumptions in the same declaration environment without reconstructing parser
state. Ordered declarations would also preserve the identities of shadowed
names. The current APIs provide the assumptions and commands. A useful first
version would expose the bindings from `declare-const` and `declare-fun` with
a regression for a reference-declared symbol used in a CPC assumption.
