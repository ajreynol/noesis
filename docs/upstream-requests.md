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

## Parsers that Lean can reason about

**Request to Eremos, Kairos, Logos and Telos.** Noesis wants to
[prove that each parser is correct](spec.md#what-comes-next). Lean gives a `partial def` no
equations, so nothing can be proved about one, nor about a function that calls it. Please define
the functions that read a problem without `partial`. Versions checked on 2026-12-25:

| tool | files | `partial` functions |
| --- | --- | ---: |
| Eremos `19f0b7d` | `Eremos/Sexp.lean`, `Eremos/Reader.lean` | 5 |
| Kairos `7169328` | `Kairos/Reference.lean` | 4 |
| Logos `0f941182` | `Logos/Sexp.lean`, `Logos/Parser/Core.lean`, `Logos/Parser/Datatypes.lean` | 37 |
| Telos `9a67aee` | `Telos/Frontend/Elab.lean`, `Script.lean`, `DefinitionOrder.lean` | 29 |

A `while` loop is no obstacle in Lean 4.36. For a function whose recursive calls all come last,
as in Eremos, `partial_fixpoint` in place of `partial` gives the equations and needs no proof of
termination. In `Except` and `StateT` it needs a rule from Lean's own library:

```lean
import Init.Internal.Order.MonadTail
attribute [local partial_fixpoint_monotone] Lean.Order.MonadTail.monotone_bind_right
```

With this, and with `Sexp.next.go` written with plain branches, all five functions of Eremos have
equations. Its tests pass, its output is the same on the 4,689 files of up to 1 MB in cvc5's
regressions with a limit of 300 steps, and it reads a file of 7 MB as fast as before.

The other three tools also call themselves in the middle of a computation, such as for each
argument of a term. There `partial_fixpoint` does not apply in these monads, and Lean needs a
measure that decreases, such as the size of the S-expression.

## Kairos: mixed integer and real arithmetic in a reference

Logics such as `AUFLIRA` [define](https://github.com/SMT-LIB/SMT-LIB-2/blob/2.7/Logics/AUFLIRA.smt2)
an operator with an integer and a real argument as shorthand, with `to_real` around the integer.
Kairos reads the integer as it is, so the assertion has no type, and answers `incorrect` for a
valid proof. Checked with Kairos `7169328` and cvc5 1.5.0:

```smt2
(set-logic AUFLIRA)
(declare-const x Real)
(assert (> x 1))
(assert (< x 1))
(check-sat)
```

The answer is `correct` with `1.0` for `1`, or in `QF_LRA`, where Kairos reads numerals as
rationals. The same happens with an integer constant for `1`, and `correct` comes back with
`to_real` around it. This is the cause of 30 of the 117 proofs that Noesis and Kairos
[do not verify](spec.md#theories-through-logos).

Ethos does not support this either, and cvc5's regressions exclude such files from the
comparison. **Request.** Insert `to_real` in the reference where an arithmetic operator or an
equality has arguments of both sorts, or else refuse the file.

## Telos and cvc5: a declared sort with a built-in name

`Set` is not a name of SMT-LIB's theories, so a problem may declare it. This one is `sat`, since
nothing limits the size of `(Set Bool)`:

```smt2
(set-logic ALL)
(declare-sort Set 1)
(declare-const a (Set Bool))
(declare-const b (Set Bool))
(declare-const c (Set Bool))
(declare-const d (Set Bool))
(declare-const e (Set Bool))
(assert (distinct a b c d e))
(check-sat)
```

cvc5 1.5.0 and cvc5 `94cdee7037` answer **`unsat`**, also with `--strict-parsing`, and so does
Telos (built from `9a67aee` with local changes). They answer `sat` if the sort is called `MySet`. Both ignore the declaration and use their
own sets, of which there are four over `Bool`.

- **cvc5.** `Smt2State::getParametricSort` compares the name with `Set`, `Bag` and `Seq` before it
  looks for a declared sort. It does so only if the logic includes the theory, so the answer in
  `QF_UF` is right.
- **Telos.** `readSort` in `Telos/Frontend/Elab.lean` does the same with `Set`, `Seq` and `Tuple`,
  in every logic. In `QF_UF` the example gives `unknown`, because the model that Telos finds fails its
  own check.

**Request.** Use the declared sort, or refuse the declaration.
