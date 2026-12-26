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

**Request to Kairos and Logos. Resolved in Eremos and Telos.** Noesis wants to
[prove that each parser is correct](spec.md#what-comes-next). Lean gives a `partial def` no
equations, so nothing can be proved about one, nor about a function that calls it. Please define
the functions that read a problem without `partial`. Checked on 2026-12-25, and Telos on 2026-12-26:

| tool | files | `partial` functions |
| --- | --- | ---: |
| Eremos `73c0968` | `Eremos/Sexp.lean`, `Eremos/Reader.lean` | 0 |
| Kairos `7169328` | `Kairos/Reference.lean` | 4 |
| Logos `0f941182` | `Logos/Sexp.lean`, `Logos/Parser/Core.lean`, `Logos/Parser/Datatypes.lean` | 37 |
| Telos `70accb0` | `Telos/Frontend/Elab.lean`, `Script.lean`, `DefinitionOrder.lean` | 0 |

A `while` loop is no obstacle in Lean 4.36. For a function whose recursive calls all come last,
as in Eremos, `partial_fixpoint` in place of `partial` gives the equations and needs no proof of
termination. In `Except` and `StateT` it needs a rule from Lean's own library:

```lean
import Init.Internal.Order.MonadTail
attribute [local partial_fixpoint_monotone] Lean.Order.MonadTail.monotone_bind_right
```

Eremos does this since [`1f6df91`](https://github.com/ajreynol/eremos/commit/1f6df91), and Noesis
now [proves its reader correct](spec.md#eremos) for texts without definitions and datatypes.

The other tools also call themselves in the middle of a computation, such as for each argument of a
term. There `partial_fixpoint` does not apply in these monads, and Lean needs a measure that
decreases, such as the size of the S-expression. Telos does this since
[`1b22289`](https://github.com/ajreynol/telos/commit/1b22289), and Noesis now
[proves its parser correct](spec.md#teloss-parser) for the same kind of texts.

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

## Eremos: calls of a defined function under quantifiers

**Reported** as [ajreynol/eremos#1](https://github.com/ajreynol/eremos/issues/1).

Eremos remembers the term of each call of a defined function, by its name and arguments
(`Builder.calls`). A bound variable's name in a term is how many variables are bound around it.
So where a body has a quantifier, a second call under a different number of quantifiers gets a term
with the names of the first. In this file, checked with Eremos `73c0968`, the second `(f 1)` is
under a quantifier, and its `z` still has the name for a variable that is under none:

```smt2
(set-logic ALL)
(define-fun f ((y Int)) Bool (forall ((z Int)) (distinct z y)))
(assert (f 1))
(assert (forall ((x Int)) (or (f 1) (= x 0))))
(check-sat)
```

**Eremos's answers are not affected**, since only the names of bound variables differ. But the
terms are not the ones that writing the body out would give, so Noesis refuses the file, and a
proof about definitions would have to allow for other names. **Request.** Add the number of bound
variables to the key of `calls`.

## Eremos: numerals in a logic of reals

**Resolved in Telos** by [`70accb0`](https://github.com/ajreynol/telos/commit/70accb0).

In a logic with reals and no integers, SMT-LIB and cvc5 read `1` as a real. Eremos knows these
logics by a name that *ends* in `LRA`, `NRA` or `RDL`. It reads integers in cvc5's `QF_NRAT` and
`QF_UFLRAFS`. cvc5 looks for these letters anywhere in the name. Checked with cvc5 1.5.0 and Eremos
`73c0968`.

Noesis refuses such a file. We know of no wrong answer from this: sums, products and comparisons of
whole numbers are the same for both. **Request.** Read numerals by the logic, with cvc5's rule.

## Telos: a datatype called `Type`

Telos gives **wrong answers** when a datatype is called `Type` and a constant has that sort. This
file is `unsat`, and cvc5 1.5.0 says so. Telos `70accb0` and `9842fe7` answer `sat`:

```smt2
(set-logic ALL)
(declare-datatypes ((Type 0)) (((a) (b))))
(declare-const x Type)
(declare-const p Bool)
(assert false)
(check-sat)
```

With `(assert (not p))` and `(assert true)` in place of `(assert false)`, the file is `sat` and
Telos answers `unsat`.

`prepareScript` takes `(declare-const x Type)` for Eunoia's way to declare a sort, unless
`typeDeclared` is set. It is set for `(declare-sort Type 0)`, but not for a datatype. So the
constant gets no entry in `items`, while `Elab.readInputs` does return a node for it. Every later
item then gets the node of the one before it, and the last assertion is lost.

Telos's theorems are about the nodes that `inputAssertions` returns, so they do not rule this out.
Noesis refuses both files, since the terms differ. **Request.** Set `typeDeclared` for datatypes
too, or let the reader say which item each node belongs to.

## Telos: bound variables are kept by the text of their sort

Telos builds a bound variable once for each name and *text* of a sort (`State.bvars`). If the text
later stands for another sort, a quantifier gets variables of the old one. Here the second
assertion is about the declared sort `Int`, and may be true if that has one element:

```smt2
(set-logic UF)
(assert (forall ((x Int) (y Int)) (= x x)))
(declare-sort Int 0)
(assert (forall ((x Int) (y Int)) (= x y)))
(check-sat)
```

Telos `70accb0` answers `unsat`. This is not a wrong answer to a valid problem, since `UF` has no
`Int` before the declaration, and cvc5 1.5.0 refuses the file for that. We know of no file that
cvc5 accepts and that has this problem. Noesis refuses it. **Request.** Use the sort itself in the
key of `bvars`, or empty `bvars` when a sort is declared.

## cvc5: a declared sort with a built-in name

**Reported** as [cvc5#13461](https://github.com/cvc5/cvc5/issues/13461).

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

cvc5 1.5.0 and cvc5 `94cdee7037` answer **`unsat`**, also with `--strict-parsing`. They answer
`sat` if the sort is called `MySet`. cvc5 ignores the declaration and uses its own sets, of which
there are four over `Bool`. `Smt2State::getParametricSort` compares the name with `Set`, `Bag` and
`Seq` before it looks for a declared sort. It does so only if the logic includes the theory, so the
answer in `QF_UF` is right.

**Request.** Use the declared sort, or refuse the declaration. Telos did the same, and uses the
declared sort since `9842fe7`.

## cvc5, Logos and Telos: a comment that ends at a carriage return

**Reported** to cvc5 as [cvc5#13462](https://github.com/cvc5/cvc5/issues/13462).

In [SMT-LIB](https://smt-lib.org/language.shtml), a comment ends at the first line feed or
carriage return. The lexers of cvc5 (`smt2_lexer.cpp`), Logos (`Logos/Sexp.lean`, which Kairos
uses) and Telos (`Telos/Core/Sexp.lean`) end it only at a line feed. In this file, `\r` stands for
a carriage return:

```
(set-logic ALL)
; a comment\r(assert false)
(check-sat)
```

cvc5 1.5.0, cvc5 `94cdee7037` and Telos `9842fe7` answer `sat`. Eremos reads the assertion and
answers `unsat`. A file with `\r\n` at the end of each line is read correctly.

**Request.** End a comment at a carriage return too, or refuse one that no line feed follows.
Noesis gives [no meaning](spec.md#from-text-to-meaning) to such a file.
