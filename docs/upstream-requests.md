# Upstream requests

## Kairos request for reading reference assertions

**Optional performance improvement.** The [Noesis reference checker](../probes/kairos/KairosTheories.lean)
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
The [Noesis reference checker](spec.md#theories-through-logos) uses this proof format.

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
the functions that read a problem without `partial`. Checked on 2026-12-25, and Telos on 2026-12-27:

| tool | files | `partial` functions |
| --- | --- | ---: |
| Eremos `c5f62ce` | `Eremos/Sexp.lean`, `Eremos/Reader.lean` | 0 |
| Kairos `7169328` | `Kairos/Reference.lean` | 4 |
| Logos `0f941182` | `Logos/Sexp.lean`, `Logos/Parser/Core.lean`, `Logos/Parser/Datatypes.lean` | 37 |
| Telos `cfd11ed` | `Telos/Frontend/Elab.lean`, `Script.lean`, `DefinitionOrder.lean` | 0 |

A `while` loop is no obstacle in Lean 4.36. For a function whose recursive calls all come last,
as in Eremos, `partial_fixpoint` in place of `partial` gives the equations and needs no proof of
termination. In `Except` and `StateT` it needs a rule from Lean's own library:

```lean
import Init.Internal.Order.MonadTail
attribute [local partial_fixpoint_monotone] Lean.Order.MonadTail.monotone_bind_right
```

Eremos does this since [`1f6df91`](https://github.com/ajreynol/eremos/commit/1f6df91), and Noesis
now [proves its reader correct](spec.md#eremos) for most texts.

The other tools also call themselves in the middle of a computation, such as for each argument of a
term. There `partial_fixpoint` does not apply in these monads, and Lean needs a measure that
decreases, such as the size of the S-expression. Telos does this since
[`1b22289`](https://github.com/ajreynol/telos/commit/1b22289), and Noesis now
[proves its parser correct](spec.md#teloss-parser), also for texts with definitions.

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

**Resolved** by [`05c86b8`](https://github.com/ajreynol/eremos/commit/05c86b8), after our report in
[ajreynol/eremos#1](https://github.com/ajreynol/eremos/issues/1).

Eremos remembers the term of each call of a defined function. It did so by the function's name and
arguments. But a bound variable's name in a term is how many variables are bound around it. So a
second call under a different number of quantifiers got a term with the names of the first. In this
file the second `(f 1)` is under a quantifier:

```smt2
(set-logic ALL)
(define-fun f ((y Int)) Bool (forall ((z Int)) (distinct z y)))
(assert (f 1))
(assert (forall ((x Int)) (or (f 1) (= x 0))))
(check-sat)
```

Eremos's answers were not affected, since only the names of bound variables differed. But Noesis
refused such a file. Eremos now also remembers the number of bound variables. With Eremos `c5f62ce`
both read the same terms, and the file is one of [our tests](../probes/eremos/TheoryTests.lean).

## Eremos: numerals in a logic of reals

**Resolved in Telos** by [`70accb0`](https://github.com/ajreynol/telos/commit/70accb0).

In a logic with reals and no integers, SMT-LIB and cvc5 read `1` as a real. Eremos knows these
logics by a name that *ends* in `LRA`, `NRA` or `RDL`. It reads integers in cvc5's `QF_NRAT` and
`QF_UFLRAFS`. cvc5 looks for these letters anywhere in the name. Checked with cvc5 1.5.0 and Eremos
`c5f62ce`.

Noesis refuses such a file. We know of no wrong answer from this: sums, products and comparisons of
whole numbers are the same for both. **Request.** Read numerals by the logic, with cvc5's rule.

## Eremos: names of the theory of strings

A text can give a name of the theory of strings to something else, also in a logic with strings:

```smt2
(set-logic ALL)
(assert (! (= 1 2) :named re.none))
(assert (= re.none re.none))
(check-sat)
```

Eremos then reads `re.none` as the assertion. cvc5 1.5.0 refuses this file, and SMT-LIB does not allow it.
Without strings in the logic such a name is free. Noesis reads no names from `:named`, so its proof about Eremos's
reader leaves out these texts, and it refuses the file if a term changes. Checked with Eremos `c5f62ce`. We know of
no wrong answer for a text that SMT-LIB allows. **Request.** Refuse the names of the theory of strings if the logic
has strings, as Eremos does for `true` or `+`.

## Telos: a datatype called `Type`

**Resolved** by [`7b30394`](https://github.com/ajreynol/telos/commit/7b30394).
Telos `70accb0` gave wrong answers when a datatype was called `Type` and a constant had that sort. It
answered `sat` for this file, which is `unsat`:

```smt2
(set-logic ALL)
(declare-datatypes ((Type 0)) (((a) (b))))
(declare-const x Type)
(declare-const p Bool)
(assert false)
(check-sat)
```

Telos took `(declare-const x Type)` for Eunoia's way to declare a sort, and so gave each later
assertion the term of the one before it. It no longer has that form, and it refuses a script if
there are not as many terms as commands that need one. Noesis refused such files.

## Telos: bound variables are kept by the text of their sort

**Resolved** by [`7b30394`](https://github.com/ajreynol/telos/commit/7b30394).
Telos builds a bound variable once for each name and text of a sort. In `70accb0`, a quantifier got
variables of the old sort if the text later stood for another one. Telos now also tells them apart by
how many commands come before. No file that cvc5 accepts was known to be affected.

## Telos: an instance that is made twice

**Resolved** by [`cfd11ed`](https://github.com/ajreynol/telos/commit/cfd11ed).
Telos `7b30394` refused this file. It is `unsat`, as `f2` of `e` gives a `(P (P Int))` and its field
`x` a `(P Int)`:

```smt2
(set-logic ALL)
(declare-datatypes ((P 1) (D 0))
  ((par (X) ((p (x X)))) ((d (f1 (P Int)) (f2 (P (P Int)))))))
(declare-const e D)
(declare-const z (P Int))
(assert (= z (f1 e)))
(assert (= z (x (f2 e))))
(assert (not (= (f1 e) (x (f2 e)))))
(check-sat)
```

If a field of a block applied a datatype of the same block inside another one, then Telos made
`(P Int)` twice, with two names, and the second replaced the first in the table. The two were different
sorts, so the last two assertions were ill-typed. No wrong answer is known to have come of it. Telos now
uses an instance that was made meanwhile, and never replaces one. So the proof about its parser no longer
needs a check that each was made once. Telos also declares all names of a block first, so that an
argument can name a later datatype of the block.

## Telos: a function called `divisible`

**Not yet reported.** Telos `cfd11ed` answers `unsat` for this file, which is `sat`:

```smt2
(set-logic QF_UFLIA)
(declare-fun divisible (Int Int) Bool)
(assert (not (divisible 2 4)))
(assert ((_ divisible 2) 4))
(check-sat)
```

The text may declare a function called `divisible`, as the theory only has `(_ divisible n)`. But
Telos has no declaration of `divisible` with an index. So `app` in `Telos/Frontend/Elab.lean` reads
`((_ divisible 2) 4)` as `(divisible 2 4)`, and then finds the function of the text. The same happens
if the text defines the function. Noesis refuses such files, as the two sides read different terms.

**Request.** Look only for the operator when `(_ f i)` is read in this way, and not for a name that the
text declares.

## Telos: `check-sat-assuming`

**Not yet reported.** Telos `cfd11ed` refuses a script whose query is `(check-sat-assuming (t …))`. This is
documented, and no wrong answer comes of it. Kairos and Eremos read such a query, and so does Noesis. Of cvc5's
regressions in safe mode, 496 have it as their only query.

**Request.** Read it as an assertion of each `t` before a `check-sat`, if it is the only query. That is what
SMT-LIB says it means, and what Kairos does.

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

## cvc5 and Logos: a comment that ends at a carriage return

**Reported** to cvc5 as [cvc5#13462](https://github.com/cvc5/cvc5/issues/13462).
**Resolved in Telos** by [`7b30394`](https://github.com/ajreynol/telos/commit/7b30394).

In [SMT-LIB](https://smt-lib.org/language.shtml), a comment ends at the first line feed or
carriage return. The lexers of cvc5 (`smt2_lexer.cpp`) and Logos (`Logos/Sexp.lean`, which Kairos
uses) end it only at a line feed. In this file, `\r` stands for
a carriage return:

```
(set-logic ALL)
; a comment\r(assert false)
(check-sat)
```

cvc5 1.5.0 and cvc5 `94cdee7037` answer `sat`. Eremos and Telos read the assertion and answer
`unsat`. A file with `\r\n` at the end of each line is read correctly.

**Request.** End a comment at a carriage return too, or refuse one that no line feed follows.
Noesis gives [no meaning](spec.md#from-text-to-meaning) to such a file.
