# What Noesis proves

Noesis is building Lean definitions and verified readers for **the SMT-LIB
problems and CPC proofs of cvc5's safe mode**. Each format has a different role.

| language | files in scope | the definition gives | governed by |
| --- | --- | --- | --- |
| **SMT-LIB 2** | safe-mode problem files (`.smt2`), including the one a proof's `reference` names | the value of each assertion under an interpretation of its declared symbols | the SMT-LIB standard |
| **Eunoia** | the parts of `Cpc.eo` needed to read the target proofs | the term each expression stands for, given the declarations before it | the Eunoia user manual and Ethos |
| **CPC** | proof files (`.cpc`) emitted for those problems | the value of each assumption in a model of CPC's operators | Eunoia's rules over the corresponding `Cpc.eo` |

A definition is meant to be read by a person. A parser is a Lean function from
a file's characters to a checker's terms, with a theorem that it agrees with the
definition.

**The goal is such a theorem for the parser of each tool**: Eremos, Kairos with Logos, and
Telos. Noesis's own readers have one. [Eremos's](#eremos) and [Telos's](#teloss-parser) now have one
for most texts, also with definitions and datatypes. Their answers on
these texts need no comparison. For the rest, Noesis compares the terms for each file, which proves an
accepted answer but not that the parser is right on other files.
[What comes next](#what-comes-next) lists what is in the way.

## Scope

- **SMT-LIB problems.** Target cvc5's `--safe-mode=safe` with proof production,
  starting with non-incremental scripts with one query, `check-sat` or `check-sat-assuming`.
  [cvc5 safe mode](https://cvc5.github.io/docs/cvc5-1.4.2/options.html#lbl-option-safe-mode)
- **CPC proofs.** Read the proof text and corresponding `Cpc.eo` signature for
  that profile. Use `--dag-thresh=0` to avoid printer-introduced `let` in proof terms.
  [cvc5 CPC output](https://cvc5.github.io/docs/cvc5-1.4.2/proofs/output_cpc.html)
- **Eunoia signatures.** Support the declarations, attributes, macros, typing
  and evaluation needed by the target CPC terms. This includes resolving
  overloads and inferring typed nil terminators. Use the Eunoia manual and Ethos
  as references for these constructs.

**Out of scope** is what safe mode refuses, such as constant arrays, floating-point numbers and
transcendental functions, and also `:named`, `match`, `lambda` and `(is-C x)` for `((_ is C) x)`. None
of these is a milestone.

Reader agreement applies to accepted texts from any producer. Record the cvc5
revision, invocation and signature snapshot when measuring safe-mode coverage.
[Safe-mode baseline](#safe-mode-baseline)

## Why the input text matters

[Run the examples](../README.md#try-both-solver-answers) with two problems
that declare the same Boolean constants and differ in one occurrence of a name.

| Problem | Assertions | Reason for the answer |
| --- | --- | --- |
| [`sat.smt2`](examples/sat.smt2) | `p`, `(not q)` | Setting `p` to true and `q` to false satisfies both. |
| [`unsat.smt2`](examples/unsat.smt2) | `p`, `(not p)` | Either value of `p` falsifies one assertion. |

A solver that read `q` as `p` in the first problem could correctly refute the
terms it saw and still give the wrong answer for the file. The
[Telos test called “other variable”](../probes/telos/TheoryTests.lean)
simulates exactly that error. It gives Noesis the first problem's text and
the second problem's parsed assertions. Noesis detects the mismatch before
calling the solver.

The [CPC proof](examples/unsat-reference.cpc) derives `false` from `p` and
`(not p)`. [The Kairos check](#theories-through-logos) succeeds
for `unsat.smt2`. For `sat.smt2`, the problem readers agree, but Kairos
rejects the proof because `(not p)` is absent from the problem. A
[standalone proof](#standalone-cpc-reader) has to supply its own declarations.
Its conclusion concerns the assumptions in the proof itself.

Noesis reads the problem independently of the tool. Lean proves that each term it
builds has the value of its assertion in every model. The terms that the tool
solved or checked then have to be the same ones. Lean proves that for most texts, and
otherwise Noesis compares them. The direction of the argument depends on the answer.

- For `sat`, a model of the solver's terms gives a value of the right sort
  for each declared constant and satisfies every source assertion. This
  proves existence. Checking a printed model would require a separate theorem.
- For `unsat`, any satisfying assignment for the text would give a model
  of the refuted terms, a contradiction. Lean also proves that every
  assertion has a value under every assignment of the declared sorts.

These implications hold for every successful integrated call with a definite
answer. The examples exercise particular calls. The [trust review](frontend.md#10-what-has-to-be-trusted)
explains how to inspect the definitions and audit the proofs.

## The theorems they are for

The checks of [Telos and Eremos](#theories-through-logos) prove
[`SatisfiableText` for `sat` and `UnsatisfiableText` for `unsat`](#smt-lib-problem-files).
The Kairos check proves the same `UnsatisfiableText` conclusion when it accepts a proof
for the problem.

**With the problem**, as ethos's `reference` and kairos's `--reference` give it:

> **The problem file, as SMT-LIB defines it, is unsatisfiable.**

This follows from three facts:

1. **The checker's theorem, as today:** the assumption terms cannot all hold.
2. **Each assumption term is one of the problem's assertion terms.** This is
   the check `reference` makes. The checker must interpret the declarations
   used by both sides consistently.
3. **The problem parser agrees with the SMT-LIB definition.** Each assertion
   term it returns has the value its text has. The theorem also needs every
   assertion to have a Boolean value under each sorted interpretation.

The proof parser is not among them. If it misreads an assumption, the term it
produces still has to be one of the problem's assertions. So, with the problem,
the parser to verify is the SMT-LIB one.

**Fact 3 needs a fact about operators.** The problem parser builds terms in
CPC's signature, where `(or a b c)` is `(or a (or b (or c false)))`. That has
the SMT-LIB value only because `or` is associative and `false` is its identity.
Eunoia does not require that of a nil terminator, so the theorem assumes it, and
each calculus proves it for its operators. `Link` in
[`Problem.lean`](../Noesis/Proof/Problem.lean) states it, with the other facts about
a model of the signature that SMT-LIB's reading needs.

The [generic problem theorem](../Noesis/Proof/ProblemAgrees.lean)
`unsatisfiable_of_refuted_assumptions` composes these facts given a `Link`
and definedness. The [Kairos check](#theories-through-logos) does not use it.
Kairos already combines facts 1 and 2 for its parsed assertions, and Noesis
proves fact 3 with Logos's operators, without a signature.

**Without the problem:**

> **`Refuted proof`: the proof's assumptions, as written, cannot all hold.**

`Refuted` is stated on s-expressions with the CPC definition. `RefutedText`
connects that statement to the original text through the lexical and proof
grammars and the standalone restriction. The
standalone reader's `refutedText_iff` reduces the text claim to refutation of
the declarations and assumptions it returns. The standalone Kairos integration
proves that the values of those terms agree with the terms in its soundness
theorem for the supported fragment. In all three bugs fixed by Logos #552,
Logos printed `correct` for proofs whose assumptions were satisfiable.

## From text to meaning

| layer | the definition | the parser |
| --- | --- | --- |
| bytes to characters | none: UTF-8 decoding is trusted | Lean's |
| characters to s-expressions | a grammar, as a relation between characters and a list of `Sexp`: `Reads` in [`Lexer.lean`](../Noesis/Lexer.lean) | a lexer and bracket matcher, `readChars` in [`Proof/Lexer.lean`](../Noesis/Proof/Lexer.lean), proved to return exactly what the grammar allows |
| s-expressions to concrete trees | the Lean grammar equations in [`SmtLib/Syntax.lean`](../Noesis/SmtLib/Syntax.lean) and [`Eunoia/Syntax.lean`](../Noesis/Eunoia/Syntax.lean) | [`SyntaxReader.lean`](../Noesis/Proof/SyntaxReader.lean) composes each grammar with the verified lexer |
| concrete trees to meaning | interpretation in an SMT-LIB structure or elaboration in a Eunoia scope | a reader into the checker's terms, with an agreement theorem for the supported fragment |

The grammars are close and not equal. A CPC proof writes the rational `49/100`,
which is not an SMT-LIB token, where its problem file writes the decimal `0.49`.
Noesis uses the Ethos proof lexicon for both. The SMT-LIB term grammar then
rejects rationals and numerals with leading zeros such as `007`.

**A problem has no reading where tools divide its text differently.** `(+ x 4z)` has the
arguments `x`, `4` and `z` for cvc5, and Telos and Eremos refuse it. A carriage return in the
line of a comment ends the comment in the SMT-LIB standard, in Eremos and in Telos. cvc5 and Ethos
skip the rest of the line, and so miss an assertion that is there: cvc5 then answers `sat` where
Eremos and Telos answer `unsat`. Noesis gives such texts no meaning, so no answer holds for
them. Of the 4,496 files of up to 300 kB in cvc5's `regress0` and `regress1`, two are affected,
both by tokens that touch.

The
[concrete grammar guide](frontend.md#31-concrete-grammars) explains which
checks happen before a scope or model is available. The BNF next to each
definition describes the supported fragment.

## Binding: where the languages differ

**SMT-LIB scopes names lexically. Eunoia does not scope variables at all.** A
Eunoia variable is its name and its type. A binder binds every occurrence of
that variable in its body, and substituting a term does not rename anything. The
manual says so at [ethos `e13c7a42`, line 635](https://github.com/cvc5/ethos/blob/e13c7a42/user_manual.md?plain=1#L635):
*"The macros `eo::define` and `define` rely on this: their substitution captures
variables."* At line 170 it calls `define` a "(hygienic)" macro. Sapheneia
records the two sentences as
[EOM-16](https://github.com/ajreynol/eunoia/blob/75fd0d0f/tools/sapheneia/docs/feedback.md#eom-16).

**Ethos does both, in different senses.** A `define`'s free symbols are read
where it is written, and its parameters capture the variables of its arguments.
These are the probes in [`../probes/binding/`](../probes/binding/), run on
2026-12-11 against ethos `e13c7a42`:

| probe | in a proof | ethos reads it as | lexical scope reads it as |
| --- | --- | --- | --- |
| 1 | `(forall ((\|x\| Int)) (P x))` | `(forall ((x Int)) (P x))` | the same |
| 2 | `(define f ((y Int)) (P x))`, with `x` declared, then `(forall ((x Int)) (f c))` | `(f c)` is `P` of the declared `x`, not of the bound one | the same |
| 3 | `(define f ((y Int)) (forall ((x Int)) (P y)))`, then `(forall ((x Int)) (f x))` | `(forall ((x Int)) (forall ((x Int)) (P x)))`: the argument is captured | ∀x. ∀x′. P x |
| 5 | `(define t () (P (@var "x" Int)))`, then `(forall ((x Int)) t)` | `(forall ((x Int)) (P x))`: the binder binds `t`'s variable | no value for the variable |
| 6 | `(let ((y c)) (P y))` | refused: a proof has no `let` | `(P c)` |

Probe 4 is the control for probe 3: ethos rejects the reading without capture.

**cvc5's proofs rely on probe 5.** cvc5 prints a shared subterm once, as a
`define` with no parameters, and the subterm may mention a bound variable:

```
(define @t6 () (@var "l_s324" U))
```

`@t6` is then used inside a binder of that variable. So the CPC definition has
to follow Eunoia here, and a definition that scopes names lexically does not
describe the proofs cvc5 writes. The SMT-LIB definition must not follow Eunoia:
a problem file's `let` does not capture, and ethos refuses one that would.

## What each definition says

### SMT-LIB problem files

**`Satisfiable problem`** means that some interpretation of the declared
symbols, each a value of its declared sort, makes every assertion true.
`SatisfiableText` additionally requires a lexical reading of the text.

- **The meaning is defined directly on concrete trees.** A `let`
  binds a name to its expression, read where the `let` is written, a
  quantifier binds a name to each value of its sort, and a `define-fun` names a
  function. Nothing is substituted, so nothing can capture.
- **A `let` binding is worked out where its name is used**, as a `define-fun`
  with no parameters is. So a binding that is never used need not have a value,
  as with substitution. In SMT-LIB every well-sorted term has a value, so the
  choice matters only for text that is not, and it is the one under which a
  reader that substitutes can agree with the definition: a quantifier's value
  does not depend on its body having one, so with a strict `let`,
  `(let ((y e)) (forall ((x Int)) y))` would have no value where its
  substitution has one.
- **The problem ends at the first query.** The grammar checks
  declarations, definitions, assertions and metadata through that command.
  Metadata payloads are opaque. Later text must still form s-expressions.
- **`(check-sat-assuming (t …))` asserts each `t`, and then asks.** SMT-LIB defines it as the question
  whether the assertions and the assumptions can be true together. Since SMT-LIB 2.7, an assumption can be any
  formula.
- **The caller supplies** the sorts and the theory operators. An operator is
  applied to all of its arguments at once, as SMT-LIB writes it. Logos's model
  is the intended one.
- **`define-const` is a `define-fun` with no parameters**, read as such by the
  grammar.
- **A declared name hides the theory's symbol of that name.**
- **`(as f S)` is what `f` names in scope**, if its value has the sort `S`. So `S` only confirms the
  sort of a variable, a declared symbol or a defined one, and `((as f S) t)` is `(f t)` with the sort
  `S`. If the sort is another one, the term has no meaning. After `(let ((nil x)) …)`, `(as nil L)` is
  thus `x`, even if `nil` is a constructor of `L`. Only where `f` still names a constructor does `S`
  say which datatype it is of, and only where nothing in scope is called `f` is it the theory's
  symbol, as in `(as seq.empty (Seq Int))`. cvc5 and Telos do the same, and so does Eremos, which
  does not read `((as f S) t)`.
- **`:named` gives no name.** `(! t :named n)` is `t`, and `n` is not in scope
  afterwards. This is a choice: a text that uses `n` has no meaning, so no answer
  for it holds here.
- **A pattern changes no value.** `(! t :pattern (p))` is `t`. The grammar reads `p` as a term, and its
  sorts must be declared. The readers that solvers are compared with also refuse a `p` that is not
  well sorted.
- **An assertion may have no value** under an interpretation that gives a
  symbol a value outside its sort, and the file keeps its meaning.
  `Unsatisfiable` asks for values only under interpretations that give every
  symbol a value of its sort.
- **A `define-fun` is a definition here.** Ethos's `reference` reader turns it
  into an assertion instead: `(= c t)`, or a quantified equation. The two have
  the same models once the symbol has its defined value. The definition does not
  need that theorem. The Kairos integration does, and
  [proves it](#theories-through-logos) for problems that only apply functions.

### Eunoia signatures

**The term an expression stands for**, given the declarations before it.

- **This definition builds a term**, because the manual defines Eunoia's terms
  by building them: sugar is expanded, a `define` is expanded, and what is left
  is the term. A term is a curried application of declared constants, a literal,
  or a variable, which is a name and a type.
- **What it covers.** Declarations and their attributes. `define`, with its
  free symbols read where it is written and its arguments captured as above.
  Binders declared with `:binder` and application sugar where needed by CPC,
  including the associativity attributes and their nil terminators,
  `:chainable`, `:pairwise` and `:arg-list`.
  [Sapheneia's desugaring algorithm](https://github.com/ajreynol/eunoia/blob/75fd0d0f/tools/sapheneia/docs/manual.md#45-the-desugaring-algorithm)
- **The input is a flattened signature.** `declare-type`, `declare-oracle-fun`
  and forms of `program` without `:signature` now fail the grammar. Previously
  the elaborator could record their names as `outside`. That status still
  applies to recognized declarations with unsupported features.
- **Types decide the term in two places.** A name declared twice is
  overloaded, and stands for its most recent declaration whose application has
  a type: CPC's `(- a)` is the second `-` and `(- a b)` the first. A nil
  terminator that mentions a parameter is inferred from the first argument's
  type: CPC's `(+ a b)` ends in `($arith_mk_zero Int)`, evaluated to `0`, when
  `a` is an integer. Ethos does both, in `getOverloadInternal` and
  `evaluateNil`. On 2026-12-12 the maintainer chose that noesis define this
  typing itself rather than take it from the caller.
- **Typing and evaluation follow ethos's `TypeChecker`.** `(f a)` has a type if
  `f`'s type is `(-> D R)` and `D` matches `a`'s type. The type is `R` with the
  matching parameters substituted, then evaluated. Every subterm needs a type,
  and none may be ground and stuck. A parameter written as an argument is an
  argument of the constant's type, quoted if the type mentions it, as in CPC's
  `(extract 1 0 v)`.
- **Evaluation is parameterized by the scope.** `elabSignature` reads declarations
  into the supplied initial scope, and `readTerm` uses the resulting scope.
  Ordinary `program` declarations contribute their ordered cases. Evaluation
  runs the first matching case on ground, unstuck arguments. The fragment
  supports calls to programs declared earlier. Native operators contribute an
  arity and a reduction function from the initial scope. The CPC reader uses
  [`Eunoia/Ethos.lean`](../Noesis/Eunoia/Ethos.lean) for the reductions of
  `eo::requires`, `eo::to_bin`, `eo::not`, `eo::len`, `eo::neg`, `eo::add`,
  `eo::mul` and `eo::gt`. Correspondence with Ethos for this instance depends
  on those supplied reductions.
- **Elsewhere a declared type does not matter to the term.** CPC's `<` is
  declared with a type, and `(< a b c)` is `(and (< a b) (and (< b c) true))`
  whatever its arguments' types. Whether a proof's terms are well typed is not
  part of the definition.
- **Literals are read as ethos reads them.** `-5` is a numeral and `2/4` the
  rational `1/2`. In a proof a decimal is a rational and a hexadecimal a binary,
  as ethos makes them by default.
- **What it leaves out.** General Eunoia typing and evaluation beyond what
  CPC term reading needs, and the meaning of proof rules.

### CPC proofs

**`Refuted proof`**: the file has a meaning under every interpretation of its
declared constants, and under none of them are all of its assumptions true.

- **A CPC proof is a Eunoia file over `Cpc.eo`.** Its terms are read by the
  Eunoia definition with CPC's declarations in scope. Then they are valued in a
  model of CPC's operators. Logos's model is the intended one.
- **The definition is parameterized over the signature.** A binder gets its
  variable list shape from the signature's `:binder`. Coverage is measured on
  the safe CPC signature and the programs needed to read its terms.
- **The grammar checks every command.** Declarations, `define` and `assume`
  determine the top-level assumptions. The grammar retains `step`,
  `assume-push` and `step-pop` for inspection. Validating each inference
  belongs to the proof checker.
- **The first fragment uses what safe-mode cvc5 prints** for Booleans and integers:
  declarations, `define` with no parameters, `assume`, and binders over `@var`
  variables.
- **A proof has no `let` and no `eo::` operators.** Ethos refuses both, and the
  definition need not give them a meaning.
- **`Refuted` asks that each declared type denote a sort.** Otherwise no
  interpretation sorts the constants, and any assumptions would count as refuted.
  `RefutedTerms` says the same of any constants and terms, so that a problem's
  terms can be judged as a proof's are.

## Verified parsers

A parser is a total Lean function from a file's characters to a checker's
terms. It combines the lexer, concrete grammar and reader of its language.
Three things are stated about each one:

1. **It agrees with the definition.** If it returns terms, then under every
   interpretation each term has the value its text has. For a Eunoia
   signature, it returns the term the definition gives.
2. **It accepts what the supported fragment requires.** For CPC and SMT-LIB,
   test paired safe-mode inputs and proofs in the fragment. For Eunoia, test
   the parts of the corresponding signature those terms depend on. The
   [Kairos tests](../probes/kairos/TheoryTests.lean) exercise paired inputs.
3. **It may refuse.** Ethos and logos refuse a `let` that would capture, and a
   Noesis parser may too. An unsupported construct must fail the whole read
   when its meaning is needed for the theorem. The diagnostic CLI can step
   past such a command to show later terms.

**The terms are the checker's.** The signature, the type of terms, and how a
Noesis term maps to the checker's are parameters, as they are in Logos's shared
parser.

**The functions are total.** Logos's term reader is `partial`, so nothing can be
proved about it as it is written. A noesis parser recurses on structure, or on a
measure.

## Trust and checker integration

The reader theorems relate parsed terms to the lexical grammar, concrete
grammar and language semantics. Lean checkers such as Kairos, Logos and Telos
can supply their own terms and models. Each integration must prove how
the values correspond and establish soundness of the proof rules.

The [standalone check](#standalone-cpc-reader) concludes refutation relative
to a signature and a model. The [results about problems](#theories-through-logos)
take the meaning of the operators from Logos. **Logos is the reference semantics.** Noesis
defines how a file is read, and does not define the theories again. A person has to
review both: the grammar and the scopes here, and Logos's SMT semantics.

Independent implementations can use the definitions for differential testing.
The probes compare the lexical grammar and Eunoia terms with Ethos.
[Test probes](README.md)

Run `lake build Noesis` and `lake env lean probes/trust/Measure.lean` from the
repository root to measure the specification, reader and model-interface
dependencies, including the concrete Ethos scope. The probe counts unique lines
covered by Lean's source ranges for reachable Noesis declarations. It visits
declaration types and definition bodies, then audits the selected theorems'
proof bodies for axioms. The line counts measure the local code to review.
Language fidelity and Lean's kernel also matter. An executable verdict further
depends on decoding the file and executing the checked function faithfully.
The [review guide](frontend.md#10-what-has-to-be-trusted)
gives the counts and the dependency checks enforced by the probe.

## How far the code is from this

As of 2026-12-27, `lake build Noesis noesis` checks the Noesis library and CLI.
The optional Telos, Eremos and Kairos integrations use their respective verification builds.

| part | exists | missing |
| --- | --- | --- |
| characters to s-expressions | [`Lexer.lean`](../Noesis/Lexer.lean): ethos's lexical grammar for signatures and for proofs. [`Proof/Lexer.lean`](../Noesis/Proof/Lexer.lean): a reader, and `readChars_iff`: the reader returns exactly the readings the grammar allows, so a text has at most one. `noesis tokens` prints the tokens | SMT-LIB's narrower grammar, if a problem parser needs it |
| concrete grammars | all three [syntax readers](../Noesis/Proof/SyntaxReader.lean) have agreement theorems and [kernel-checked examples](../Noesis/Proof/SyntaxExamples.lean) | full language coverage and external conformance proofs |
| SMT-LIB | [`SmtLib.lean`](../Noesis/SmtLib.lean) defines `SatisfiableText` and `UnsatisfiableText`. [`Problem.readText`](../Noesis/Proof/Problem.lean) reads declarations of constants and functions, `let`, quantifiers, `assert` and `check-sat`. [`unsatisfiableText_iff`](../Noesis/Proof/ProblemAgrees.lean) connects a successful read to the first query given a `Link`. [`LogosTheories.readProblem`](../probes/logos/Reader.lean) reads far more, into Logos's terms | [what is left](#what-comes-next) of safe-mode input. The definition has no recursive definitions |
| Eunoia | [`Eunoia.lean`](../Noesis/Eunoia.lean) defines term elaboration, including binding, macros, application sugar, literals, overloads and typed nil terminators. `noesis signature` and `noesis proof` print the terms it gives a file | `as` and list operators where the safe CPC signature needs them |
| CPC | [`Proof/ProofReader.lean`](../Noesis/Proof/ProofReader.lean) proves agreement with the grammar and elaborator. [`Standalone.lean`](../probes/kairos/Standalone.lean) proves correspondence with Kairos's model on the initial fragment | semantics for `declare-sort` and datatypes, and wider coverage of assumption terms |
| Telos | [`solve_sat_correct` and `solve_unsat_correct`](../probes/telos/TelosAnswers.lean) for problem text. [`readScript_terms`](../probes/telos/TelosScript.lean): its parser reads the right terms in most texts, also with definitions and datatypes | validation of printed models |
| Eremos | [`solve_sat_correct` and `solve_unsat_correct`](../probes/eremos/EremosAnswers.lean) for problem text. [`readProblem?_terms`](../probes/eremos/EremosCommands.lean): its parser reads the right terms in most texts | |
| Kairos | [`check_correct`](../probes/kairos/KairosTheories.lean) for a problem and its proof, and [`refutedText_of_check`](../probes/kairos/Standalone.lean) for a standalone proof | a proof about its parser, and broader coverage of standalone proofs |

**The lexical grammar is ethos's, as far as testing can show.** The theorem
says the reader is the grammar. Whether the grammar is ethos's is checked by
[`probes/lexer/`](../probes/lexer/), which builds ethos's own lexer into a small
program and compares its tokens with `noesis tokens`. On 2026-12-11, against
ethos `e13c7a42`, they agreed on all 8,823 distinct `.eo`, `.cpc` and `.smt2`
files in the maintainer's checkouts (636, 338 and 7,849), each read as a
signature and as a proof, and on 20,000 random texts built from the places
where tokens meet. Both refused the same 404 files as proofs, among them cvc5's
finite-field literals such as `#f5m7`, which are not SMT-LIB. The grammar is
still trusted: a test is not a proof.

**The Eunoia definition gives ethos's terms on every probe.**
[`Probes.lean`](../Noesis/Proof/Probes.lean) proves, for the eight binding probes,
three more cases of binding, nine of sugar, two of declarations, eight of types
and ten literals, that the definition builds the term ethos `e13c7a42` builds,
or refuses what ethos refuses. The cases of types follow
[`probes/terms/typing.cpc`](../probes/terms/typing.cpc), where ethos built the
same 20 terms on 2026-12-12: CPC's `+`, `*`, `-`, `str.++`, bit-vector
operators and `distinct`, applied to constants such as `@purify` and
`zero_extend` whose parameters are written as arguments. Two of them state where the definition gives nothing and ethos
builds a term: a program case it cannot read, and an overloaded name with no
declaration that types. Each theorem is checked by evaluation in Lean's kernel. One case was learned from ethos and not
from the manual: a `define`'s parameter is not a variable, so a binder of the
same name in its body hides it. Probes 7 and 8 use a binder whose list has a
constructor of its own, so the definition is not tied to CPC's `eo::List`.

**CPC's signature is read whole.** `noesis signature` on eudaimonia's flattened
`Cpc.eo` finds 1,229 commands. All 631 rules pass the grammar and contribute
no terms to the scope. All 190 declarations
of its 189 constants are in the fragment: `-` is declared twice. The definition
reads the types of all but 7 of them: `lambda`, whose type needs a program that
calls itself; `seq.empty` and `set.empty`, which need `as`; `tuple`,
`tuple.select`, `tuple.update` and `@quantifiers_skolemize`, which need
operators on lists. A term is outside wherever one of those types would decide
it. 35 of the 153 `define`s are in the fragment, and 80 of the 251 programs,
though a program in the fragment may still have cases it cannot read. No
command lacks a meaning, so the definition gives the whole signature one, which
`Satisfiable` and `Refuted` need.

The 2026-12-19 grammar change preserved the classification of all 1,229
commands. On the three [term probes](../probes/terms/) and three standalone examples, 43 of
44 assumptions elaborated and all 43 agreed with Ethos `e13c7a42`. Assumption
`@m` in [`typing.cpc`](../probes/terms/typing.cpc) needs `(as seq.empty (Seq Int))`
for `str.++`. The grammar accepts ascriptions and elaboration still lacks them.

### Earlier unrestricted measurements

These runs used cvc5's unrestricted configuration. They record behavior of the
definitions and probes. The [safe-mode baseline](#safe-mode-baseline) measures
coverage for the target fragment.

**The definitions and Ethos agreed on every term both could print.**
[`probes/terms/`](../probes/terms/) reads each assumption through `noesis proof`
and through ethos, and compares the two. On 2026-12-12 it was run on 581 proofs,
those cvc5 `a307c0f7` gave for the unsat problems of its own regressions with
one query and no options in `regress0` and `regress1`, over `Cpc.eo`, against
ethos `e13c7a42`. `cvc5-proofs.sh` makes such proofs. The
definition reads 392 proofs whole, and all 672 of their assumptions are ethos's
terms. Read one command at a time, stepping over the ones with no meaning, it
reads 1,574 of the 2,035 assumptions: 1,561 agree, none differ, and ethos could
not print the other 13. Those are in one proof that declares its own `is`, a
name the signature has; ethos reads it as an overload, and the definition gives
such a proof no meaning. One proof timed out, as below. The probe files `literals.cpc`, `parameters.cpc` and
`anoieu-cases.cpc` agree in every case the definition reads.

**What keeps a proof out is now mostly what `Cpc.eo` lacks, and declarations a
proof makes.** Each proof the definition does not read whole was counted by the
first command it gives no meaning to. Of those 189, 83 use a symbol this
`Cpc.eo` does not declare, such as the relations, floating point, finite fields
and bags; 43 declare a sort and 34 a datatype, which need a meaning in
`Proof.lean` too; 15 need `as`, for the empty set or the empty sequence that ends
`seq.++`; 8 need `eo::list_nth`, through `tuple.select` or
`@quantifiers_skolemize`; 4 apply a `lambda`; 1 declares its own `is`; and 1
takes longer than the harness waits.

**Reading the definition is slow on shared terms.** The definition types a term
by walking it as a tree, and a proof's `define`s are its sharing. In one
proof, `ss-combine-large-substr`, each `define` uses the one before twice, and
`noesis proof` does not finish in 120 seconds. On every other proof it takes
under 20 seconds. The harnesses give up on a proof after a time limit and say
so.

**Two things were learned about the tools.** In the one problem with a
`define-fun` tried by hand, cvc5 printed the function's body with `let` inside a
proof's `define`, unless `--dag-thresh=0` was given, and ethos refused the
proof for it. Other projects here already pass the option. Ethos prints a string without
doubling its quotes, so the string `"` comes out as three quotes, which ethos
cannot read back; the harness reads ethos's output allowing for that.

### Problem reader and agreement

The first problem reader has an agreement theorem. It reads
declarations of constants and functions, `let`, `forall` and `exists`, `assert`
and `check-sat`, and applications of the signature's operators, desugared by the
Eunoia definition, so its terms are the ones a proof writes. A function declared
`(declare-fun f (Int Int) Bool)` has the type `(-> Int Int Bool)`, as cvc5
declares it in a proof. The SMT-LIB definition is read in the structure of a
model of the signature, `SmtLib.Structure.ofSignature`: a sort expression
denotes the sort of its term in the signature, and a declared function is
applied one argument at a time. Given a `Link`, which adds SMT-LIB's operators
and facts about the model, `readExpr_agrees` proves that each expression it
reads has the value `SmtLib.denote` gives it, or none when the definition gives
none, and `unsatisfiable_iff` that a problem it reads is `Unsatisfiable` exactly
when its terms are refuted, as `Noesis.Proof` says of a proof's assumptions. The
link states:

- for each operator, that applying it to values at once is applying the term
  the signature's sugar builds: for `or`, that it is associative with `false`
  as its identity;
- that every sort has a value, as SMT-LIB requires;
- that a value of `(-> A B)` is a function from `A` to `B`, applied one
  argument at a time. With the last fact, a value of `(-> Int Int Bool)` is what
  SMT-LIB's `declare-fun` asks of `f`.

**A `let` is substituted, and a capture is refused.** A name a `let` binds
stands for its expression's term. A variable is a name and a type, so in
`(exists ((x Int)) (let ((y x)) (exists ((x Int)) (not (= y x)))))`, putting
`(eo::var "x" Int)` in place of `y` would make it the inner `x`. The reader
refuses a name whose term mentions a variable that a quantifier has bound again
since the `let`. This generic reader refuses the substitution only when the
body actually uses the name. Ethos and [Kairos](https://github.com/ajreynol/kairos/blob/71693286a469e6668909cd5fb28753a2088b4ea9/Kairos/Reference.lean#L261-L296)
reject the potential capture at the inner binder even when `y` goes unused.
[Telos](https://github.com/ajreynol/telos/blob/26f8a9e43ffe3fa3f999a736e83d8c28898d8c74/Telos/Frontend/README.md#bound-variables)
follows cvc5 and gives that binder a fresh name.
An inner `x` of a different sort is a different variable. The proof rests on
a lemma that a term's value depends only on the variables it mentions.

The reader refuses `define-fun`, and operators declared `:pairwise` or
`:arg-list`, or with a nil terminator that is neither a constant nor a literal.
It accepts `(and a)`, which SMT-LIB does not allow, as ethos does: as
`(and a true)`. [`Probes.lean`](../Noesis/Proof/Probes.lean) checks in Lean's kernel
that the reader refuses the capture witness of logos #552 and reads the quoting
witness correctly, and that a function's type is the one a proof gives it.

**Assumptions mostly matched where the problem was read whole.**
[`probes/problems/`](../probes/problems/) runs `noesis problem` on each problem
and `noesis proof` on its proof, and asks whether each assumption is one of the
assertions. On the earlier unrestricted set of 581 proofs, it reads 85 problems
whole, and 180 of the 183 assumptions of their proofs are among the
assertions. Two of the other three use `and` or `or` with one argument, which cvc5 prints as the argument alone;
ethos's own reference check refuses those proofs too. The third compares a real
with the integer `0`, which cvc5 prints as `0/1`; ethos cannot type that
problem. Across all 581, 679 of the 1,574 assumptions read are among the
assertions read. What keeps a problem out is what the proof reader now reads
and the problem reader does not yet: `+`, `*`, `str.++` and the bit-vector
operators, whose nil terminator needs a type; the overloaded `-`; `distinct`;
and indexed operators. After those come symbols of sorts that `declare-sort` or
a datatype declares, which neither reader has yet. `define-fun` keeps out 38.

**Capture decides a verdict.** [`Capture.lean`](../Noesis/Proof/Capture.lean) reads
one text both ways. As a CPC proof, `(define f ((y Int)) (exists ((x Int)) (not
(= y x))))` and `(assume @p (exists ((x Int)) (f x)))` assume `∃x. ∃x. x ≠ x`,
and the proof is refuted. As an SMT-LIB problem, with `define-fun` and `assert`,
the assertion is `∃x. ∃x′. x ≠ x′`, and the problem is satisfiable.

**Two of the three examples are SMT-LIB facts.**
[`Examples.lean`](../Noesis/Proof/Examples.lean) proves, for each witness of logos
#552, that the text means something satisfiable and that logos's old reading did
not. The witnesses were proofs, and are written there as problem files. Witness
1, `|x|` and `x` as one symbol, holds under both binding rules: that is probe 1.
Witnesses 2 and 3 use `let`, which logos accepted in a proof and Eunoia does
not, so they are not proofs under the CPC definition. Witness 2's point, that a
`define` reads its free symbols where it is written, holds in Eunoia too: that
is probe 2. Witness 3's point, that a `let` does not capture, is SMT-LIB's.

**Typing reads `+`, `*`, `-`, `str.++` and the bit-vector operators.** CPC
gives `+` and `*` the nil terminators `($arith_mk_zero T)` and
`($arith_mk_one T)`, where `T` is the type of the arguments, and `-` is declared
twice. The definition types the arguments, evaluates the program, and chooses
the declaration of `-` that types, as ethos does. On cvc5's proofs this brought
the proofs read whole from 131 to 392. The generic `Problem.readText` reader still refuses
operators whose nil terminators require computation.

### Safe-mode baseline

The 2026-12-12 run used cvc5 `a307c0f79e` and Noesis at Eudaimonia commit
[`b878be1`](https://github.com/ajreynol/eudaimonia/commit/b878be1e830294a8749fad4ed99d1f9a96e87de8).
The [flattened CPC snapshot](https://github.com/ajreynol/eudaimonia/blob/b878be1e830294a8749fad4ed99d1f9a96e87de8/new_checker/examples/cpc/README.md)
provides [`Cpc.eo`](https://github.com/ajreynol/eudaimonia/blob/b878be1e830294a8749fad4ed99d1f9a96e87de8/new_checker/examples/cpc/Cpc.eo).
The run used the `regress0` and `regress1` cases marked with a single
`EXPECT: unsat`, with
no regression-specific command-line arguments, one `check-sat`, and no
incremental or `get-` commands. Each CPC proof was taken from inside cvc5's
parentheses after the `unsat` response.

```sh
cvc5 --safe-mode=safe --dump-proofs --check-proofs --dag-thresh=0 --tlimit=5000 problem.smt2
```

This cvc5 revision defaults to CPC and rejects an explicit
`--proof-format-mode=cpc` in safe mode. The existing
[`cvc5-proofs.sh`](../probes/terms/cvc5-proofs.sh) selects the format explicitly
and was used for the earlier unrestricted run. The safe-mode run allowed up
to 9 seconds wall time for cvc5 and 20 seconds per Noesis reader invocation.

| what was measured | result |
| --- | ---: |
| selected inputs | 664 |
| cvc5 rejected the configuration for the input | 156 |
| cvc5 timed out | 2 |
| CPC proofs produced without trust steps | 506 |
| CPC assumption and declaration reads completed without gaps | 428 of 506 |
| SMT-LIB problems read whole | 79 of 506 |
| both files read whole | 76 of 506 |
| every proof assumption matched an assertion, among whole pairs | 73 of 76 |

The measurement compares the terms printed by the diagnostic readers. The
three mismatches account for three of 266 assumptions in the whole pairs.
Of the 78 proofs with a gap or timeout, 52 first hit a sort or datatype
declaration, 24 first hit a `define`, one first hit a constant declaration,
and one timed out on shared terms. On the problem side, the first gap was an
`assert` in 352 of 427 incomplete reads. The problem reader was the larger
coverage bottleneck. These historical counts measure the readers of Eunoia terms. The
[coverage of the results about problems](#theories-through-logos) is much larger.

### Theories through Logos

The results about problems cover Booleans, integers, reals, uninterpreted sorts and
functions, arrays, bit-vectors, strings and regular expressions, sequences, sets, tuples,
datatypes and quantifiers. Lean checks these three theorems, in the namespaces
`Noesis.TelosTheories` and `Noesis.KairosTheories`. [Eremos](#eremos) has two more.

```lean
theorem solve_unsat_correct {text u viaSat} (h : solve text u viaSat = .ok .unsat) :
    LogosTheories.UnsatisfiableText text

theorem solve_sat_correct {text u viaSat} (h : solve text u viaSat = .ok .sat) :
    LogosTheories.SatisfiableText text

theorem check_correct {problem proof} (h : check problem proof = .ok ()) :
    LogosTheories.UnsatisfiableText problem
```

The only premise is the answer of the call, or the success of the check. For Telos the
theorems hold for all of its options `u` and both values of `viaSat`. `unknown` and errors
say nothing about the problem.

**What they mean.** [`LogosTheories.smt M`](../probes/logos/Theories.lean) is
an SMT-LIB structure for each Logos model `M`. Its values, sorts and operators
are Logos's. A text is satisfiable when some well-formed `M` has a sorted
assignment that satisfies it, and unsatisfiable when every `M` gives it a
meaning and none satisfies it. The model chooses the elements of each declared
sort and the values SMT-LIB leaves open, such as `(div x 0)` and a selector
applied to another constructor.

**What has to be trusted.** Noesis still defines how a file is read: its
characters, names, scopes, binders, literals and sort declarations. What `bvadd`
or `str.replace` means is Logos's definition. If Logos defines an operator
wrongly, and Telos and Kairos follow it, these theorems do not reveal it. Logos
[lists where its semantics differs from SMT-LIB](https://github.com/cvc5/logos/blob/main/docs/smt-lib-conformance.md).
[The review guide](frontend.md#10-what-has-to-be-trusted) gives the counts.

**Datatypes with parameters.** Logos has no sort `List` that takes a sort. Checkers
replace `(List Int)` by a numbered datatype of its own, and declared sorts that take
arguments by numbered sorts. The definition takes a list of such instances and checks
it against the file's declarations. Each statement says that *some* list fits, so
the numbering a checker chooses needs no trust.
[A search](../probes/logos/Instances.lean) finds the list from the file and the
checker's terms. If it finds a wrong list, or leaves an instance out, the check
fails. Two rules make this safe. A quantifier has no value if its body has none, so
a missing instance cannot turn a formula false. A constructor such as `nil` has no
value without `as`, because the list alone would then decide which `nil` is meant.

**The order of datatypes.** Logos's terms list the datatypes of a block so that each has a
value whose fields need only the ones after it. Often several orders do, and checkers choose
different ones. Each statement says that *some* order fits. It has to be a permutation of
the file's, and Logos's check that a sort is well formed refuses one that does not fit.

**How a problem is checked.** [One reader](../probes/logos/Reader.lean) turns the
text into a Logos SMT term for each assertion. Lean proves that each term has the
value of its assertion in every model. A checker's own terms must then be equal
to these, so its parser is not trusted. For most texts Lean has
[proved this of Telos's parser](#teloss-parser). Otherwise Noesis compares the terms. Checkers
write the same assertion differently, so the reader takes a [`Dialect`](../probes/logos/ReaderOperators.lean):
the term for each operator, how variables are named, the order of the datatypes in a
block, and whether `forall` or `exists` is primitive. A dialect comes with a proof that
its terms have the meanings above. Telos and Kairos share one, except for three things: whether
`(and p)` keeps the unit `true`, whether `(+ x 1)` as a real is `(+ (to_real x) 1.0)` or
`(to_real (+ x 1))`, and chains. Telos reads `(< x y z)` as `(and (< x y) (< y z))` before it
converts integers to reals. So Noesis refuses such a chain for Telos if it has arguments of both
sorts.

**What the tools prove.** Telos's theorems are about the
[conjunction of its input nodes](https://github.com/ajreynol/telos/blob/26f8a9e43ffe3fa3f999a736e83d8c28898d8c74/verification/TelosProofs/Solver/Correct.lean#L31-L36),
to which it adds two copies of `true`. [`input_iff`](../probes/telos/TelosTheories.lean) proves that
this is true exactly when every assertion is. For `sat`, the model that Telos's theorem
gives is a model of the text. Telos can record an error on an assertion that it could not read and
continue with the script. Noesis then gives no answer, even if a later `(assert false)`
refutes the rest. For Kairos the proof has to come
[with a reference to the problem](upstream-requests.md#generating-a-proof-for-reference-checking).
Noesis compares all the assertions of that reference, and the proof may use only some of them.
The answer of `kairos --reference` alone is about the terms that Kairos parsed. No theorem here is
about a printed model or proof.

**Definitions as assertions.** Noesis writes the body of a `define-fun` or `define-const`
where its name is used. Kairos's parser declares a new symbol instead, and adds an
assertion such as `(forall ((x Int)) (= (twice x) (* 2 x)))`. When its terms are not
those of the first reading, the check
[reads the problem in this way too](../probes/kairos/Definitions.lean). It then needs
a fact that Lean [proves](../probes/kairos/Asserted.lean): if a model satisfies the text,
some model satisfies these assertions. The first model may not have the defined function,
because Logos keeps functions in a table that need not have them all. So the proof
[adds it](../probes/kairos/Extension.lean). More functions could change a formula that
compares functions or quantifies over them. The check therefore refuses a problem with
definitions in which some function is not applied to all of its arguments.

The reader refuses a text that is not well sorted, including in a definition
that is never used, and in a `:pattern` or `:no-pattern`, although these do not
change what a formula means. It accepts two things that SMT-LIB does not but cvc5 does.
An integer is read as a real where a real is needed, and `and`, `or`, `+` and `*`
may have one argument.

**Coverage.** This counts how often the terms are proved equal or the comparison succeeds. It does not
test the theorems: where neither holds, Noesis gives no answer. On 2026-12-27
[`coverage.py`](../probes/logos/coverage.py) compared the readings on cvc5's `regress0` and
`regress1` at `94cdee7037`. They have 3,773 problems of up to 300 kB with one query, no `push`,
`pop`, `reset` or `:named`, and an expected answer of `sat` or `unsat`. The safe mode of cvc5 1.5.0 accepts
2,733 of them without the options that a test gives on its command line, and only those count. The query
of 496 of these is a `check-sat-assuming`. Earlier measurements left them out. With Telos `cfd11ed`:

| result | files |
| --- | ---: |
| Telos is proved to read the same terms as Noesis | 2,174 |
| Noesis and Telos read the same terms | 18 |
| neither reads the file | 20 |
| only Noesis refuses the file | 27 |
| only Telos refuses the file | 494 |

In the second row Noesis compared the terms, because the proof does not cover the file. In the last row are
all files with a `check-sat-assuming` that Noesis reads, as Telos [does not support
it](upstream-requests.md#telos-check-sat-assuming). This measures reading. It does not say that Telos
decides those problems.

For Kairos, cvc5 1.5.0 in safe mode gave proofs, within three seconds each, of 1,456 of the
1,549 problems that are `unsat`. **Kairos and Noesis verified 1,336 of them against the
original text.** In 296 of these the query is a `check-sat-assuming`.

| result | proofs |
| --- | ---: |
| verified | 1,336 |
| Kairos rejects the proof or cannot read it | 35 |
| Noesis and Kairos read the problem differently | 35 |
| the proof uses `trust`, which Kairos does not have | 29 |
| Noesis refuses the problem | 17 |
| the check did not finish in 30 seconds | 4 |

- **Rejected.** In 21 of the 35, the problem has an `and` or `or` with one argument, such
  as `(and p)`, and the proof assumes `p`. In two, cvc5 prints a quoted symbol without
  its quotes. Two use the rule `str-replace-one-pre`, which cvc5 and Logos both changed after
  cvc5 1.5.0.
- **Read differently.** In 34 of the 35, [Kairos leaves an integer in a real
  position](upstream-requests.md#kairos-mixed-integer-and-real-arithmetic-in-a-reference),
  which has no meaning in Logos. In the other,
  `regress0/quantifiers/dd.sparknacl-stream-bv-var-elim.smt2`, a bound variable has the
  name of a sort. Kairos follows Ethos, which supports neither.
- **Not finished.** Three proofs are over 11 MB, and cvc5 needs about three seconds for them, so a run on
  a busy machine can have fewer proofs. The fourth,
  `regress0/strings/sub-matching-unsat-24.smt2`, compares strings of 54,456 and 235,278
  characters.

cvc5's own regressions exclude 42 of these 120 failures from checks against the problem
([cvc5 #13333](https://github.com/cvc5/cvc5/pull/13333)). An older cvc5, `a307c0f79e`, uses rules
that Kairos does not have more often, and derives the equation of a definition by `refl`. Kairos
rejects that, because to it the defined symbol is a new one.

**Not covered**, besides what is [out of scope](#scope). A `define-sort` with parameters cannot pass them on to a datatype with
parameters or to a declared sort, as `(define-sort Swap (X Y) (Pair Y X))` does. Tuples
have at most nine components, because Logos's terms for longer ones are too large.
SMT-LIB forbids two datatypes from sharing a constructor name, and
the reader refuses it, though cvc5 accepts it. Terms are compared without sharing, so where Noesis
has to compare, it refuses a problem of more than 5,000,000 terms with every `let` written out.

**Reproduction.** Build Telos's
[verification project](https://github.com/ajreynol/telos/blob/26f8a9e43ffe3fa3f999a736e83d8c28898d8c74/verification/README.md#checking-the-proofs)
through `TelosFull`, or Kairos's with `KairosVerification.Soundness`. No CPC signature is needed.

```sh
lake build Noesis noesis
telos=/path/to/telos/verification
kairos=/path/to/kairos/verification
probes/telos/run.sh "$telos" theories solve problem.smt2
probes/telos/run.sh "$telos" theories test
probes/kairos/run.sh "$kairos" theories check problem.smt2 proof.cpc
probes/kairos/run.sh "$kairos" theories test
```

The runners keep the modules that they compile in `.lake/build/probes`, and compile only what changed
since the last run. The first `solve` compiles the proofs about Telos's parser, which took about four
minutes.

These measure the coverage on directories of problems, with a cvc5 that says which of them safe
mode accepts, and print the tables above with the causes of the failures.

```sh
probes/telos/run.sh "$telos" theories coverage /path/to/bin/cvc5 "$cvc5/test/regress/cli"/regress[01]
probes/kairos/run.sh "$kairos" theories coverage /path/to/bin/cvc5 "$cvc5/test/regress/cli"/regress[01]
```

`--out DIRECTORY` keeps the proofs and the result of each file, and `--compare RESULTS` prints
what changed since an earlier `results.tsv`. `--jobs`, `--time` and `--memory` set the
limits. With 7 jobs the Kairos run took about two minutes, once the check was built.

The Kairos runs need the compiled Mathlib module `Mathlib.Analysis.Real.Cardinality`, which
Kairos itself does not use. Mathlib's cache has it.

The [Telos tests](../probes/telos/TheoryTests.lean) cover 61 `unsat` answers,
16 `sat` answers, one `unknown` under a resource limit, 35 refusals, eleven deliberate mismatches
and the size limit. The
[Kairos tests](../probes/kairos/TheoryTests.lean) cover 24 cvc5 proofs, one of them also with an
assertion that it does not use and with a `check-sat-assuming`, one proof with a numeral in a logic of
reals, ten deliberate mismatches and eight refusals. Both fail if a theorem depends on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`.

#### Telos's parser

**Telos's parser is proved correct for most texts, also with definitions and datatypes, with or without
parameters.** If Noesis and Telos both read such a text, then the terms that Telos solves are those that
Noesis reads, and those [have the text's meaning](../probes/logos/Reader.lean). Lean checks this theorem
in [`TelosScript.lean`](../probes/telos/TelosScript.lean).

```lean
theorem readScript_terms {text p sc ns} (hp : LogosTheories.readProblem naming text = some p)
    (hc : ∀ xs, Lexer.readText .problem text = some xs → okScript false xs = true)
    (h : Telos.Frontend.readScript text = .ok sc) (hn : inputAssertions sc = .ok ns) :
    ns.map termOf = p.assertions
```

`readScript` and `inputAssertions` are Telos's own functions. `okScript` is a program that says whether
the theorem covers a text. [`solve`](../probes/telos/TelosAnswers.lean) runs it first. If it accepts the
text and Noesis can read it, then the answer holds without a comparison, however large the terms are.
Otherwise `solve` compares.

**Sorts with parameters.** For a text with a sort such as `(List Int)`, Noesis needs a
[list of the instances](#theories-through-logos) that the text uses. `readScript_terms_generic` is the
same theorem about such texts, with `okScript true` and one more hypothesis, `fits is f = true`. Here
`is` is the list, and `f` has the tables of Telos at the end of the text. The program `fits` checks that
each instance that Telos made is in the list, with the same sort.
`solve` searches for a list and runs `fits`, so the search is not trusted. If the list does not fit,
then `solve` compares the terms.

`okScript` leaves out:

- **Defined sorts with parameters**, and a `define-sort` in a text that declares a sort with
  parameters.
- **Recursive definitions**, and a declaration of datatypes or a `set-logic` after a `define-sort`.
- **Annotations elsewhere, or with other keywords.** The body of a quantifier may have `:pattern`,
  `:no-pattern`, `:qid`, `:skolemid` and `:weight`.
- **`(is-C x)`**, which is out of scope. The standard's `((_ is C) x)` is covered.
- **`(as x T)` where `x` is a declared or defined constant or function.** Telos reads `(as x T)` as `x` if
  `x` is declared once, and does not look at `T`. Constructors, as in `(as nil (List Int))` and
  `((as cons (List Int)) 1 y)`, are covered. So are `(as set.empty (Set T))` and `(as seq.empty (Seq T))`.
- **Some names that are used twice**, by two declarations or by a declaration and a theory. A declared
  function may have the name of an operator, such as `set.member`, if the operator takes at least as
  many arguments and is not `and`, `or`, `+` or `*`. So may the constructors and selectors of datatypes
  without parameters. Such a constructor may not have a field of the sort `Real`: Noesis reads an
  integer there as a real, and Telos does not. `(is C x)` is a test in a text with datatypes. There,
  and in a text with sorts that have parameters, a function or constructor called `is` may have only one
  argument. A text may not declare a function `divisible`, as Telos then reads `(_ divisible n)`
  [wrongly](upstream-requests.md#telos-a-function-called-divisible). If a text has no sorts with
  parameters, then a declared sort may have a name such as `Set`. A quantifier may use a name of an
  enclosing one, but not inside a `let` or in the body of a definition with parameters. Nor may it use a
  name that a quantifier in an earlier `define-fun` uses. There Telos can have to rename a variable, so
  that its term is another one.
- **Logics** for which Telos and Noesis disagree on whether `1` is a real. None of the files above
  has one.

The query has to be a `check-sat`. Telos does not support
[`check-sat-assuming`](upstream-requests.md#telos-check-sat-assuming).
What comes after the first `check-sat` does not matter, as the problem ends there. It may be a
`get-value`, more declarations or another query. Telos refuses an assertion there.

The proof follows Telos through the text:

- [`TelosSexp.lean`](../probes/telos/TelosSexp.lean) and
  [`TelosLexer.lean`](../probes/telos/TelosLexer.lean): Telos divides the text into the
  S-expressions of Noesis's grammar.
- [`TelosState.lean`](../probes/telos/TelosState.lean): Telos keeps each term once, in tables. What
  is in them stays right.
- [`TelosOperators.lean`](../probes/telos/TelosOperators.lean),
  [`TelosTable.lean`](../probes/telos/TelosTable.lean) and
  [`TelosApply.lean`](../probes/telos/TelosApply.lean): given the same arguments, each operator
  gives the same term. Integers become reals in the same places.
  [`TelosTuples.lean`](../probes/telos/TelosTuples.lean) has the operators on tuples.
- [`TelosNames.lean`](../probes/telos/TelosNames.lean) and
  [`TelosLiterals.lean`](../probes/telos/TelosLiterals.lean): names, sorts and literals are the same.
- [`TelosTypes.lean`](../probes/telos/TelosTypes.lean): two types that Telos accepts are the same if
  their sorts are.
- [`TelosClashes.lean`](../probes/telos/TelosClashes.lean) and
  [`TelosConstructors.lean`](../probes/telos/TelosConstructors.lean): where a declared function, a
  constructor or a selector has the name of an operator, Telos reads both and takes the first that has a
  type. This is the declared one, as in Noesis: if the arguments have types and Noesis reads the
  application, then it has a type for Telos too.
- [`TelosApplications.lean`](../probes/telos/TelosApplications.lean): so an application of an operator
  or a declared function gives the same term. Telos reads `((_ divisible n) x)` as `(divisible n x)`,
  which has the same meaning.
- [`TelosTerms.lean`](../probes/telos/TelosTerms.lean): so by induction each term is, with `let`
  and quantifiers. Telos keeps the patterns of a quantifier, and they do not change its meaning.
- [`TelosAscriptions.lean`](../probes/telos/TelosAscriptions.lean): in `(as c T)`, both sides find the
  same constructor, or the local variable `c` if there is one.
- [`TelosBlocks.lean`](../probes/telos/TelosBlocks.lean),
  [`TelosSorts.lean`](../probes/telos/TelosSorts.lean) and
  [`TelosBlockCommands.lean`](../probes/telos/TelosBlockCommands.lean): datatypes that are declared
  together get the same sorts, also where they use each other, and so do their constructors,
  selectors, tests and updates.
- [`TelosTables.lean`](../probes/telos/TelosTables.lean),
  [`TelosReaderTables.lean`](../probes/telos/TelosReaderTables.lean),
  [`TelosTermTables.lean`](../probes/telos/TelosTermTables.lean) and
  [`TelosCommandTables.lean`](../probes/telos/TelosCommandTables.lean): an instance that Telos made
  stays in its tables, in any text.
  [`TelosInstances.lean`](../probes/telos/TelosInstances.lean) has `fits`, and
  [`TelosInference.lean`](../probes/telos/TelosInference.lean) and
  [`TelosGenericBlocks.lean`](../probes/telos/TelosGenericBlocks.lean) prove that Telos then uses the
  same instance as Noesis for each constructor, selector, test and update.
- [`TelosDefinitions.lean`](../probes/telos/TelosDefinitions.lean): a call of a defined function
  gives the body with the arguments in it, on both sides.
- [`SortDefinitions.lean`](../probes/logos/SortDefinitions.lean) and
  [`TelosSortDefinitions.lean`](../probes/telos/TelosSortDefinitions.lean): both sides read a text
  with a `define-sort` as they read the text with that sort written out.
- [`TelosInputs.lean`](../probes/telos/TelosInputs.lean): declarations keep the names of both
  sides together, so each assertion is the same.
- [`TelosScript.lean`](../probes/telos/TelosScript.lean): Telos rewrites a script before it reads
  the terms. In these texts this only writes out the defined sorts, and the assertions come out in
  their order. What it reads after the `check-sat` adds no assertion and changes none.

**Coverage.** The proof covers 2,174 of the 2,192 files above that both read. In 36 of them the text
declares a sort or datatype with parameters. This is the first thing that it does not cover in the other
18:

| not covered | files |
| --- | ---: |
| a declared name that a theory or another declaration has, such as `U` for a sort and a constant | 6 |
| something else | 12 |

#### Eremos

[Eremos](https://github.com/ajreynol/eremos) proves its answers for the `Problem`
that it solves. Its reader, and its translation of a `Problem` to Logos, are trusted
there. Neither is trusted here. Lean checks these theorems in
[`EremosAnswers.lean`](../probes/eremos/EremosAnswers.lean).

```lean
theorem solve_unsat_correct {text limits} (h : solve text limits = .ok .unsat) :
    LogosTheories.UnsatisfiableText text

theorem solve_sat_correct {text limits m} (h : solve text limits = .ok (.sat m)) :
    LogosTheories.SatisfiableText text
```

`solve` runs Eremos's own script up to the first query, which may have assumptions, and then asks Eremos
about the `Problem`. Its terms must be those of the text. This is proved for the texts described below, and for
the others `solve` compares them. [Eremos's dialect](../probes/eremos/EremosTerms.lean)
differs more than those of Telos and Kairos. It has fewer operators, so `(< a b)` is `(not (<= b a))`
and `(=> a b)` is `(or (not a) b)`. It nests `and` and `+` to the left, it numbers
the bound variables, and it orders the datatypes of a block in its own way. A `distinct` of ten or
more numbers is one term outside of quantifiers, and otherwise a conjunction with one part for
each pair.
[On bit-vectors](../probes/eremos/EremosWords.lean), it writes the signed operators,
`bvsub`, `repeat` and the rotations with a few basic ones.
[On strings](../probes/eremos/EremosTexts.lean), an operator on literals is its value, and
`str.prefixof`, `str.suffixof` and `str.at` are written with `str.substr`. Eremos keeps a regular expression in
a type of its own. Noesis keeps it as a term, and translates it where an operator uses it.

**The first layer of Eremos's reader is proved correct**, without a comparison, for every text
that Noesis's grammar reads. [`EremosLexer.lean`](../probes/eremos/EremosLexer.lean) proves that when Eremos reads
the next S-expression of a text, it is the one that [`Lexer.Reads`](../Noesis/Lexer.lean) gives.

```lean
theorem next_cons {b i x xs r} (h : Rest b i (x :: xs)) (hr : Eremos.Sexp.next b i = .ok r) :
    ∃ j, r = some (ofSexp x, j) ∧ Rest b j xs

theorem readProblem?_ok {text xs q} (hx : Lexer.Reads .problem text.toList xs)
    (h : readProblem? text = .ok q) : problemOf start (xs.map ofSexp) = .ok q
```

`Rest b i xs` says that the bytes `b` from position `i` on have the S-expressions `xs`. `ofSexp`
writes them in Eremos's type, where `|x|` and `x` are one symbol. The second theorem follows: the
`Problem` that Eremos solves is a function of the text's S-expressions. This covers UTF-8, white
space, comments, quotes, strings, numerals and nesting.

**The second layer, from S-expressions to terms, is proved for most texts, also with definitions and
datatypes.** Where Noesis and Eremos both read such a text, Eremos solves the terms that Noesis reads, and
those [have the text's meaning](../probes/logos/Reader.lean).

```lean
theorem readProblem?_terms {text p q} (hp : LogosTheories.readProblem naming text = some p)
    (hc : ∀ xs, Lexer.readText .problem text = some xs → okScript xs = true)
    (h : readProblem? text = .ok q) : termsOf q = p.assertions
```

`solve` runs the program `okScript` first. If it accepts the text and Noesis can read it, then the
answer holds without a comparison, however large the terms are. `okScript` leaves out these texts:

- **A `set-logic` after the definition of a function.** Eremos reads a function's body where the
  function is used, so the `1` in it can then be a real where it was an integer at the definition.
  SMT-LIB does not allow this order. `solve` compares, and refuses the file if a term changes.
- **Datatypes with an unusual name.** A datatype's name is a part of its sort. Logos writes a name
  that needs bars with them, and a name that starts with `.` in another way, and Eremos does neither.
  `solve` then compares, and refuses the file if a term has such a sort.
- **Logics of reals with an unusual name.** In a logic with reals and no integers, `1` is a real.
  Eremos knows these logics by the end of the name, and cvc5 and Noesis by any part of it. They
  agree on the logics of SMT-LIB, but not on some that only cvc5 has, such as `QF_NRAT`, where Eremos
  reads `1` as an integer. `solve` then compares, and refuses the file if that changes a term.
- **`:named` with the name `re.none`, `re.all` or `re.allchar`.** For Eremos the name then
  [stands for the term that has it](upstream-requests.md#eremos-names-of-the-theory-of-strings). Noesis reads no
  names from `:named`, so for it the name is still the regular expression.

- **A `check-sat-assuming` with a `distinct` of three terms or more** as an assumption. Eremos reads it as it
  does inside a term, with a part for each pair, and in an assertion as one term. Both mean the same, but
  `solve` compares terms, and refuses the file if they differ.

The proof has these parts:

- [`EremosNodes.lean`](../probes/eremos/EremosNodes.lean): Eremos stores each term once, and drops
  the terms that no assertion uses before it solves. This changes no assertion.
- [`EremosSorts.lean`](../probes/eremos/EremosSorts.lean) and
  [`EremosNames.lean`](../probes/eremos/EremosNames.lean): where both read a sort, it is the same
  one, and after a declaration each name stands for the same.
- [`EremosLiterals.lean`](../probes/eremos/EremosLiterals.lean): both read the same value for a
  bit-vector, a decimal or a string, with its escapes.
- [`EremosOperators.lean`](../probes/eremos/EremosOperators.lean) and
  [`EremosWordOperators.lean`](../probes/eremos/EremosWordOperators.lean): given the same
  arguments, each operator gives the same term.
- [`EremosTextOperators.lean`](../probes/eremos/EremosTextOperators.lean) and
  [`EremosExpressions.lean`](../probes/eremos/EremosExpressions.lean): so does each operator on strings and on
  regular expressions. Eremos refuses a regular expression that depends on a term, such as `(str.to_re x)`.
- [`EremosCalls.lean`](../probes/eremos/EremosCalls.lean) and
  [`EremosPatterns.lean`](../probes/eremos/EremosPatterns.lean): Eremos reads the body of a function
  again for new arguments, with the names that were known at its definition, and remembers what it
  gave. It uses this later in other scopes with as many bound variables. The result
  is right there too, since it does not depend on what else is left to read. Reading the patterns
  of a quantifier only adds terms that no assertion uses.
- [`EremosBlocks.lean`](../probes/eremos/EremosBlocks.lean) and
  [`EremosBlockCommands.lean`](../probes/eremos/EremosBlockCommands.lean): where both read a block of
  datatypes, they read the same constructors and fields, put the datatypes in the same order, and so
  give each the same sort. After the declaration each constructor, selector and tester stands for the same.
- [`EremosDatatypes.lean`](../probes/eremos/EremosDatatypes.lean): given the same arguments, each of
  these gives the same term.
- [`EremosAssertions.lean`](../probes/eremos/EremosAssertions.lean): so by induction over the text,
  each term and each assertion is the same.
- [`EremosDefinitions.lean`](../probes/eremos/EremosDefinitions.lean): after a definition, the name
  stands for the same, with parameters and without, also if it is a regular expression.
- [`EremosCommands.lean`](../probes/eremos/EremosCommands.lean): so the terms of the whole text are.

**Coverage.** This covers Booleans, integers, reals, bit-vectors, strings, regular expressions, arrays,
datatypes, declared sorts, functions and quantifiers. On the 2,733 problems above, with Eremos `c5f62ce`:

| result | files |
| --- | ---: |
| Eremos is proved to read the same terms as Noesis | 2,288 |
| neither reads the file | 376 |
| only Noesis refuses the file | 4 |
| only Eremos refuses the file | 64 |
| the terms differ, so Noesis refuses | 1 |

So the proof covers every file that both read, except the one that differs. Of the 376 files,
196 have a sort with arguments, such as a sequence or a set, and 32 a datatype with parameters. Of the 64, 37
have a regular expression that depends on a term.

On these 2,288, `solve` with a limit of 20,000 steps **answered 1,981 for the original
text**: 1,106 `unsat` and 875 `sat`. It gave `unknown` for 305, and two did not finish
within 30 seconds. Four of the `sat` answers are for files that have cvc5 use a smaller alphabet than SMT-LIB's,
with its option `strings-alpha-card`. Their `unsat` is not an answer for the text. No other answer contradicts
the one that cvc5's file states.

In the file that differs, a datatype's name needs bars, which Eremos drops.

**Reproduction.** Build Eremos's verification project, its reader and two more modules of Logos.
The [tests](../probes/eremos/TheoryTests.lean) cover 86 `unsat` answers, 18
`sat` answers, 24 texts that must be refused, and the axioms of the theorems.

```sh
eremos=/path/to/eremos/verification
(cd "$eremos" && lake build EremosProofs Eremos.Script Cpc.Proofs.TypePreservation.Full Cpc.Proofs.Canonical.Eval)
probes/eremos/run.sh "$eremos" solve problem.smt2
probes/eremos/run.sh "$eremos" test
probes/eremos/run.sh "$eremos" coverage --solve /path/to/bin/cvc5 "$cvc5/test/regress/cli"/regress[01]
```

### Standalone CPC reader

`Proof.readText` reads a proof over an elaborated signature. It returns
`none` if the text is unreadable, if any command is malformed, if it contains
an `include` or `reference` directive, or if the elaborator cannot read an
assumption or declaration.
`Proof.readText_iff` states exact agreement with the grammar and elaborator.
`refutedText_iff` lets the caller prove refutation of the original text from
refutation of the returned terms. [`Capture.lean`](../Noesis/Proof/Capture.lean)
exercises the theorem on a quoted binder and a capturing macro and checks
that an unreadable later assumption causes the entire read to fail.

[`Standalone.lean`](../probes/kairos/Standalone.lean) checks that Noesis's
assumptions and the terms in Kairos's soundness theorem agree in corresponding
models. It maps declarations to the checker's fresh constant keys, using
declaration order and type, and relates bound variables by name and type. It
tests the fragment on every assumption, runs Kairos's two checks, then uses
`correct___kairos_is_refutation` and `refutedText_iff` to establish `RefutedText` for
the original file. The theorem holds for every well-formed Logos function
interpretation in the model. Logos supplies the proof commands, which Kairos
checks against the matched assumptions.

The first fragment includes Boolean constants, integer numerals, `not`,
`and`, `or`, `=>`, equality, `+`, `*`, unary and binary `-`, integer
comparisons, declared constants, curried functions over these sorts and
applications of those functions.
A supported `forall` binds one Boolean or integer `@var` at a time. Proof
macros expand through the standalone reader. A free variable, an unsupported
assumption, or a failed Kairos check causes the whole check to fail. The
[older assumption probe](../probes/kairos/Assumptions.lean) is available for
term comparisons on broader inputs.

The standalone checker passed the three safe-mode cases generated with
cvc5 `a307c0f79e` and checked with Kairos `cfd258c` and Logos `7d6ace3`.
They cover a quoted Boolean constant, contradictory integer bounds, and a
quantified predicate contradicted at zero. The third proof shares an `@var`
through `define`. Both probes passed these cases again on 2026-12-23
with Kairos `7169328` and Logos `db89a2b5`. A separate `#print axioms` check
on `Noesis.KairosStandalone.refutedText_of_check` reported only `propext`,
`Classical.choice` and `Quot.sound`. The local Noesis trust probe excludes
this external integration.

After the [same build of Kairos](#theories-through-logos), run either check with the
[flattened signature](#safe-mode-baseline) and
standalone CPC proofs extracted from cvc5's output.

```sh
sig=/path/to/Cpc.eo
probes/kairos/run.sh "$kairos" standalone "$sig" proof.cpc
probes/kairos/run.sh "$kairos" assumptions "$sig" proof.cpc
```

## What comes next

1. **Prove each tool's parser correct.** The theorem is that for every text a parser accepts, its
   terms have the values that the definition gives the text's assertions. A parser may refuse a
   text. An answer then holds for the text without a comparison, so the limit on a problem's size
   goes away. The order is by how much is in the way, which is set out in the
   [upstream requests](upstream-requests.md#parsers-that-lean-can-reason-about):
   - **Eremos.** [This is proved](#eremos) for most texts, also with definitions, datatypes and strings, and
     for all but one of the 2,289 regressions that Eremos and Noesis both read. Where the theorem holds, `solve` no
     longer compares.
   - **Kairos and Logos.** Kairos translates a problem to Eunoia, and Logos's parser, of about
     3,000 lines, reads that. Four functions are `partial` in the first and 37 in the second.
     Kairos also accepts mixed arithmetic without giving it a meaning.
   - **Telos.** [This is proved](#teloss-parser) for most texts, also with definitions and with
     datatypes that have parameters. There `solve` no longer compares. Only a
     [function called `divisible`](upstream-requests.md#telos-a-function-called-divisible) needs a
     change in Telos. More names that are used twice come next.
2. **Complete the definition of the input format.** Logos stays the reference for what the operators
   mean, and Noesis defines how a file is read. It refuses 47 of the
   [2,733 problems](#theories-through-logos) that safe mode accepts:

   | what the file has | files |
   | --- | ---: |
   | a name declared twice, which SMT-LIB forbids and cvc5 allows | 19 |
   | a sort or operator that Noesis does not have: codatatypes, `Relation`, `set.universe`, `tuple.project` or finite fields | 13 |
   | a number written as `-4` or `1/4`, which cvc5 allows | 4 |
   | `(is-C x)`, which is [out of scope](#scope) | 2 |
   | something else, such as `get-option` before the query, or `set.empty` without a sort | 9 |
