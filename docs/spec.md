# The target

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

## Scope

- **SMT-LIB problems.** Target cvc5's `--safe-mode=safe` with proof production,
  starting with non-incremental scripts with one `check-sat`.
  [cvc5 safe mode](https://cvc5.github.io/docs/cvc5-1.4.2/options.html#lbl-option-safe-mode)
- **CPC proofs.** Read the proof text and corresponding `Cpc.eo` signature for
  that profile. Use `--dag-thresh=0` to avoid printer-introduced `let` in proof terms.
  [cvc5 CPC output](https://cvc5.github.io/docs/cvc5-1.4.2/proofs/output_cpc.html)
- **Eunoia signatures.** Support the declarations, attributes, macros, typing
  and evaluation needed by the target CPC terms. This includes resolving
  overloads and inferring typed nil terminators. Use the Eunoia manual and Ethos
  as references for these constructs.

Reader agreement applies to accepted texts from any producer. Record the cvc5
revision, invocation and signature snapshot when measuring safe-mode coverage.
[Safe-mode baseline](#safe-mode-baseline)

## cvc5 parser model

[`Cvc5.lean`](../Noesis/Proof/Cvc5.lean) models Boolean and integer assertions before
preprocessing in cvc5 `a307c0f79e`, using default parsing and the [safe-mode
baseline](#safe-mode-baseline) options. Supported scripts start with
`set-logic` for `QF_UF`, `QF_LIA`, `QF_NIA`, `QF_UFLIA` or `QF_UFNIA`
and have one final `check-sat`, with optional `exit`. They can declare
constants and, where the logic admits them, functions over Boolean and
integer sorts. They can use parallel `let`, Boolean negation, and the
operators below. The model refuses overloaded user declarations,
quantifiers, parser-changing options and commands outside this fragment.

Operator resolution checks the whole argument list before building the typed
application. Unary `and` and `or` are aliases for their operands in cvc5's
default parsing mode.

| Written application | cvc5 term |
| --- | --- |
| `(+ a b c)`, `(* a b c)` | one `ADD` or `MULT` with three children |
| `(and a b c)`, `(or a b c)` | one `AND` or `OR` with three children |
| `(distinct a b c)` | one `DISTINCT` with three children |
| `(= a b c)`, `(< a b c)` | a conjunction of consecutive comparisons |
| `(- a)`, `(- a b c)` | `NEG` with one child, or `(- (- a b) c)` |
| `(=> p q r)` | `(=> p (=> q r))` |

[cvc5 parser source](https://github.com/cvc5/cvc5/blob/a307c0f79e8ffaade9c7d518fc092209e99ab178/src/parser/smt2/smt2_state.cpp#L1539-L1635),
[cvc5 term construction](https://github.com/cvc5/cvc5/blob/a307c0f79e8ffaade9c7d518fc092209e99ab178/src/api/cpp/cvc5.cpp#L5609-L5673),
[SMT-LIB standard](https://smt-lib.org/papers/smt-lib-reference-v2.7-r2025-07-07.pdf#page=44)

[`Cvc5Agrees.lean`](../Noesis/Proof/Cvc5Agrees.lean) proves that when the SMT-LIB
definition gives a supported expression a value, the typed tree has that same
value under the corresponding interpretation.
[`Cvc5Lowering.lean`](../Noesis/Proof/Cvc5Lowering.lean) proves that every
successfully lowered assertion preserves the typed tree's value. Lowering
uses the integer nil terminators `0` and `1` and distinguishes CPC's unary
and binary minus declarations. The lowered `distinct` asserts disequality
for every pair of distinct argument positions. The script lowerer checks the
resulting assertion types against the Eunoia signature. The integration with
a concrete checker's model and assumption membership check is the
reference-file milestone.

The [differential probe](../probes/cvc5/) queries cvc5's public Term API for
kinds, sorts, and ordered children, and checks that the accepted cases also
lower against the [flattened CPC signature](#safe-mode-baseline). From the
Noesis repository root:

```sh
lake build Noesis noesis
cmake -S probes/cvc5 -B /tmp/noesis-cvc5-probe \
  -DCMAKE_PREFIX_PATH=/path/to/pinned/cvc5/install
cmake --build /tmp/noesis-cvc5-probe
python3 probes/cvc5/compare.py .lake/build/bin/noesis \
  /tmp/noesis-cvc5-probe/cvc5-terms /path/to/Cpc.eo
```

`noesis cvc5 FILE` prints typed assertion trees. With
`--signature /path/to/Cpc.eo`, it prints the lowered
assertions. The differential check measures agreement on its cases. A
refinement proof for the C++ implementation remains a separate milestone.

## The theorems they are for

A checker's `correct` should mean one of two things, depending on whether the
checker was given the problem.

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

`unsatisfiable_of_refuted_assumptions` composes these facts in Lean. It uses
assumption membership under the problem's declarations, the refutation of
those assumptions, and definedness of every assertion. The checker integration
must supply those facts in the same model. [Problem agreement](../Noesis/Proof/ProblemAgrees.lean)

**Without the problem:**

> **`Refuted proof`: the proof's assumptions, as written, cannot all hold.**

`Refuted` is stated on s-expressions with the CPC definition. `RefutedText`
connects that statement to the original text through the lexical grammar. The
standalone reader's `refutedText_iff` reduces the text claim to refutation of
the declarations and assumptions it returns. The standalone Kairos integration
proves that the values of those terms agree with the terms in its soundness
theorem for the supported fragment. In all three bugs fixed by Logos #552,
Logos printed `correct` for proofs whose assumptions were satisfiable.

## Three layers in every parser

| layer | the definition | the parser |
| --- | --- | --- |
| bytes to characters | none: UTF-8 decoding is trusted | Lean's |
| characters to s-expressions | a grammar, as a relation between characters and a list of `Sexp`: `Reads` in [`Lexer.lean`](../Noesis/Lexer.lean) | a lexer and bracket matcher, `readChars` in [`Proof/Lexer.lean`](../Noesis/Proof/Lexer.lean), proved to return exactly what the grammar allows |
| s-expressions to meaning | one per language, below | a reader into the checker's terms, proved to agree with it |

The grammars are close and not equal. A CPC proof writes the rational `49/100`,
which is not an SMT-LIB token, where its problem file writes the decimal `0.49`.
Ethos reads both kinds of file with one grammar, and noesis's grammar is ethos's.
SMT-LIB's own is narrower: it has no rationals, and no numerals with a leading
zero, such as `007`. The SMT-LIB definition gives such atoms no meaning, so the
difference does not reach a theorem.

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

**`Satisfiable problem`**: some interpretation of the declared symbols, each a
value of its declared sort, makes every assertion true.

- **The meaning is defined on the text, without building a term.** A `let`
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
- **The first commands** are declarations, `assert` and one `check-sat`.
  Additional declarations, definitions and term syntax enter as safe-mode
  inputs need them.
- **The caller supplies** the sorts and the theory operators. An operator is
  applied to all of its arguments at once, as SMT-LIB writes it. Logos's model
  is the intended one.
- **An assertion may have no value** under an interpretation that gives a
  symbol a value outside its sort, and the file keeps its meaning.
  `Unsatisfiable` asks for values only under interpretations that give every
  symbol a value of its sort.
- **A `define-fun` is a definition here.** Ethos's `reference` reader turns it
  into an assertion instead: `(= c t)`, or a quantified equation. The two have
  the same models once the symbol has its defined value. That is a theorem
  about the reader, and the definition does not need it.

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
- **Only the commands that bear on assumptions count:** declarations, `define`
  and `assume`. `step`, `assume-push` and `step-pop` are skipped. If a step is
  misread, the checker checks a different proof of the same assumptions, and
  its verdict about them still holds.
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
terms. It is the lexer of the grammar followed by the reader of its language.
Three things are stated about each one:

1. **It agrees with the definition.** If it returns terms, then under every
   interpretation each term has the value its text has. For a Eunoia
   signature, it returns the term the definition gives.
2. **It accepts what the supported fragment requires.** For CPC and SMT-LIB,
   test paired safe-mode inputs and proofs in the fragment. For Eunoia, test
   the parts of the corresponding signature those terms depend on. Kairos's
   `--reference` is the first integration target.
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

The reader theorems rely on the language definitions, lexical grammar, UTF-8
decoding and Lean. They relate parsed terms to the input text under an
interpretation of the symbols. The checker supplies the interpretation of the
SMT-LIB operators and the soundness of its proof rules.

Lean checkers such as Kairos, Logos and Telos can use the library with their own
terms and models. Each integration supplies a correspondence with Noesis's
model. The standalone Kairos integration proves this correspondence for its
supported fragment. [Standalone CPC reader](#standalone-cpc-reader)

Independent implementations can use the definitions for differential testing.
The probes compare the lexical grammar and Eunoia terms with Ethos and compare
typed assertion trees with a pinned cvc5 parser.
[Test probes](README.md)

Run `lake build Noesis` and `lake env lean probes/trust/Measure.lean` from the
repository root to measure the specification, reader and model-interface
dependencies, including the concrete Ethos scope. The probe counts unique lines
covered by Lean's source ranges for reachable Noesis declarations. It visits
declaration types and definition bodies, then audits the selected theorems'
proof bodies for axioms. The line counts measure the local code to review.
Language fidelity, the concrete checker model, UTF-8 decoding and the Lean
kernel also matter to the guarantee.

## How far the code is from this

As of 2026-12-12, `lake build` checks the Noesis library. The standalone
integration also uses Kairos's verification build.

| part | exists | missing |
| --- | --- | --- |
| characters to s-expressions | [`Lexer.lean`](../Noesis/Lexer.lean): ethos's lexical grammar for signatures and for proofs. [`Proof/Lexer.lean`](../Noesis/Proof/Lexer.lean): a reader, and `readChars_iff`: the reader returns exactly the readings the grammar allows, so a text has at most one. `noesis tokens` prints the tokens | SMT-LIB's narrower grammar, if a problem parser needs it |
| SMT-LIB | [`SmtLib.lean`](../Noesis/SmtLib.lean) defines `Satisfiable` and `Unsatisfiable`. [`Problem.lean`](../Noesis/Proof/Problem.lean) reads declarations of constants and functions, `let`, quantifiers, `assert` and `check-sat`, with agreement proved in [`ProblemAgrees.lean`](../Noesis/Proof/ProblemAgrees.lean) | [the typed cvc5 model](../Noesis/Proof/Cvc5.lean) covers the quantifier-free fragment. Extend it to quantified safe-mode inputs |
| Eunoia | [`Eunoia.lean`](../Noesis/Eunoia.lean) defines term elaboration, including binding, macros, application sugar, literals, overloads and typed nil terminators. `noesis signature` and `noesis proof` print the terms it gives a file | `as` and list operators where the safe CPC signature needs them |
| CPC | [`Proof/ProofReader.lean`](../Noesis/Proof/ProofReader.lean) proves agreement with the grammar and elaborator. [`Standalone.lean`](../probes/kairos/Standalone.lean) proves correspondence with Kairos's model on the initial fragment | semantics for `declare-sort` and datatypes, and wider coverage of assumption terms |
| the two theorems | `unsatisfiable_of_refuted_assumptions` for reference checking given a `Link` between models, and `refutedText_iff` for the standalone proof reader | the reference path still needs the hypotheses from the checker's model and verdict |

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
`Cpc.eo` finds 1,229 commands. The 631 rules are skipped. All 190 declarations
of its 189 constants are in the fragment: `-` is declared twice. The definition
reads the types of all but 7 of them: `lambda`, whose type needs a program that
calls itself; `seq.empty` and `set.empty`, which need `as`; `tuple`,
`tuple.select`, `tuple.update` and `@quantifiers_skolemize`, which need
operators on lists. A term is outside wherever one of those types would decide
it. 35 of the 153 `define`s are in the fragment, and 80 of the 251 programs,
though a program in the fragment may still have cases it cannot read. No
command lacks a meaning, so the definition gives the whole signature one, which
`Satisfiable` and `Refuted` need.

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
since the `let`. Ethos refuses the same `let`, at the inner binder, whether or
not the name is used; the reader refuses only when it is, and otherwise
substitutes nothing that could be captured. Neither refuses when the inner `x`
has another type, which makes it another variable. The proof rests on a lemma
that a term's value depends only on the variables it mentions.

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
the proofs read whole from 131 to 392. The problem reader still refuses an
operator whose nil terminator is not a constant or a literal, so `+` and `*`
keep problems out.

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
`assert` in 352 of 427 incomplete reads. The problem reader is the larger
coverage bottleneck. A whole read measures elaboration of assumptions or
assertions. The checker will still need the end-to-end agreement theorem and
its own proof-rule checks for a verdict.

### Standalone CPC reader

`Proof.readText` reads a proof over an elaborated signature. It returns
`none` if the text is unreadable, if it contains an `include` or `reference`
directive, or if the elaborator cannot read an assumption or declaration.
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
`correct___kairos_check` and `refutedText_iff` to establish `RefutedText` for
the original file. The theorem holds for every well-formed Logos function
interpretation in the model. Logos supplies the proof commands, which Kairos
checks against the matched assumptions.

The first fragment includes Boolean constants, integer numerals, `not`,
`and`, `or`, equality, `+`, `*`, `<=`, `>=`, declared constants and
curried functions over these sorts, and applications of those functions.
A supported `forall` binds one Boolean or integer `@var` at a time. Proof
macros expand through the standalone reader. A free variable, an unsupported
assumption, or a failed Kairos check causes the whole check to fail. The
[older assumption probe](../probes/kairos/Assumptions.lean) is available for
term comparisons on broader inputs.

The standalone checker passed the three safe-mode cases generated with
cvc5 `a307c0f79e` and checked with Kairos `cfd258c` and Logos `7d6ace3`.
They cover a quoted Boolean constant, contradictory integer bounds, and a
quantified predicate contradicted at zero. The third proof shares an `@var`
through `define`.

Build Noesis with `lake build` from the repository root. Follow Kairos's
instructions to build its verification project, which supplies
`KairosVerification.Soundness`. From the Noesis root, put both projects on
`LEAN_PATH` and pass standalone CPC proof files extracted from cvc5's output.

```sh
noesis_lib="$PWD/.lake/build/lib/lean"
kairos_libs=$(cd /path/to/kairos/verification && lake env printenv LEAN_PATH)
LEAN_PATH="$noesis_lib:$kairos_libs" lean +leanprover/lean4:v4.36.0 --run \
  probes/kairos/Standalone.lean /path/to/Cpc.eo proof.cpc
```

## What comes next

1. **Prove the reference path for the existing fragment.** Instantiate
   `Problem.Link` in the Kairos model for quantifier-free Boolean and integer
   assertions. Use the assumption-subset theorem with Kairos's membership and
   Boolean translation checks. Require exactly one `check-sat` query and check
   the entire input for that condition, because the current reader stops at
   the first query. Exercise the theorem on real safe-mode pairs generated
   with cvc5's `--proof-print-reference` and check that a mismatched pair fails.
   [Upstream requests](upstream-requests.md)
2. **Measure coverage on both paths.** Make the corpus run repeatable, recording
   the cvc5 revision, generation failures, whole reads, timeouts, assumption
   matches and first unsupported constructs. Include relevant Ethos reference
   opt-outs from [cvc5 #13333](https://github.com/cvc5/cvc5/pull/13333), and
   investigate printed-term mismatches before extending the claimed fragment.
3. **Extend the typed model and readers where the corpus calls for it.**
   For quantified inputs, preserve binder identity through parallel `let`
   expansion under shadowing, compare typed binders and bodies with pinned
   cvc5, and carry the source and lowering theorems through quantifiers.
   Other candidates include `declare-sort` and inductive datatypes with their
   model semantics, `define-fun`, indexed operators, `as` and list operators.
