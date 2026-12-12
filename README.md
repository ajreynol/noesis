# Noesis

Noesis is building **verified readers in Lean for the SMT-LIB problems and CPC
proofs of cvc5's safe mode**. It defines what assertions and proof assumptions
mean as written. The problem reader will model how a pinned cvc5 elaborates
SMT-LIB into typed terms and prove that lowering those terms to CPC preserves
their meaning. The proof reader uses the Eunoia declarations in `Cpc.eo`.
The library is intended for checkers such as Kairos and Logos.
[Specification](docs/spec.md)

A **child project** of the Eudaimonia build framework, started on 2026-09-01 and
given this charter in place of its first one, which was a verified Eunoia
compiler.

## The question

**Can the step from text to term be something a reader of one page understands
and a checker can rely on?**

The verified checkers prove that a list of terms is unsatisfiable. A person has a
file. Each checker gets from one to the other with a parser of its own that
nothing is proved about, and that is where wrong `correct` verdicts have come
from: logos [#552](https://github.com/cvc5/logos/pull/552) fixed three. The `let`
bug among them was in ethos, logos, kairos and pathos at once, so comparing the
checkers with each other could not show it.

## Scope

- **SMT-LIB problems.** The target is the input fragment admitted by cvc5's
  `--safe-mode=safe` with CPC proof production. Safe mode limits the theories,
  commands and options to features with proof and model support. The first
  milestone uses non-incremental scripts with one `check-sat`.
  `check-sat-assuming` and incremental sessions are deferred.
  [cvc5 option reference](https://cvc5.github.io/docs/cvc5-1.4.2/options.html#lbl-option-safe-mode)
- **CPC proofs.** The target is the proof text cvc5 emits for that fragment,
  over its corresponding `Cpc.eo`. This is the safe CPC fragment that Logos
  targets. Expert theories, `CpcExpert.eo`, and proof output that requires
  unrestricted or stable mode are outside the charter.
  [cvc5 CPC documentation](https://cvc5.github.io/docs/cvc5-1.4.2/proofs/output_cpc.html)
- **Eunoia signatures.** Support declarations, attributes, macros and the
  typing and evaluation needed to read the target CPC terms. A new Eunoia
  feature enters the roadmap when a safe-mode proof or its signature needs it.
  The implementation can stay parameterized over signatures.

Safe mode sets the coverage target. Each milestone names the smaller fragment
it supports. The agreement theorems concern the meaning of text the readers
accept, regardless of who wrote it. Measure coverage against a named cvc5
revision, invocation and signature snapshot so that changes to safe mode or
CPC are visible. [Safe-mode baseline](docs/spec.md#safe-mode-baseline)

## What the readers must prove

**Meaning is defined on the text, by each language's own rules.** In SMT-LIB, a
`let` binds a name to a value, a quantifier binds a variable, and a `define-fun`
names a function. Nothing is substituted, so there is nothing to capture. In
Eunoia, and so in a CPC proof, a variable is its name and its type, and a
`define` is a macro whose expansion can capture. The definitions are short and
are meant to be read.

**Each parser agrees with its definition.** *If the parser turns an expression
into a term, then under every interpretation of the symbols the term has the
value the text has.* Three points about this statement:

- **A parser may refuse.** Ethos and logos refuse a `let` that would capture,
  and so may this one. A parser that refuses everything would satisfy the theorem,
  so each fragment also says what must be accepted, and that is proved or tested.
- **Variadic applications keep their full argument list through operator
  resolution.** The cvc5 model determines which typed applications stay n-ary
  and which elaborate to folds or chains. CPC lowering then proves the
  equivalences it needs. For integer `+`, associativity and the identity `0`
  justify lowering `(+ a b c)` to `(+ a (+ b (+ c 0)))`.
  [cvc5 parser model](docs/spec.md#cvc5-parser-model)
- **It names no calculus.** The signature and the type of terms are
  parameters, as they are in logos's shared parser.

**CPC follows Eunoia's binding rules.** A `define` reads its free symbols where
it is written and can capture variables during expansion. cvc5's proofs rely
on that capture. An SMT-LIB `let` preserves lexical scope.
[Eunoia user manual](https://github.com/cvc5/ethos/blob/e13c7a42/user_manual.md?plain=1#L635),
[binding probes](docs/spec.md#binding-where-the-languages-differ)

## Goals, in order

1. **Verify the first CPC assumption reader.** Done for the initial fragment.
   The standalone Kairos integration proves refutation of the assumptions in
   the original CPC text. It covers Boolean and integer terms, declarations of
   constants and curried functions, `define`, `assume`, and single-variable
   universal quantifiers over `@var` variables.
   [Standalone checker](docs/spec.md#standalone-cpc-reader)
2. **Model the cvc5 problem parser.** The quantifier-free Boolean and integer
   fragment has a typed model, a differential check against pinned safe-mode
   cvc5, and a proof that lowering preserves the value of supported assertions.
   Extending the typed model to quantified inputs remains open.
   [Parser model](docs/spec.md#cvc5-parser-model)
3. **Verify the reference-file path.** Compose the problem reader's theorem
   with the checker model and the assumption membership check. Kairos
   `--reference` is the intended first integration. A `correct` result should
   establish unsatisfiability of the original SMT-LIB file.
4. **Expand from measured safe-mode gaps.** Cover `declare-sort` and inductive
   datatype declarations on both paths, then prioritize `define-fun`, indexed
   identifiers, and the remaining operators and sugar by the safe-mode corpus.
   Each extension should have a concrete input or proof that needs it.

[`docs/spec.md`](docs/spec.md#what-comes-next) gives the milestones and the
checks that close them.

## How other projects use it

| project | what it uses | what it then trusts |
| --- | --- | --- |
| kairos, logos and telos, in Lean | the library, with their own terms and model | the definitions |
| ethos and pathos's front end | the definitions, run beside them as a test | their own parsers, as now |

**Ethos stays a separate implementation.** Where it and the definition disagree,
one of them is wrong, and finding out which is part of the work.

## What is out of scope

- **General Eunoia tooling.** Full `eo::` coverage, an explicit-form signature
  printer, verification of `ethos-eoc` and verification of ethos are outside
  the reader roadmap. [Parked compiler notes](docs/README.md#parked-the-compiler)
- **The meaning of SMT-LIB's operators.** Logos's model gives that. Noesis is about
  which term the text denotes.
- **The meaning of `.eos` files.** That is `ethos-eoc`'s.
- **Whether a proof rule is sound**, and whether a proof's terms are well typed.
  Eunoia's typing and evaluation are in scope only as far as they decide which
  term a file stands for: which overload a name stands for, and what a nil
  terminator with parameters is. On 2026-12-12 the maintainer chose that noesis
  define these, rather than have the caller supply types.

**It has no authority over either language.** The SMT-LIB standard governs problem
files, and the Eunoia user manual and ethos govern Eunoia. A disagreement is a
finding to explain, and a person carries it through eudaimonia's reporting. A
project that imports the definition is choosing to state its theorem against it.

## What remains trusted

The language definitions and lexical grammar, the decoding of the file's bytes
into characters, and Lean. The initial standalone Kairos fragment has a
proved model link. Other integrations must establish their own link between
models. Tests compare the grammar with Ethos and will compare the problem parser
model with a pinned cvc5. A proof that cvc5's C++ implementation follows the
model is a separate milestone.

## What could sink it

- **Few problem files are read whole.** Assumption matching generally works in
  the baseline cases where both files are read whole, but most problem files
  still hit an unsupported construct. Report both whole-file coverage and
  assumption matching as the reader grows. [Safe-mode baseline](docs/spec.md#safe-mode-baseline)
- **The model link is too awkward to use.** The reference path needs a link
  to Logos's concrete model, including the meaning of every assertion in the
  supported fragment. Establish that on the first fragment before expanding.

## Delivery and home

**It will deliver** a Lake library on logos's Lean version, with no dependency on
logos, kairos or Mathlib, and a command, `noesis`, which prints a file's tokens
and terms for comparison with other readers. The intended first user is
Kairos, subject to its maintainer's agreement.

**Publishing stance** remains *not yet*. The lexer and first SMT-LIB reader have
agreement theorems. The standalone Kairos theorem reaches the original
CPC text on the first fragment.

**Eudaimonia is its home** because every checker eudaimonia generates carries an
unverified parser, so the parent gains from the result directly.

**It ends in one of three ways, and a person picks.** It graduates to its own
repository, which is expected once another project depends on it. It is folded into
the project that uses it, if there is only ever one. Or it is retired here with a
note saying what was learned.

## The name

*Noesis* (νόησις) is Greek for the act of understanding, as opposed to reasoning
one's way to a result. The meaning of a file should be something a person
understands by reading a definition, not something a program produces and nobody
reads.
