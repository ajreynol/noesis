# Documentation

## Results and how to check them

Start with [two problems that differ by one symbol](spec.md#why-the-input-text-matters)
or [run them locally](../README.md#try-both-solver-answers).

- [Telos](spec.md#telos-solving) proves both `sat` and `unsat` answers sound for
  the original SMT-LIB text.
- [Kairos with a reference](spec.md#kairos-reference-checking) proves the
  same `unsat` claim for a problem in the [shared fragment](spec.md#shared-problem-fragment).
- [Kairos with a standalone proof](spec.md#standalone-cpc-reader) proves
  refutation of the assumptions written in the proof.
- The [trust review](frontend.md#10-what-has-to-be-trusted) shows which
  definitions to read and how to reproduce the line counts and axiom checks.

The spec measures how many of cvc5's regressions these checks
[cover](spec.md#theories-through-logos). The
[safe-mode baseline](spec.md#safe-mode-baseline) measures earlier reader coverage.

## Code and document index

The Lean files directly in [`Noesis/`](../Noesis/), [`Noesis/SmtLib/`](../Noesis/SmtLib/)
and [`Noesis/Eunoia/`](../Noesis/Eunoia/) are the definitions, the trusted base
([frontend.md](frontend.md#10-what-has-to-be-trusted)). The files in
[`Noesis/Proof/`](../Noesis/Proof/) are the readers and the theorems about them
and the definitions, checked by Lean. [`Noesis/Tool/`](../Noesis/Tool/) is
tooling for the `noesis` command.

| file | what it is |
| --- | --- |
| [`frontend.md`](frontend.md) | the three definitions (SMT-LIB problems, Eunoia proofs, Eunoia signatures): their shared types and key methods, the trusted base, and the parsers each is meant to be instantiated with |
| [`spec.md`](spec.md) | the three definitions, parser agreement, solver and checker theorems, and current coverage |
| [`upstream-requests.md`](upstream-requests.md) | requests and proposed interfaces for upstream tools |
| [`../Noesis/Sexp.lean`](../Noesis/Sexp.lean) | s-expressions, in logos's shape |
| [`../Noesis/Lexer.lean`](../Noesis/Lexer.lean) | ethos's lexical grammar, from characters to s-expressions, and the stricter one of problem files |
| [`../Noesis/SmtLib/Syntax.lean`](../Noesis/SmtLib/Syntax.lean) | the concrete grammar and trees for sorts, terms, commands and the first SMT-LIB query |
| [`../Noesis/Eunoia/Syntax.lean`](../Noesis/Eunoia/Syntax.lean) | the concrete grammar and trees for Eunoia terms, signature declarations and proof commands |
| [`../Noesis/Eunoia.lean`](../Noesis/Eunoia.lean) | the Eunoia definition: the term an expression of a signature or a proof stands for, with the typing and evaluation that choose an overload and infer a nil terminator with parameters, and the `Query` a problem or a proof comes down to |
| [`../Noesis/Eunoia/Ethos.lean`](../Noesis/Eunoia/Ethos.lean) | the native operator reductions supplied to the Eunoia definition for the CPC reader |
| [`../Noesis/Model.lean`](../Noesis/Model.lean) | models of a signature: the value of a term, and `RefutedTerms`, shared by the SMT-LIB and proof definitions |
| [`../Noesis/SmtLib.lean`](../Noesis/SmtLib.lean) | direct interpretation of the syntax trees in an SMT-LIB structure, the structure of a signature model, `SatisfiableText` and `UnsatisfiableText` |
| [`../Noesis/SmtLib/BoolInt.lean`](../Noesis/SmtLib/BoolInt.lean) | the Boolean and integer structure used in the Telos and Kairos theorems |
| [`../Noesis/Proof.lean`](../Noesis/Proof.lean) | the proof definition: a proof's declarations and assumptions as terms, `Refuted`, and `RefutedText` of standalone proof text |
| [`../Noesis/Proof/Lexer.lean`](../Noesis/Proof/Lexer.lean) | the lexer and bracket matcher, proved to return exactly what the grammar allows |
| [`../Noesis/Proof/SyntaxReader.lean`](../Noesis/Proof/SyntaxReader.lean) | text readers for the three grammars, their agreement theorems and `Eunoia.readSignatureText` |
| [`../Noesis/Proof/SyntaxExamples.lean`](../Noesis/Proof/SyntaxExamples.lean) | kernel-checked examples of accepted syntax, malformed commands and the limits of elaboration |
| [`../probes/trust/Measure.lean`](../probes/trust/Measure.lean) | counts definition dependencies, enforces grammar independence and reports the axioms of selected theorems |
| [`../Noesis/Proof/ProofReader.lean`](../Noesis/Proof/ProofReader.lean) | the all-or-nothing `readText` reader of standalone proof text, and the theorem relating `RefutedText` to refutation of the terms it returns |
| [`../Noesis/Proof/Problem.lean`](../Noesis/Proof/Problem.lean) | the problem reader: SMT-LIB text into terms of a signature, substituting a `let` unless that would capture, with the `Link` that its theorem assumes: SMT-LIB's operators and facts about a model of the signature |
| [`../Noesis/Proof/ProblemAgrees.lean`](../Noesis/Proof/ProblemAgrees.lean) | reader agreement and the theorem carrying refutation of a subset of the assertions to the problem |
| [`../Noesis/Proof/Cvc5.lean`](../Noesis/Proof/Cvc5.lean) | the typed Boolean and integer trees built by the pinned parser, with operator and declaration checks |
| [`../Noesis/Proof/Cvc5Lowering.lean`](../Noesis/Proof/Cvc5Lowering.lean) | CPC lowering and the theorem relating each lowered assertion's value to its typed tree |
| [`../Noesis/Proof/Cvc5Agrees.lean`](../Noesis/Proof/Cvc5Agrees.lean) | agreement of supported expressions with the SMT-LIB definition, including parallel `let` |
| [`../Noesis/Proof/BoolIntOps.lean`](../Noesis/Proof/BoolIntOps.lean) | primitive equations and arity checks for Boolean and integer operations |
| [`../Noesis/Proof/BoolIntExpr.lean`](../Noesis/Proof/BoolIntExpr.lean) | definedness and agreement of typed expressions under corresponding assignments, including parallel `let` |
| [`../Noesis/Proof/BoolInt.lean`](../Noesis/Proof/BoolInt.lean) | one-query reader and the transfer of models and refutations of lowered assertions to the original problem text |
| [`../Noesis/Proof/Examples.lean`](../Noesis/Proof/Examples.lean) | the three parser bugs of logos #552, written as problem files, each proved to change a satisfiable assertion into an unsatisfiable one |
| [`../Noesis/Proof/Probes.lean`](../Noesis/Proof/Probes.lean) | the Eunoia definition against ethos: the binding probes, cases of sugar, overloads and nil terminators with parameters, each proved to give the term ethos builds; and the problem reader on the capture and quoting witnesses, `let` and functions |
| [`../Noesis/Proof/Capture.lean`](../Noesis/Proof/Capture.lean) | one text that is a refuted CPC proof and a satisfiable SMT-LIB problem, because only Eunoia captures |
| [`../Noesis/Tool/Show.lean`](../Noesis/Tool/Show.lean) | tooling, not a definition: prints terms, and reads a file one command at a time so that a command with no meaning can be reported and stepped over |
| [`../probes/binding/`](../probes/binding/) | eight small proofs that show how ethos binds names, each with its expected verdict. `run.sh path/to/ethos` checks them |
| [`../probes/lexer/`](../probes/lexer/) | compares the grammar with ethos's own lexer, on files and on random text. `run.sh path/to/ethos-checkout [FILE...]` builds ethos's lexer and runs it |
| [`../probes/terms/`](../probes/terms/) | compares how Noesis and Ethos read proof assumptions. `run.sh path/to/ethos SIGNATURE PROOF...` runs it. The safe-mode baseline documents the cvc5 invocation. `cvc5-proofs.sh` was used for the unrestricted run |
| [`../probes/problems/`](../probes/problems/) | checks that each assumption of a proof is one of its problem's assertions, as the two readers give them. `compare.py path/to/noesis SIGNATURE PROOF...` runs it on proofs `cvc5-proofs.sh` made |
| [`../probes/cvc5/`](../probes/cvc5/) | compares accepted and rejected scripts and typed trees against the pinned public cvc5 parser API |
| [`../probes/logos/LogosBridge.lean`](../probes/logos/LogosBridge.lean) | shared Logos model, declaration keys, assertion comparison and transfer of models and refutations |
| [`../probes/logos/Theories.lean`](../probes/logos/Theories.lean) | the SMT-LIB structure of a Logos model: which Logos operator each SMT-LIB name is. The results on more theories trust it |
| [`../probes/logos/Reader.lean`](../probes/logos/Reader.lean) | reads a problem text as Logos terms, with proofs that they have the text's meaning. [`ReaderTerms.lean`](../probes/logos/ReaderTerms.lean) builds the terms of the operators, and [`ReaderOperators.lean`](../probes/logos/ReaderOperators.lean) proves each one |
| [`../probes/logos/Instances.lean`](../probes/logos/Instances.lean) | finds what sorts such as `(List Int)` stand for in a checker's terms. The reader checks the result, so nothing trusts this search |
| [`../probes/logos/coverage.py`](../probes/logos/coverage.py) | measures what the three checkers and Noesis cover on the problems in some directories that cvc5's safe mode accepts. The runners' `coverage` modes start it. It gives one problem at a time to a Lean program for [Telos](../probes/telos/Coverage.lean), [Eremos](../probes/eremos/Coverage.lean) or [Kairos](../probes/kairos/Coverage.lean), which answers in a [shared loop](../probes/logos/Serve.lean) |
| [`../probes/telos/TelosTheories.lean`](../probes/telos/TelosTheories.lean) | compares the terms that Telos reads with Noesis's, for more theories |
| [`../probes/telos/TelosAnswers.lean`](../probes/telos/TelosAnswers.lean) | the solver for more theories, with its [CLI](../probes/telos/SolveTheories.lean) and [tests](../probes/telos/TheoryTests.lean). It compares only the texts that the proof in `TelosScript.lean` does not cover |
| [`../probes/telos/TelosScript.lean`](../probes/telos/TelosScript.lean) | the proof that Telos and Noesis read the same terms in a text, also with definitions and datatypes. [The spec](spec.md#teloss-parser) lists its parts and says which texts it covers. [`ReaderSyntax.lean`](../probes/logos/ReaderSyntax.lean) has what it shares with the proof for Eremos, [`DatatypeSyntax.lean`](../probes/logos/DatatypeSyntax.lean) and [`GenericSyntax.lean`](../probes/logos/GenericSyntax.lean) how a text declares datatypes without and with parameters, and [`SortDefinitions.lean`](../probes/logos/SortDefinitions.lean) what a text means without the sorts that it defines |
| [`../probes/eremos/EremosAnswers.lean`](../probes/eremos/EremosAnswers.lean) | Eremos with proofs that its answers hold for the SMT-LIB text, with its [CLI](../probes/eremos/SolveTheories.lean), [tests](../probes/eremos/TheoryTests.lean) and [runner](../probes/eremos/run.sh). It compares only the texts that the proof in `EremosCommands.lean` does not cover |
| [`../probes/eremos/EremosTheories.lean`](../probes/eremos/EremosTheories.lean) | compares the terms that Eremos reads with Noesis's. [`EremosTerms.lean`](../probes/eremos/EremosTerms.lean) has the terms that Eremos reads the operators as, [`EremosWords.lean`](../probes/eremos/EremosWords.lean) those for bit-vectors, and [`EremosTexts.lean`](../probes/eremos/EremosTexts.lean) those for strings and regular expressions. Each one is proved |
| [`../probes/eremos/EremosLexer.lean`](../probes/eremos/EremosLexer.lean) | the proof that Eremos divides a text into the S-expressions that `Lexer.lean` defines |
| [`../probes/eremos/EremosCommands.lean`](../probes/eremos/EremosCommands.lean) | the proof that Eremos and Noesis read the same terms in a text, also with definitions and datatypes. It uses proofs about [terms in memory](../probes/eremos/EremosNodes.lean), [sorts](../probes/eremos/EremosSorts.lean), [declarations](../probes/eremos/EremosNames.lean), [strings](../probes/eremos/EremosExpressions.lean), [calls of functions](../probes/eremos/EremosPatterns.lean), [definitions](../probes/eremos/EremosDefinitions.lean) and [assertions](../probes/eremos/EremosAssertions.lean) |
| [`../probes/kairos/KairosTheories.lean`](../probes/kairos/KairosTheories.lean) | the reference checker for more theories, with its [CLI](../probes/kairos/CheckTheories.lean) and [tests](../probes/kairos/TheoryTests.lean) |
| [`../probes/kairos/Asserted.lean`](../probes/kairos/Asserted.lean) | the proof that a definition can be read as an assertion, as Kairos does. [`Definitions.lean`](../probes/kairos/Definitions.lean) reads a problem in that way, [`Extension.lean`](../probes/kairos/Extension.lean) adds the defined functions to a model, with [`Codes.lean`](../probes/kairos/Codes.lean) to number them, and [`Transport.lean`](../probes/kairos/Transport.lean) proves that the other terms keep their values |
| [`../probes/telos/TelosSolver.lean`](../probes/telos/TelosSolver.lean) | integrated solver and proofs that both definite answers hold for the SMT-LIB text |
| [`../probes/telos/run.sh`](../probes/telos/run.sh) | builds the optional Telos integration and runs the [solver CLI](../probes/telos/Solve.lean) or [tests](../probes/telos/SolverTests.lean) |
| [`../probes/kairos/KairosBridge.lean`](../probes/kairos/KairosBridge.lean) | translates Kairos's refutation of a conjunction to the shared model |
| [`../probes/kairos/Reference.lean`](../probes/kairos/Reference.lean) | reference checker and `correct_reference` theorem about the original SMT-LIB problem |
| [`../probes/kairos/run.sh`](../probes/kairos/run.sh) | builds the optional integrations and runs the [reference CLI](../probes/kairos/CheckReference.lean), [reference tests](../probes/kairos/ReferenceTests.lean) or standalone checks |
| [`../probes/kairos/Standalone.lean`](../probes/kairos/Standalone.lean) | checks correspondence of assumptions and composes Kairos's verdict with the standalone CPC text theorem |
| [`../probes/kairos/Assumptions.lean`](../probes/kairos/Assumptions.lean) | translates Noesis's standalone assumptions, compares them with Logos's, and runs both Kairos checks on the translated terms |
| [`../Main.lean`](../Main.lean) | the `noesis` command: `tokens` prints a file's tokens, `signature` what the definition makes of each command of a signature, `proof` the term of each assumption of a proof, `problem` the term of each assertion, and `cvc5` the typed trees or explicit CPC lowering |

`lake build Noesis noesis` from the repository root checks the library and
builds the diagnostic command. The optional integrations require each
project's verification build.

**`define` is hygienic for symbols and captures variables.** The Eunoia manual
says both, at lines 170 and 635 of ethos `e13c7a42`, and ethos does both: a
`define`'s free symbols are read where it is written, and its arguments are
captured by its binders. cvc5's proofs rely on the capture. The probes show it,
and [spec.md](spec.md#binding-where-the-languages-differ) explains what follows.

## Parked: the compiler

These belong to [the first charter](https://github.com/ajreynol/eudaimonia/blob/98872c1/tools/noesis/README.md).
They are kept, with a note added at the top of each page, but are not maintained
and are no part of the current goals.

| parked | what it is |
| --- | --- |
| [`question-7.md`](question-7.md) | where the invariant core of a checker stops and a signature begins, from this repository's evidence |
| [`passes.md`](passes.md) | every pass of `ethos-eoc`, and whether a Lean counterpart could be proved, validated per run, or only checked |
| [`prerequisites.md`](prerequisites.md) | what a verified compiler would rest on, and which project owns each part |
| [`eos-in-lean.md`](eos-in-lean.md) | what a Lean definition of `smt.eos` looks like, and the four things that do not go through |
| [`../lean/Eos.lean`](../lean/Eos.lean) | that definition, for the core symbols, with 23 guards against the generated Lean. [`../lean/check.sh`](../lean/check.sh) runs them |

**Restart it if** many calculi need sound checkers, or if people come to rely on
the verification conditions `ethos-eoc` generates.

**Where to restart.** What exists is a fragment of a semantics, not a verified
compiler. Recheck it against the current compiler and Lean versions first: it was
measured at ethos `140716f7` and logos `be479120`, with Lean 4.33.0. The first
probe is still a preservation theorem for `linear_patterns`.
