# Documentation

The specification describes the [target scope](spec.md#scope),
[trust assumptions](spec.md#trust-and-checker-integration),
[coverage](spec.md#safe-mode-baseline) and
[next milestones](spec.md#what-comes-next).

| file | what it is |
| --- | --- |
| [`frontend.md`](frontend.md) | the three definitions (SMT-LIB problems, Eunoia proofs, Eunoia signatures): their shared types and key methods, the trusted base, and the parsers each is meant to be instantiated with |
| [`spec.md`](spec.md) | the target: the three definitions, what is proved about each parser, the two theorems about a checker's `correct` they serve, and how far the code is from it |
| [`upstream-requests.md`](upstream-requests.md) | requests and proposed interfaces for upstream tools |
| [`../Noesis/Sexp.lean`](../Noesis/Sexp.lean) | s-expressions, in logos's shape |
| [`../Noesis/Lexer.lean`](../Noesis/Lexer.lean) | ethos's lexical grammar, from characters to s-expressions, and a reader proved to return exactly what it allows |
| [`../Noesis/SmtLib.lean`](../Noesis/SmtLib.lean) | the SMT-LIB definition: what a problem file's assertions mean in an SMT-LIB structure, and the structure of a model of a Eunoia signature. It builds no term |
| [`../Noesis/Cvc5.lean`](../Noesis/Cvc5.lean) | the typed Boolean and integer trees built by the pinned parser, with operator and declaration checks |
| [`../Noesis/Cvc5Lowering.lean`](../Noesis/Cvc5Lowering.lean) | CPC lowering and the theorem relating each lowered assertion's value to its typed tree |
| [`../Noesis/Cvc5Agrees.lean`](../Noesis/Cvc5Agrees.lean) | agreement of supported expressions with the SMT-LIB definition, including parallel `let` |
| [`../Noesis/Eunoia.lean`](../Noesis/Eunoia.lean) | the Eunoia definition: the term an expression of a signature or a proof stands for, with the typing and evaluation that choose an overload and infer a nil terminator with parameters, and the `Query` a problem or a proof comes down to |
| [`../Noesis/Eunoia/Ethos.lean`](../Noesis/Eunoia/Ethos.lean) | the native operator reductions supplied to the Eunoia definition for the CPC reader |
| [`../Noesis/Model.lean`](../Noesis/Model.lean) | models of a signature: the value of a term, and `RefutedTerms`, shared by the SMT-LIB and proof definitions |
| [`../Noesis/Proof.lean`](../Noesis/Proof.lean) | the proof definition: a proof's declarations and assumptions as terms, `Refuted`, the all-or-nothing `readText` reader, and the theorem relating `RefutedText` to refutation of the terms it returns |
| [`../Noesis/Problem.lean`](../Noesis/Problem.lean) | the problem reader: SMT-LIB text into terms of a signature, substituting a `let` unless that would capture, with the `Link` that its theorem assumes: SMT-LIB's operators and facts about a model of the signature |
| [`../Noesis/ProblemAgrees.lean`](../Noesis/ProblemAgrees.lean) | reader agreement and the theorem carrying refutation of a subset of the assertions to the problem |
| [`../Noesis/Probes.lean`](../Noesis/Probes.lean) | the Eunoia definition against ethos: the binding probes, cases of sugar, overloads and nil terminators with parameters, each proved to give the term ethos builds; and the problem reader on the capture and quoting witnesses, `let` and functions |
| [`../Noesis/Show.lean`](../Noesis/Show.lean) | tooling, not a definition: prints terms, and reads a file one command at a time so that a command with no meaning can be reported and stepped over |
| [`../Noesis/Capture.lean`](../Noesis/Capture.lean) | one text that is a refuted CPC proof and a satisfiable SMT-LIB problem, because only Eunoia captures |
| [`../Noesis/Examples.lean`](../Noesis/Examples.lean) | the three parser bugs of logos #552, written as problem files, each proved to change a satisfiable assertion into an unsatisfiable one |
| [`../probes/binding/`](../probes/binding/) | eight small proofs that show how ethos binds names, each with its expected verdict. `run.sh path/to/ethos` checks them |
| [`../probes/lexer/`](../probes/lexer/) | compares the grammar with ethos's own lexer, on files and on random text. `run.sh path/to/ethos-checkout [FILE...]` builds ethos's lexer and runs it |
| [`../probes/terms/`](../probes/terms/) | compares how Noesis and Ethos read proof assumptions. `run.sh path/to/ethos SIGNATURE PROOF...` runs it. The safe-mode baseline documents the cvc5 invocation. `cvc5-proofs.sh` was used for the unrestricted run |
| [`../probes/problems/`](../probes/problems/) | checks that each assumption of a proof is one of its problem's assertions, as the two readers give them. `compare.py path/to/noesis SIGNATURE PROOF...` runs it on proofs `cvc5-proofs.sh` made |
| [`../probes/cvc5/`](../probes/cvc5/) | compares accepted and rejected scripts and typed trees against the pinned public cvc5 parser API |
| [`../probes/kairos/Standalone.lean`](../probes/kairos/Standalone.lean) | checks correspondence of assumptions and composes Kairos's verdict with the standalone CPC text theorem |
| [`../probes/kairos/Assumptions.lean`](../probes/kairos/Assumptions.lean) | translates Noesis's standalone assumptions, compares them with Logos's, and runs both Kairos checks on the translated terms |
| [`../Main.lean`](../Main.lean) | the `noesis` command: `tokens` prints a file's tokens, `signature` what the definition makes of each command of a signature, `proof` the term of each assumption of a proof, `problem` the term of each assertion, and `cvc5` the typed trees or explicit CPC lowering |

`lake build` from the repository root checks the Lean, on logos's Lean (4.36.0).
`lake build noesis` builds the command. The lexer, SMT-LIB reader and standalone
CPC reader have agreement theorems for their fragments. The `noesis proof`
command shows assumptions for diagnosis. The standalone Kairos integration checks
proofs through the checker API and returns a proof of `RefutedText`. [Standalone CPC reader](spec.md#standalone-cpc-reader)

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
