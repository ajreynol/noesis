# Documentation

[The charter](../README.md) is the entry point. [`spec.md`](spec.md) says what
noesis is building towards: definitions of SMT-LIB problem files, Eunoia
signatures and CPC proofs, and a parser verified against each. The charter was
replaced on 2026-12-10, and noesis no longer aims at a verified Eunoia compiler.

| file | what it is |
| --- | --- |
| [`spec.md`](spec.md) | the target: the three definitions, what is proved about each parser, the two theorems about a checker's `correct` they serve, and how far the code is from it |
| [`../Noesis/Sexp.lean`](../Noesis/Sexp.lean) | s-expressions, in logos's shape |
| [`../Noesis/Lexer.lean`](../Noesis/Lexer.lean) | ethos's lexical grammar, from characters to s-expressions, and a reader proved to return exactly what it allows |
| [`../Noesis/SmtLib.lean`](../Noesis/SmtLib.lean) | the SMT-LIB definition: what a problem file's assertions mean, given a model. It builds no term |
| [`../Noesis/Eunoia.lean`](../Noesis/Eunoia.lean) | the Eunoia definition: the term an expression of a signature or a proof stands for, with the typing and evaluation that choose an overload and infer a nil terminator with parameters |
| [`../Noesis/Cpc.lean`](../Noesis/Cpc.lean) | the CPC definition: those terms valued in a model of the signature's operators, and `Refuted`. It is written for any signature in the fragment |
| [`../Noesis/Problem.lean`](../Noesis/Problem.lean) | the problem reader: SMT-LIB text into terms of a signature, substituting a `let` unless that would capture, with the `Link` between an SMT-LIB model and a model of the signature that its theorem assumes |
| [`../Noesis/ProblemAgrees.lean`](../Noesis/ProblemAgrees.lean) | the reader's proof: each expression has the value its term has, and a problem is unsatisfiable exactly when its terms are refuted |
| [`../Noesis/Probes.lean`](../Noesis/Probes.lean) | the Eunoia definition against ethos: the binding probes, cases of sugar, overloads and nil terminators with parameters, each proved to give the term ethos builds; and the problem reader on the capture and quoting witnesses, `let` and functions |
| [`../Noesis/Show.lean`](../Noesis/Show.lean) | tooling, not a definition: prints terms, and reads a file one command at a time so that a command with no meaning can be reported and stepped over |
| [`../Noesis/Capture.lean`](../Noesis/Capture.lean) | one text that is a refuted CPC proof and a satisfiable SMT-LIB problem, because only Eunoia captures |
| [`../Noesis/Examples.lean`](../Noesis/Examples.lean) | the three parser bugs of logos #552, written as problem files, each proved to change a satisfiable assertion into an unsatisfiable one |
| [`../probes/binding/`](../probes/binding/) | eight small proofs that show how ethos binds names, each with its expected verdict. `run.sh path/to/ethos` checks them |
| [`../probes/lexer/`](../probes/lexer/) | compares the grammar with ethos's own lexer, on files and on random text. `run.sh path/to/ethos-checkout [FILE...]` builds ethos's lexer and runs it |
| [`../probes/terms/`](../probes/terms/) | compares the terms the Eunoia definition gives a proof's assumptions with the ones ethos builds. `run.sh path/to/ethos SIGNATURE PROOF...` runs it; `cvc5-proofs.sh` makes proofs to run it on |
| [`../probes/problems/`](../probes/problems/) | checks that each assumption of a proof is one of its problem's assertions, as the two readers give them. `compare.py path/to/noesis SIGNATURE PROOF...` runs it on proofs `cvc5-proofs.sh` made |
| [`../Main.lean`](../Main.lean) | the `noesis` command: `tokens` prints a file's tokens, `signature` what the definition makes of each command of a signature, `proof` the term of each assumption of a proof, and `problem` the term of each assertion of a problem |

`lake build` in `tools/noesis` checks the Lean, on logos's Lean (4.36.0), and
`lake build noesis` builds the command. The lexer is proved, and so is a
reader of SMT-LIB problems into terms, for a first fragment. No reader of
proofs into a checker's terms exists yet. Logos's cannot be proved as it is
written, because its term reader is `partial`.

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
