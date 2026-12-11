# Documentation

[The charter](../README.md) is the entry point. It was replaced on 2026-12-10:
noesis now defines how text becomes a term, and no longer aims at a verified
Eunoia compiler.

**A first sketch exists, for CPC proofs rather than problem files.** On
2026-12-11 the maintainer chose to start with the assumptions of CPC proofs. The
charter's goal 1 still names problem files and has not been changed.

| file | what it is |
| --- | --- |
| [`../Noesis/Meaning.lean`](../Noesis/Meaning.lean) | the definition: what the assumptions of a proof file mean, given a model. It builds no term. `Refuted` is what a checker's `correct` should mean |
| [`../Noesis/Examples.lean`](../Noesis/Examples.lean) | the three parser bugs of logos #552, each proved to change a satisfiable assumption into an unsatisfiable one |

`lake build` in `tools/noesis` checks both, on logos's Lean (4.36.0). No reader
is proved against the definition yet. Logos's parser cannot be, because its
term reader is `partial`.

**The charter's description of `define` disagrees with the manual.** The charter
says the Eunoia user manual makes `define` capture. The manual at ethos
`15630b7a` (line 168) calls it a hygienic macro, and the definition follows the
manual.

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
