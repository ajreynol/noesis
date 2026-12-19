# Noesis

**Noesis is still in development.**

Noesis develops verified readers in Lean for SMT-LIB problem files and the
CPC proofs that cvc5 emits in safe mode. For supported inputs, Lean theorems
relate the terms returned by the readers to the meaning of the original text.

The [Noesis integration with Telos](docs/spec.md#telos-solving) solves
a problem directly. For a single query over Boolean and integer constants,
Lean proves that `sat` means the original problem has a satisfying assignment
and `unsat` means it has none.

Given a CPC proof for a problem in the same fragment, the
[Noesis integration with Kairos](docs/spec.md#kairos-reference-checking)
proves that a successful check implies the original problem has no satisfying
assignment. The
[standalone checker](docs/spec.md#standalone-cpc-reader) proves that the
assumptions written in the proof cannot all hold.

## Where the languages are defined

Start with the BNF and Lean definitions for [SMT-LIB problems](Noesis/SmtLib/Syntax.lean)
and [Eunoia signatures and proofs](Noesis/Eunoia/Syntax.lean). Both use
[`Lexer.Reads`](Noesis/Lexer.lean) for tokens and parentheses. The
[review guide](docs/frontend.md#31-concrete-grammars) traces the grammar
through elaboration and semantics to the [trusted base](docs/frontend.md#10-what-has-to-be-trusted).

## Build and run

Build the Lean library and diagnostic CLI from the repository root with the
version pinned in [`lean-toolchain`](lean-toolchain).

```sh
lake build Noesis noesis
```

Inspect the typed assertions of a supported SMT-LIB problem with the `cvc5`
subcommand.

```sh
.lake/build/bin/noesis cvc5 path/to/problem.smt2
```

To solve a problem with Telos, build its verification project including
`TelosFull` and use the [flattened CPC signature](docs/spec.md#safe-mode-baseline).

```sh
probes/telos/run.sh /path/to/telos/verification solve /path/to/Cpc.eo problem.smt2
```

To check a problem against a proof, build Kairos's verification project as
well. Use the flattened CPC signature and a proof produced with
[`--proof-print-reference`](docs/upstream-requests.md#generating-a-proof-for-reference-checking).

```sh
probes/kairos/run.sh /path/to/kairos/verification reference /path/to/Cpc.eo problem.smt2 proof.cpc
```

## The name

*Noesis* (νόησις) is Greek for “understanding.” The name reflects the project's
focus on what a problem or proof file actually says.

## Documentation

- [Specification and supported fragments](docs/spec.md)
- [Internal documentation and test probes](docs/README.md)

## How this repository is maintained

This repository is part of the **Eunoia ecosystem** and follows its shared
repository policy, kept by [kanon](https://github.com/ajreynol/kanon) in
[`docs/policy.md`](https://github.com/ajreynol/kanon/blob/main/docs/policy.md).

AI agents draft code and documentation under human supervision. The human
maintainer sets the direction, reviews proposed changes and decides what to
publish. Line-by-line code review and independent reproduction of every
measurement fall outside routine supervision.

The `anoieu / policy` check uses policy contract 1.
