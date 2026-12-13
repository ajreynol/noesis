# Noesis

**Noesis is still in development.**

Noesis develops verified readers in Lean for SMT-LIB problem files and the
CPC proofs that cvc5 emits in safe mode. For supported inputs, Lean theorems
relate the terms returned by the readers to the meaning of the original text.

The standalone Kairos integration shows that a successful check refutes the
assumptions as written in supported CPC proofs. The cvc5 parser model covers
quantifier-free Boolean and integer assertions. End-to-end verification against
the original SMT-LIB problem file is in progress.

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

## The name

*Noesis* (νόησις) is Greek for “understanding.” The name reflects the project's
focus on what a problem or proof file actually says.

## Documentation

- [Specification and supported fragments](docs/spec.md)
- [Internal documentation and test probes](docs/README.md)
