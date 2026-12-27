# Noesis

**Noesis is still in development.**

Noesis connects solver and proof checker answers to the **original input
text**. It targets SMT-LIB problems and the CPC proofs that cvc5 emits in
safe mode. Telos, Eremos and Kairos prove results about parsed terms. Noesis
reads the input independently and checks that the terms agree. Lean proves what
each successful Noesis call means.

| Input to Noesis | Result | What Lean proves |
| --- | --- | --- |
| SMT-LIB problem | [Telos `sat`](probes/telos/TelosSolver.lean#L136) | Some assignment gives each constant a value of its declared sort and makes every assertion true. |
| SMT-LIB problem | [Telos `unsat`](probes/telos/TelosSolver.lean#L132) | Every assertion has a value under every assignment of the declared sorts, and no such assignment satisfies them all. |
| SMT-LIB problem and reference CPC proof | [Kairos accepts](probes/kairos/Reference.lean) | The same `unsat` conclusion holds for the problem, even if the proof uses only some assertions. |
| Standalone CPC proof | [Kairos accepts](probes/kairos/Standalone.lean) | The assumptions written in the proof cannot all hold in any well-formed Logos model of the supplied signature. |

The problem results cover [one query over Boolean and integer constants](docs/spec.md#shared-problem-fragment).
An error or `unknown` gives no verdict. The [standalone proof reader](docs/spec.md#standalone-cpc-reader)
has its own scope. These guarantees require the Noesis checks in addition
to the upstream solver or checker verdict.

## Where the languages are defined

Start with the BNF and Lean definitions for [SMT-LIB problems](Noesis/SmtLib/Syntax.lean)
and [Eunoia signatures and proofs](Noesis/Eunoia/Syntax.lean). Both use
[`Lexer.Reads`](Noesis/Lexer.lean) for tokens and parentheses. The
[review guide](docs/frontend.md#31-concrete-grammars) traces the grammar
through elaboration and semantics to the [trusted base](docs/frontend.md#10-what-has-to-be-trusted).

## Build and run

From the repository root, build the library and diagnostic CLI with the
Lean version pinned in [`lean-toolchain`](lean-toolchain).

```sh
lake build Noesis noesis
```

To inspect the typed assertions of an example problem, run

```sh
.lake/build/bin/noesis cvc5 docs/examples/sat.smt2
```

### Try both solver answers

The [two example problems](docs/spec.md#why-the-input-text-matters) differ
by one symbol. Both assert `p`. The first also asserts `(not q)`, so
`p = true` and `q = false` work. The second asserts `(not p)`, making
the assertions contradictory.

Build [Telos's verification project](docs/spec.md#telos-solving) through
`TelosFull` and set the paths to its verification directory and the
[flattened CPC signature](docs/spec.md#safe-mode-baseline).

```sh
telos=/path/to/telos/verification
sig=/path/to/Cpc.eo
probes/telos/run.sh "$telos" solve "$sig" docs/examples/sat.smt2 docs/examples/unsat.smt2
```

```text
docs/examples/sat.smt2: sat
docs/examples/unsat.smt2: unsat
```

### Check the contradiction with Kairos

The [Kairos integration](docs/spec.md#kairos-reference-checking) requires
Kairos's verification build and the same signature. The included proof was
generated with [`--proof-print-reference`](docs/upstream-requests.md#generating-a-proof-for-reference-checking).

```sh
kairos=/path/to/kairos/verification
sig=/path/to/Cpc.eo
probes/kairos/run.sh "$kairos" reference "$sig" docs/examples/unsat.smt2 docs/examples/unsat-reference.cpc
```

This verifies that `unsat.smt2` is unsatisfiable. Replacing it with
`sat.smt2` makes the check fail because the proof assumes `(not p)`.

### More theories

Both tools also work on problems with reals, functions, arrays, bit-vectors,
strings, sequences, sets, tuples, datatypes and quantifiers. These results take the
meaning of the operators from Logos. The specification explains
[what they prove and what they trust](docs/spec.md#theories-through-logos).

```sh
probes/telos/run.sh "$telos" theories solve problem.smt2
probes/kairos/run.sh "$kairos" theories check problem.smt2 proof.cpc
```

The first run compiles the proofs, which can take a few minutes. Later runs reuse them.

The same reader checks answers of [Eremos](docs/spec.md#eremos) about Booleans,
integers, reals, bit-vectors, strings, regular expressions, arrays, datatypes, declared sorts,
functions and quantifiers.

```sh
probes/eremos/run.sh /path/to/eremos/verification solve problem.smt2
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
