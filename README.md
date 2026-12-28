# Noesis

**Noesis is still in development.**

Solvers and proof checkers prove results about the terms that their parsers build. If a
parser misreads a file, the result is right for those terms and wrong for the file. Noesis closes
this gap: it proves in Lean that an answer holds for the **original text** of an SMT-LIB problem.

1. **Noesis defines how a file is read:** its grammar, names, scopes, binders, sorts and
   commands. What an operator such as `bvadd` means comes from
   [Logos](https://github.com/cvc5/logos), the reference semantics.
2. **Noesis has its own reader, with a proof** that every term it builds has the meaning of the text.
3. **The tool must have read the same terms.** For most texts, Lean proves this about
   the parsers of Telos and Eremos. For the others, and for Kairos, Noesis compares the terms of each file.

The target is what [cvc5's safe mode](docs/spec.md#scope) accepts.

| Input | Result | What Lean proves |
| --- | --- | --- |
| SMT-LIB problem | [Telos](probes/telos/TelosAnswers.lean) or [Eremos](probes/eremos/EremosAnswers.lean) answers `sat` | Some model gives each declared symbol a value of its sort and makes every assertion true. |
| SMT-LIB problem | [Telos](probes/telos/TelosAnswers.lean) or [Eremos](probes/eremos/EremosAnswers.lean) answers `unsat` | Every assertion has a value in every model, and no model makes them all true. |
| SMT-LIB problem and its CPC proof | [Kairos accepts](probes/kairos/KairosTheories.lean) | The same as for `unsat`, even if the proof uses only some assertions. |
| CPC proof alone | [Kairos accepts](probes/kairos/Standalone.lean) | The assumptions written in the proof cannot all hold. This covers [few operators](docs/spec.md#standalone-cpc-reader) so far. |

An error or `unknown` gives no verdict. These guarantees need the Noesis checks, not only the
answer of the tool. The specification says [what they cover](docs/spec.md#theories-through-logos),
which includes reals, functions, arrays, bit-vectors, strings, sequences, sets, datatypes and
quantifiers, and [what is missing](docs/spec.md#what-comes-next).

## Where things are

| Folder | What it has |
| --- | --- |
| [`Noesis/`](Noesis/) | the definitions of the SMT-LIB, Eunoia and CPC formats, and readers for them. It needs only Lean |
| [`probes/logos/`](probes/logos/) | the [table](probes/logos/Theories.lean) that says which Logos operator each SMT-LIB name stands for, and the [verified reader](probes/logos/Reader.lean) of problems |
| [`probes/telos/`](probes/telos/), [`probes/eremos/`](probes/eremos/) | the proofs about the parsers and answers of these solvers |
| [`probes/kairos/`](probes/kairos/) | the proofs about the checks of CPC proofs |
| the rest of [`probes/`](probes/) | tests against Ethos, and a count of the lines that have to be trusted |

The results are in `probes/` and not in `Noesis/` because they need a build of the tool and of Logos.

To review the definitions, start with the BNF and Lean definitions for
[SMT-LIB problems](Noesis/SmtLib/Syntax.lean)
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

### Try both solver answers

The [two example problems](docs/spec.md#why-the-input-text-matters) differ
by one symbol. Both assert `p`. The first also asserts `(not q)`, so
`p = true` and `q = false` work. The second asserts `(not p)`, making
the assertions contradictory.

Build [Telos's verification project](docs/spec.md#theories-through-logos) through
`TelosFull` and give the path to its verification directory.

```sh
telos=/path/to/telos/verification
probes/telos/run.sh "$telos" theories solve docs/examples/sat.smt2 docs/examples/unsat.smt2
```

```text
docs/examples/sat.smt2: sat
docs/examples/unsat.smt2: unsat
```

The first run compiles the proofs, which can take a few minutes. Later runs reuse them.
[Eremos](docs/spec.md#eremos) works in the same way.

```sh
probes/eremos/run.sh /path/to/eremos/verification solve docs/examples/sat.smt2 docs/examples/unsat.smt2
```

### Check the contradiction with Kairos

This needs Kairos's verification build. The included proof was
generated with [`--proof-print-reference`](docs/upstream-requests.md#generating-a-proof-for-reference-checking).

```sh
kairos=/path/to/kairos/verification
probes/kairos/run.sh "$kairos" theories check docs/examples/unsat.smt2 docs/examples/unsat-reference.cpc
```

This verifies that `unsat.smt2` is unsatisfiable. Replacing it with
`sat.smt2` makes the check fail because the proof assumes `(not p)`.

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
