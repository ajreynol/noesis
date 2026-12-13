# Noesis frontend

- `String` holds the decoded input text. [`Lexicon`](../Noesis/Lexer.lean#L48)
  tells the lexer whether `:` can occur inside an ordinary symbol. Signature
  mode allows it, so `eo::add` is one token. Proof and problem modes disallow it.
- [`Sexp`](../Noesis/Sexp.lean#L15) is an atom or a list of S-expressions. The
  lexer turns the text into tokens and groups them into S-expressions.
- [`Scope`](../Noesis/Eunoia.lean#L166) is the Eunoia symbol table. It holds names,
  types, notation attributes, macros, and programs. Reading `Cpc.eo` extends
  the initial scope supplied to the CPC reader.
- [`Term`](../Noesis/Eunoia.lean#L70) is an elaborated Eunoia expression, such as a
  constant, variable, literal, or application. A plain `(f x)` becomes an
  application of `f` to `x` after both names are resolved.

## Current entry points

```lean
Lexer.readText        : Lexicon → String → Option (List Sexp)
Eunoia.elabSignature  : Scope → List Sexp → Option Scope
Eunoia.readTerm       : Scope → Sexp → Option Term
Cpc.readProofText     : Scope → String → Option Proof
Cvc5.readText         : String → Option Script
```

[`Cvc5.readText`](../Noesis/Cvc5.lean#L278) is the Lean model of cvc5's SMT-LIB
frontend for the supported quantifier-free Boolean and integer fragment. Its
`Script` has declarations and typed assertions. The analogous CPC entry point
is [`Cpc.readProofText`](../Noesis/Cpc.lean#L204). It also takes the elaborated
signature, and its `Proof` holds declarations and assumptions from standalone
proof text.

## Proof command syntax

A syntax-only CPC reader could have the signature
`parseProof : String → Option (List ProofCommand)`. `ProofCommand` would retain
the written commands and their arguments, including step labels, rule names,
and premises. The current CPC reader skips those step payloads. The scope is
needed when resolving names and elaborating the terms in the commands.
