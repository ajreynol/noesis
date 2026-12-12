# Noesis

**Formal definitions, in Lean, of SMT-LIB problem files, Eunoia signatures and
CPC proofs, and parsers verified against them.** Noesis says what each kind of
file means as it is written, and provides for each a parser proved to respect
that. It is a library for other projects to build on.
[`docs/spec.md`](docs/spec.md) states the target: the three definitions, what
is proved about each parser, and the two theorems about a checker's `correct`
that they make possible.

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

## What it proves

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
- **Expanding an n-ary operator needs a fact about the operator.** SMT-LIB's
  `(+ a b c)` and Eunoia's `(+ a (+ b (+ c 0)))` have the same value only if `+` is
  associative and `0` is its identity. Eunoia does not require that of a nil
  terminator, so the theorem assumes it and each project proves it for its
  operators.
- **It names no calculus.** The signature and the type of terms are
  parameters, as they are in logos's shared parser.

**Eunoia's files follow Eunoia's rules, and a CPC proof is a Eunoia file.** The
[user manual](https://github.com/cvc5/ethos/blob/e13c7a42/user_manual.md?plain=1#L635)
says that a `define` captures, and ethos at that commit does. The manual also
calls `define` hygienic, and ethos reads a `define`'s free symbols where it is
written. cvc5's proofs rely on the capture, so the CPC definition captures too.
A problem file's `let` does not. [`docs/spec.md`](docs/spec.md#binding-where-the-languages-differ)
has the cases, measured against ethos.

## Goals, in order

1. **A first fragment of proofs and problem files, proved.** Booleans and
   integers, with total functions throughout. Characters to s-expressions for
   both. For CPC proofs: declarations, `define`, `assume` and binders over
   `@var` variables, as cvc5 prints them. For problem files: declarations, `let`,
   quantifiers, `assert` and one `check-sat`. It is done when kairos could use it
   for `--reference` on that fragment, and when the known capture and quoting
   witnesses are refused or read correctly. On 2026-12-11 the maintainer chose
   to start with the proofs.
2. **The rest of what `kairos --reference` accepts**: `define-fun`, `define-sort`,
   datatypes, indexed identifiers, strings and `check-sat-assuming`.
3. **Eunoia's application sugar**: `:list`, the associativity attributes and their
   nil terminators, `:chainable`, `:pairwise`, `:arg-list`, `:binder`. The rules
   follow
   [sapheneia's account](https://github.com/ajreynol/eunoia/blob/main/tools/sapheneia/docs/manual.md#45-the-desugaring-algorithm)
   and are compared with ethos on
   [anoieu's cases](https://github.com/ajreynol/anoieu/blob/main/tests/desugar/cases.txt).
   With goal 1's binding rules, and the typing and evaluation that overloads and
   nil terminators with parameters need, this completes the definition of
   Eunoia's terms.
4. **The explicit form.** Write a signature back out with every application spelled
   out, so that other tools can read it without knowing the sugar.

**Wishue:** all of the `eo::` operators defined in Lean, not only the few that
types and nil terminators use, and the programs that `ethos-eoc` generates for
them proved equal to the definitions. Most of the recent disagreements between
ethos and logos were there.

## How other projects use it

Noesis does not write Rust or C++. A translator into either would have to be
trusted or verified, which is the problem its first charter had.

| project | what it uses | what it then trusts |
| --- | --- | --- |
| kairos, logos and telos, in Lean | the library, with their own terms and model | the definitions |
| `ethos-eoc`, for its Lean, Rust and SMT-LIB output | the explicit form, as its input | the printer, and ethos's reading of a file without sugar |
| ethos and pathos's front end | the definitions, run beside them as a test | their own parsers, as now |

**The explicit form needs no change to the compiler.** On 2026-12-10, at ethos
`e13c7a42`, one small signature was written twice by hand, with sugar and without.
The two compiled to identical Lean, Rust and SMT-LIB, and a wrong expansion gave
different Lean. That is one example, and goal 4 repeats it on CPC. Declarations
keep their attributes, because the list operators look the nil terminator up.

**Ethos stays a separate implementation.** Where it and the definition disagree,
one of them is wrong, and finding out which is part of the work.

## What is out of scope

- **Verifying `ethos-eoc` or ethos.** The compiler goal is parked. Its notes stay
  in `docs/`, with the condition for restarting it: many calculi that need sound
  checkers, or people relying on the generated verification conditions.
- **The meaning of SMT-LIB's operators.** Logos's model gives that. Noesis is about
  which term the text denotes.
- **The meaning of `.eos` files.** That is `ethos-eoc`'s.
- **Whether a proof rule is sound**, and whether a proof's terms are well typed.
  Eunoia's typing and evaluation are in scope only as far as they decide which
  term a file stands for: which overload a name stands for, and what a nil
  terminator with parameters is. On 2026-12-12 the maintainer chose that noesis
  define these, rather than have the caller supply types.
- **Reading large proofs quickly.** Problem files come first. Where a checker tests
  each assumption against the problem's assertions, a mistake in reading the proof
  cannot make it accept a wrong one.

**It has no authority over either language.** The SMT-LIB standard governs problem
files, and the Eunoia user manual and ethos govern Eunoia. A disagreement is a
finding to explain, and a person carries it through eudaimonia's reporting. A
project that imports the definition is choosing to state its theorem against it.

## What remains trusted

The three definitions and the lexical grammar beneath them, the decoding of the
file's bytes into characters, Lean, and each project's link between noesis's
terms and its own. The first is the one to keep small. The grammar is compared
with ethos's lexer by test, and the lexer is proved to follow it.

## What could sink it

- **Few proofs match their problem file.** Checkers compare assumptions with
  assertions syntactically, and cvc5 may print an assumption in another form than
  the input's. Measure this on real proofs before goal 2. If it is rare for them to
  match, the theorem covers little until cvc5 or the comparison changes.
- **The generic statement is too weak, or too awkward to use.** Kairos has to turn
  "every interpretation" into logos's model. If it cannot do that cheaply on goal
  1's fragment, stop and write down why.

## Delivery and home

**It will deliver** a Lake library on logos's Lean version, with no dependency on
logos, kairos or Mathlib, and a command, `noesis`, which prints a file's tokens
and terms today and is to write the explicit form. It has
no users today. The first is meant to be kairos, if kairos's maintainer agrees.

**Publishing stance:** not yet. The lexer is proved, and so is a first problem
reader; no proof reader is.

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
