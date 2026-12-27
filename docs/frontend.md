# Noesis: definitions of SMT-LIB problems, Eunoia proofs and Eunoia signatures

This document sets out the definitions Noesis gives in Lean, the types and key
methods they share, what has to be trusted, and the parsers each definition is
meant to be instantiated with. Its model is Logos's write-up of its SMT-LIB
semantics, specification and checker
([`smt-model-definitions.pdf`](https://github.com/cvc5/logos/blob/main/docs/smt-model-definitions.pdf)).
The [specification](spec.md) states the target scope and measures coverage.

## 1. Introduction

A solver reports that a problem has a model or has none. A proof checker
reports that certain assumptions cannot all hold. Their soundness theorems
usually speak about parsed terms. Noesis defines what the files mean and
checks that those terms agree with the text.

There are three definitions. They share a lexical grammar. Each has a
concrete grammar for the shapes of expressions and commands (§3.1).

- **(A) SMT-LIB problems.** Whether a sorted assignment can satisfy the
  assertions of a problem file. A structure supplies values, sorts and operators. This can
  come from a model of a signature such as cvc5's `Cpc.eo` or be given
  directly, as in the Boolean and integer reference checker.
- **(B) Eunoia proofs.** When the assumptions of a proof are refuted: the
  proof means something, and no interpretation of its declared constants makes
  every assumption true. The definition holds for any signature.
- **(C) Eunoia signatures.** The scope a signature file leaves: what each name
  stands for, how applications of it are desugared, the types of constants, and
  the programs and native operators that evaluation runs. It also gives the term
  that each expression of a signature or a proof stands for.

The concrete grammars produce trees before any name is looked up. (A)
interprets these trees directly. (C) builds Eunoia terms that (B) uses.
A signature model can give values to both (A) and (B). The generic problem
and proof readers each return a `Query`. The refutation paths use
`Model.RefutedTerms`. For a satisfiable problem we recover an assignment
from the solver's model.

```
                  text ── Lexer.Reads ──► List Sexp
                                             │
           ┌─────────────────────────┬───────┴───────────────────┐
     (A) SMT-LIB              (C) Signature                 (B) Proof
  SmtLib.Syntax.problem   Eunoia.Syntax.signature     Eunoia.Syntax.proof
      List Command            List Declaration            List Command
           │                         │                           │
    meaning, denote            elabDeclarations              elaborateIn
           │                         │                           │
    Reading, given a                 Scope ── supplies names ──► Query
    structure and values                                         │
    SatisfiableText or                                   RefutedText
    UnsatisfiableText
```

### 1.1 What the definitions leave open, and where they depart from the languages

**The generic definitions take a structure or model.** The model fixes the
values, sorts and interpretation of the operators. Claims about SMT-LIB
depend on how accurately the structure represents the intended language.
For [Telos](spec.md#telos-solving) and [Kairos reference checking](spec.md#kairos-reference-checking),
[`SmtLib.BoolInt.smt`](../Noesis/SmtLib/BoolInt.lean) fixes the values to
Booleans and mathematical integers and defines each operator directly.
[`LogosTheories.smt`](../probes/logos/Theories.lean) covers
[more theories](spec.md#theories-through-logos) with Logos's definitions.

**SMT-LIB's n-ary operators are a parameter.** In the structure of a signature
(`SmtLib.Structure.ofSignature`), the signature gives sorts, declared functions
and their application. What an operator applied to all of its arguments at once
means is SMT-LIB's own, and the structure takes it as `op`. A signature nests
`(or a b c)` as its declaration says, `(or a (or b (or c false)))` in CPC. That
this has the value of SMT-LIB's `or` is a fact about the model, and the
`Problem.Link` that relates the two readings states it (§6.1).

**The two languages bind names differently, on purpose.** SMT-LIB scopes names
lexically and nothing is substituted. A `let` binding is worked out where its
name is used, as a `define-fun` with no parameters is. Eunoia does not scope
variables: a variable is a name and a type, and a `define` captures the
variables of its arguments. cvc5's proofs rely on the capture. The
[specification](spec.md#binding-where-the-languages-differ) gives the probes,
and [`Capture.lean`](../Noesis/Proof/Capture.lean) proves that one text is a refuted
proof and a satisfiable problem.

**Text that means nothing is never refuted.** A term may have no value, for
instance an operator applied outside its sort. `SmtLib.Unsatisfiable` and
`Model.RefutedTerms` require every assertion or assumption to have a value under
every interpretation that gives each declared symbol a value of its sort, and
every declared sort to denote one.

**The sorts of a `define-fun` are the reader's to check.** The definition reads the
arguments and the result at the sorts declared, so that a numeral can be a real. It
does not say that they have those sorts. A reader must refuse a definition that
is not well sorted, even if nothing uses it.

**Only the commands that bear on the verdict have a meaning.** A problem's
meaning ends at its first `check-sat`. A `define-fun` is a definition, where
ethos's reference reader makes it an assertion. The grammar checks `step`,
`assume-push` and `step-pop`. They contribute no top-level assumptions.
The proof checker decides whether the inferences are valid.

**One lexical grammar.** All three files are read with ethos's grammar, with two
differences. `:` continues a symbol in a signature and not in a proof or a problem.
And a problem has no reading where tools divide the text differently: where two tokens
without quotes touch, as in `12a`, or where a comment has a carriage return before the
end of its line. SMT-LIB's own grammar is narrower, with no
rationals and no numerals with a leading zero. The SMT-LIB definition gives such
atoms no meaning, so the difference reaches no theorem.

## 2. Overview of the core definitions

### 2.1 Types

| type | what it is | file |
| --- | --- | --- |
| `Sexp` | an atom, kept as written, or a list of s-expressions | [`Sexp.lean`](../Noesis/Sexp.lean) |
| `Lexer.Lexicon` | which file it is: whether `:` continues a symbol, and whether a text that tools divide differently has a reading | [`Lexer.lean`](../Noesis/Lexer.lean) |
| `SmtLib.Syntax.SortExpr`, `Expr`, `Command` | SMT-LIB sorts, expressions and commands before interpretation | [`SmtLib/Syntax.lean`](../Noesis/SmtLib/Syntax.lean) |
| `Eunoia.Syntax.Expr`, `Declaration`, `Command` | Eunoia expressions, signature declarations and proof commands before elaboration | [`Eunoia/Syntax.lean`](../Noesis/Eunoia/Syntax.lean) |
| `Eunoia.Term` | a Eunoia term or type: a constant, a variable (a name and a type), a parameter of a `define`, a curried application, or a literal | [`Eunoia.lean`](../Noesis/Eunoia.lean) |
| `Eunoia.Scope` | an elaborated signature: what each name stands for, the types of constants, literal types, programs and native operators | [`Eunoia.lean`](../Noesis/Eunoia.lean) |
| `Eunoia.Query` | declared constants with their types, and the Boolean terms asked to hold together: a problem's assertions or a proof's assumptions | [`Eunoia.lean`](../Noesis/Eunoia.lean) |
| `Model` | a model of a signature: values, sorts, the value of each constant and literal, application of a function value to one argument, and which binders are quantifiers | [`Model.lean`](../Noesis/Model.lean) |
| `SmtLib.Structure` | what SMT-LIB's text semantics needs: values, sorts, the sort a sort expression denotes, numerals, operators applied to all of their arguments at once, and declared functions | [`SmtLib.lean`](../Noesis/SmtLib.lean) |

### 2.2 Key methods

The line counts are the source lines a definition depends on, comments inside
declarations included, as [`probes/trust/Measure.lean`](../probes/trust/Measure.lean)
measures them (§10). The footprints overlap: each counts everything it depends
on.

**Text and concrete grammars (539 lines).**

- `Lexer.Reads : Lexicon → List Char → List Sexp → Prop` relates characters to s-expressions.
- `SmtLib.Syntax.problem`, `Eunoia.Syntax.signature` and `Eunoia.Syntax.proof`
  recognize the productions in §3.1.

**(C) Eunoia signatures (926 lines).**

- `Eunoia.elabSignature : Scope → List Sexp → Option Scope`. The scope a
  signature's commands leave, read from an initial scope.
- `Eunoia.readTerm : Scope → Sexp → Option Term`. The term an expression stands
  for, after sugar and `define`s are expanded.
- `Eunoia.Scope.typeOf : Scope → Term → Option (Option Term)`. The type ethos
  gives a term: `some (some T)`, `some none` for no type, or `none` where the
  fragment does not say.
- `Eunoia.Scope.eval : Scope → Nat → Term → Option Term`. Evaluation with
  programs and native operators, given fuel.

**Models of a signature (251 lines).**

- `Model.value : (M : Model) → Scope → (String → Option M.Val) → M.Assignment → Term → Option M.Val`.
  The value of a term, given values for the declared constants and the variables.
- `Model.RefutedTerms : (M : Model) → Scope → List (String × Term) → List Term → Prop`.
  The terms mean something, and no sorted interpretation of the constants makes
  them all true.

**(B) Eunoia proofs (1,009 lines).**

- `Proof.elaborate : Scope → List Sexp → Option Query`. A proof's declarations
  and assumptions, as terms.
- `Proof.Refuted : Model → Scope → List Sexp → Prop`. The proof's assumptions
  are refuted.
- `Proof.RefutedText : Model → Scope → String → Prop`. The same, of standalone
  proof text.

**(A) SMT-LIB problems (827 lines over any structure, 1,492 over a signature).**

- `SmtLib.denote : (S : Structure) → Env S → Syntax.Expr → Option S.Val`. The value of
  a concrete expression in an environment.
- `SmtLib.problemMeaning : (S : Structure) → (String → S.Val) → Env S → List Sexp → Option (Reading S)`.
  What a problem file says under one interpretation of its declared symbols.
- `SmtLib.SatisfiableText : Structure → String → Prop`. The text has a
  reading with a sorted assignment satisfying all assertions.
- `SmtLib.Unsatisfiable : Structure → List Sexp → Prop`. The file means
  something, and no sorted interpretation makes every assertion true.
- `SmtLib.Structure.ofSignature : (M : Model) → Scope → (String → Option (List M.Val → Option M.Val)) → Structure`.
  The SMT-LIB structure of a model of a signature, given SMT-LIB's operators.

### 2.3 The statements a checker's `correct` should mean

Write `Σ` for the scope `elabSignature Scope.builtin sigCmds` gives a signature
file, `M` for a model of it, and `op` for SMT-LIB's operators in `M`.

- **(A)** With the problem, the claim is
  `SmtLib.UnsatisfiableText (SmtLib.Structure.ofSignature M Σ op) text`.
- **(B)** With a standalone proof, the claim is `Proof.RefutedText M Σ text`.
- **(C)** For the signature-based readings, `Σ` supplies the names and
  declarations used in elaboration.

The [Kairos reference theorem](../probes/kairos/Reference.lean) specializes
(A) to `SmtLib.UnsatisfiableText SmtLib.BoolInt.smt problem`. Its only
premise is `checkReference sig problem proof = .ok ()`. The scope and CPC
proof occur only in the check. A successful check establishes the same
claim about the problem for any choice of scope.

The [Telos integration](../probes/telos/TelosSolver.lean) specializes
(A) to the same claim for `unsat` and to
`SmtLib.SatisfiableText SmtLib.BoolInt.smt text` for `sat`. Each follows from the corresponding
answer of `Noesis.TelosSolver.solve`, for all solver options.

## 3. Text

```lean
inductive Sexp where
  | atom : String → Sexp
  | expr : List Sexp → Sexp

structure Lexicon where
  colonInSymbols : Bool       -- true for a signature, false for a proof or problem
  strict : Bool               -- true for a problem, false for a signature or proof

def Reads (L : Lexicon) (cs : List Char) (xs : List Sexp) : Prop :=
  PlainAll xs ∧ Lexes L cs (tokensOfAll xs)

theorem readChars_iff : readChars L cs = some xs ↔ Reads L cs xs
```

`Lexes` is ethos's lexical grammar as an inductive relation between characters
and tokens: a token is as long as it can be, and whitespace and comments
separate tokens. An atom is kept as written, bars included. Whether `|x|` and
`x` are one symbol is a question each language answers. `readChars` is the
executable lexer and bracket matcher. `readChars_iff` proves that it returns
exactly the readings the grammar allows, and `Reads.unique` that a text has at
most one. UTF-8 decoding into `String` is Lean's.

### 3.1 Concrete grammars

Start at the BNF blocks in [SMT-LIB](../Noesis/SmtLib/Syntax.lean) and
[Eunoia](../Noesis/Eunoia/Syntax.lean). Parentheses are literal. A suffix
`+` means one or more, `*` means zero or more, and `?` or brackets mean
optional. **The Lean equations are the specification.** The BNF comments
summarize them for comparison with the language references. Each module
imports only [`Sexp`](../Noesis/Sexp.lean) from Noesis.

| Input | Grammar on `List Sexp` | Reader on `String` | Consumer of the parsed trees |
| --- | --- | --- | --- |
| SMT-LIB problem | `SmtLib.Syntax.problem` | `SmtLib.Syntax.readProblem` | `SmtLib.meaning` |
| Flattened signature | `Eunoia.Syntax.signature` | `Eunoia.Syntax.readSignature` | `Eunoia.elabDeclarations` |
| Proof | `Eunoia.Syntax.proof` | `Eunoia.Syntax.readProof` | `Proof.elaborateIn` |

For example, follow `(assert (let ((x 0)) (= x 0))) (check-sat)`.
`Lexer.Reads` fixes tokens and parentheses. `Syntax.problem` finds the
first query. `command` requires a single argument to `assert`. `term`
requires at least one `(symbol term)` binding and produces a `letE` tree.
Only `denote` gives `x` a value and asks the structure what `=` means.
With `(let () false)`, parsing fails before any model is consulted. The
tree constructors alone cannot enforce the grammar because they use ordinary
lists and strings. Look at the equations that build the trees as well.

In a proof, `(step s :rule r :premises (p))` retains the label, rule and
premise even if `r` is unknown. `(step)` fails the grammar. In
`(forall ((x T)) body)`, the group `((x T))` becomes a `compound` expression.
The declaration of `forall` determines whether it binds variables. That
decision belongs to `elabTerm` and needs the scope.

The [syntax readers](../Noesis/Proof/SyntaxReader.lean) compose these equations
with the verified lexer. The [examples](../Noesis/Proof/SyntaxExamples.lean)
check shape, rejection and the distinction between syntax and elaboration.
The agreement theorems use the same equations as the specification. Matching
those equations to SMT-LIB or the Ethos manual remains a review obligation.

## 4. (C) Eunoia signatures

```lean
inductive Term where
  | const (name : String)
  | var (name : String) (type : Term)   -- a variable is its name and its type
  | param (i : Nat)                     -- the i-th parameter, inside a define or a program
  | app (f a : Term)                    -- (f a b) is ((f a) b)
  | numeral (n : Int)
  | rational (num : Int) (den : Nat)    -- in lowest terms
  | binary (bits : List Bool)
  | string (s : String)

inductive Attr where
  | rightAssocNil (nil : Term) | leftAssocNil (nil : Term) | rightAssoc | leftAssoc
  | chainable (combiner : String) | pairwise (combiner : String)
  | argList (cons : String) | binder (cons : String)

inductive Entry where
  | const (attr : Option Attr)
  | overloaded (decls : List (String × Entry))  -- the most recent declaration first
  | macro (arity : Nat) (body : Term)           -- a define
  | term (t : Term)                             -- a bound variable, or a parameter
  | outside                                     -- declared in a form the fragment does not read

structure Scope where
  find : String → Option Entry
  literals : List String                -- literal categories with a declare-consts
  inProof : Bool                        -- a proof cannot name an eo:: operator
  types : String → Option Term
  literalTypes : String → Option Term
  programs : String → Option Program
  nativeOperator : String → Option NativeOperator
  programCount : Nat

def elabTerm (Γ : Scope) : Syntax.Expr → Option Term
def elabDeclarations (Γ : Scope) : List Syntax.Declaration → Option Scope
def readTerm (Γ : Scope) (s : Sexp) := (Syntax.term s).bind (elabTerm Γ)
def elabSignature (Γ : Scope) (xs : List Sexp) :=
  (Syntax.signature xs).bind (elabDeclarations Γ)
def Scope.typeOf (Γ : Scope) : Term → Option (Option Term)
def Scope.eval (Γ : Scope) : Nat → Term → Option Term
```

Like Logos, Noesis does not separate terms from types: one `Term` holds both.
Unlike Logos's `Term`, it is not generated from a signature. A constant is its
name, so one `Term` serves every signature.

**The definition builds a term,** because the Eunoia manual defines terms by
building them. `readTerm` expands sugar and `define`s. An application of a
constant is nested, chained or listed as its attribute says. A binder's variable
list is built with the constructor its `:binder` names. A `define` is expanded
where it is used, and its body's free symbols are read where it is written.

**Types and evaluation decide the term in two places, and only there.** A name
declared more than once stands for its most recent declaration whose
application has a type (`chooseOverload`, after ethos's `getOverloadInternal`).
A nil terminator that mentions a parameter is inferred from the first argument's
type and evaluated (`nilFor`, after ethos's `evaluateNil`). `typeOf` and `eval`
follow ethos's `TypeChecker`.

**Programs come from the signature, and native operators from the initial
scope.** `elabSignature` reads each `program`'s ordered cases. Evaluation runs
the first case that matches on ground arguments that are not stuck. A program
may call only programs declared before it, so `Scope.fuel`, one more than the
number of programs, is always enough. `NativeOperator` gives an arity and a
reduction. [`Eunoia/Ethos.lean`](../Noesis/Eunoia/Ethos.lean) defines
`Scope.builtin`, the initial scope with ethos's `eo::requires`, `eo::to_bin`,
`eo::not`, `eo::len`, `eo::neg`, `eo::add`, `eo::mul` and `eo::gt`.

**The grammar and elaborator can refuse different inputs.** A command outside
the grammar fails the whole signature read. A recognized declaration can bind
its name as `outside` when the elaborator lacks a feature it uses. For example,
the grammar recognizes `(as seq.empty T)` but `elabTerm` cannot elaborate it.
The [specification](spec.md#eunoia-signatures) lists the fragment.

## 5. Models of a signature

```lean
structure Model where
  Val : Type
  Ty : Type
  sort : Term → Option Ty               -- the sort a type term denotes
  inSort : Ty → Val → Prop
  bool : Prop → Val                     -- classical in a real model
  const : String → Option Val           -- the value of a constant of the signature
  numeral : Int → Option Val
  rational : Int → Nat → Option Val
  binary : List Bool → Option Val
  string : String → Option Val
  apply : Val → Val → Option Val        -- one argument at a time
  quantifier : String → Option Bool     -- some true for forall, some false for exists

def Model.value (sig : Scope) (I : String → Option M.Val) : M.Assignment → Term → Option M.Val
  | σ, .var x ty => σ x ty
  | _, .const c => M.constValue I c
  | σ, .app (.app (.const q) vars) body =>
    match M.quantifier q, binderShape sig q with
    | some universal, some (cons, nil) => do
      let xs ← binderList cons nil vars
      M.quantify universal (fun σ' => Model.value sig I σ' body) σ xs
    | _, _ => …                         -- an ordinary application of q
  | σ, .app f a => do M.apply (← Model.value sig I σ f) (← Model.value sig I σ a)
  …

def Model.SatisfiableTerms (sig : Scope) (consts : List (String × Term)) (terms : List Term) : Prop :=
  ∃ J, M.Sorted consts J ∧ ∀ t ∈ terms, M.value sig (M.interp consts J) .empty t = some M.true

def Model.RefutedTerms (sig : Scope) (consts : List (String × Term)) (terms : List Term) : Prop :=
  (∀ c ∈ consts, (M.sort c.2).isSome) ∧
  (∀ J, M.Sorted consts J → ∀ t ∈ terms, (M.value sig (M.interp consts J) .empty t).isSome) ∧
  ¬ M.SatisfiableTerms sig consts terms
```

`Model` plays the part of Logos's `SmtModel` together with its translation
`eo_to_smt`, but abstractly: the model decides what each constant means.
`Model.value` decides only how a term's value is put together from the values
of its parts. A quantifier gives each variable of its list every value of the
variable's sort. That is the only binding: which variable a symbol meant was
settled when the term was built. Whether a binder is a quantifier is the
model's. How it writes its variable list is the signature's (`binderShape`).

`RefutedTerms` is what both definitions come down to. (B) asks it of the terms a
proof elaborates to. The problem reader's theorem says that (A) holds exactly
when it holds of the terms a problem is read into (§8).

## 6. (A) SMT-LIB problems

```lean
structure Structure where
  Val : Type
  Ty : Type
  sort : Syntax.SortExpr → Option Ty             -- the sort a sort expression denotes
  inSort : Ty → Val → Prop
  bool : Prop → Val
  numeral : Nat → Option Val
  op : String → Option (List Val → Option Val)    -- applied to all arguments at once
  apply : Val → List Val → Option Val             -- a declared function
  -- With defaults, for a logic that has them:
  literal : Literal → Option Val                  -- a decimal, a bit-vector or a string
  indexed : String → List String → Option (List Val → Option Val)  -- `(_ extract 7 0)`
  qualified : String → Ty → Option (List Val → Option Val)         -- `(as seq.empty S)`
  cast : Ty → Val → Val                           -- a value where the sort is declared
  datatypeOp : Ty → DatatypeOp → List Val → Option Val             -- constructors and so on
  instanceOp : List Ty → DatatypeOp → List Val → Option Val        -- given a datatype's instances
  requires : Prop → Bool                          -- must a quantifier's body have a value?
  isFunction : List Ty → Ty → Val → Prop          -- the values of a function sort

inductive Entry where
  | val (v : M.Val)
  | fn (arity : Nat) (f : List M.Val → Option M.Val)
  -- In `(as c S)`, the sort can say which datatype a constructor `c` is of.
  | constructor (arity : Nat) (f : List M.Val → Option M.Val)

def Env := String → Option (Entry M)

def denote : Env M → Syntax.Expr → Option M.Val
def meaning (I : String → M.Val) : Env M → List Syntax.Command → Option (Reading M)
def problemMeaning (I : String → M.Val) (ρ : Env M) (problem : List Sexp)
    (instances : List Syntax.Instance := []) :=
  ((Syntax.problem problem).bind (Syntax.resolve · instances)).bind (meaning M I ρ)

def Satisfiable (problem : List Sexp) (instances : List Syntax.Instance := []) : Prop :=
  ∃ I r, problemMeaning M I .empty problem instances = some r ∧ r.sorted ∧
    ∀ v ∈ r.assertions, v = some M.true

def Unsatisfiable (problem : List Sexp) (instances : List Syntax.Instance := []) : Prop :=
  (∀ I, ∃ r, problemMeaning M I .empty problem instances = some r ∧
    (r.sorted → ∀ v ∈ r.assertions, v.isSome)) ∧
  ¬ Satisfiable M problem instances

def SatisfiableText (text : String) : Prop :=
  ∃ xs, Lexer.Reads .proof text.toList xs ∧ Satisfiable M xs

def UnsatisfiableText (text : String) : Prop :=
  ∃ xs, Lexer.Reads .proof text.toList xs ∧ Unsatisfiable M xs

abbrev Structure.ofSignature (M : Model) (sig : Scope)
    (op : String → Option (List M.Val → Option M.Val)) : Structure where
  Val := M.Val
  Ty := M.Ty
  sort s := (sig.readSort s.toSexp).bind M.sort
  inSort := M.inSort
  bool := M.bool
  numeral n := M.numeral n
  op := op
  apply := M.applyAllV
```

**The meaning is defined on the parsed trees.** `denote` looks each name up in an
environment and substitutes nothing, so nothing can capture. A quantifier binds
a name to each value of its sort. A `let` is parallel: its bindings are read in
the outer environment, and each is worked out where its name is used. A
`define-fun` names a function of its arguments, read where it is written, and a
`define-const` is read as one with no parameters.
`Syntax.problem` stops at the first `check-sat`. The remaining text must
still form s-expressions. The cvc5 reader checks the entire script.
`meaning` interprets declarations, definitions and assertions. It ignores
metadata after the grammar checks its shape. A name is declared at most once.

**The logic says what a numeral is.** `Syntax.resolve` first reads the numerals, then
expands the sorts. In a logic with reals and no integers, such as `QF_LRA`, SMT-LIB writes
the real 1 as `1`, so `Syntax.readNumerals` puts `1.0` for `1` there, except in the index
of an operator. Such a logic has `LRA`, `NRA` or `RDL` in its name, and not `IRDL`, which is
cvc5's rule. In every other logic, and before any `set-logic`, `1` is an integer.

**Sort declarations are expanded next.** `Syntax.expandSorts` replaces each sort
that `define-sort` names, and gives each one that `declare-sort` or
`declare-datatypes` brings its own `SortExpr`. A datatype's sort contains its whole
block, so the structure decides what its values are. The declaration brings the
constructors, selectors, testers `(_ is c)` and updaters `(_ update s)` into scope,
as `datatypeOp` gives them. A constructor name can be used only once.

**Sorts that take sorts need their instances listed.** `(List Int)` becomes a datatype of
its own, with a number. `expandSorts` checks a list of such `Instance`s against
the declarations: each one's fields are those declared, with its arguments for the
parameters. It does not find the list, because solvers number and order instances
in their own ways. The results over Boolean and integer terms leave it empty. The
[results for more theories](spec.md#theories-through-logos) say that some list fits.
`instanceOp` uses the only instance that suits the sorts of the arguments. A
constructor whose fields do not determine every parameter has no value without `as`.

**The signature supplies the symbols and their sorts.** In the structure of a
signature, a sort expression such as `Int` or `(Array Int Int)` denotes the sort
of the type term the signature reads it as. `SortExpr.toSexp` passes the
written sort to `Scope.readSort`, which uses Eunoia's proof reading.
A declared function of sort `(-> S1 … Sn S)` is applied one
argument at a time, as the signature applies it. Values, sorts and Booleans are
the model's. So (A) depends on (C) for sort expressions, and on the model for
values.

**`op` is SMT-LIB's own.** SMT-LIB defines `(or a b c)` from its theory
declaration of `or`. A signature nests it its own way, with a nil terminator
that Eunoia does not require to be an identity. So the meaning of an operator
applied to all of its arguments at once stays a parameter of the structure.

### 6.1 The link to a signature's terms

```lean
structure Link (N : Model) (sig : Scope) where
  op : String → Option (List N.Val → Option N.Val)
  nonempty : ∀ ty S, N.sort ty = some S → ∃ v, N.inSort S v
  arrow_sort : ∀ a b, (N.sort (app2 "->" a b)).isSome ↔ (N.sort a).isSome ∧ (N.sort b).isSome
  arrow_inSort : …                      -- a value of (-> A B) is a function from A to B
  forall_eq : (binderShape sig "forall").isSome → N.quantifier "forall" = some true
  exists_eq : (binderShape sig "exists").isSome → N.quantifier "exists" = some false
  op_eq : ∀ x c attr vs, sigHead sig x = some (c, attr) → sugarOk sig attr vs.length →
    (op x).bind (· vs) = sugarValue N sig c attr vs

abbrev Link.smt (L : Link N sig) : SmtLib.Structure := SmtLib.Structure.ofSignature N sig L.op
```

A `Link` collects the model hypotheses of the generic problem reader's
theorem. The field `op_eq` states that an operator applied to values at
once has the value of the term the signature's sugar builds from them.
For CPC's `or`, this says that `or` is
associative with `false` as its identity. The remaining fields say that the
model gives sorts and function sorts their usual meaning, and its quantifiers
theirs.

### 6.2 Boolean and integer reference checking

The [Logos model shared by Kairos and Telos](../probes/logos/LogosBridge.lean) uses helper values
for partially applied operators. For example, `.unary (fun _ => .Boolean true)`
maps every Boolean to a Boolean. The reverse implication of `arrow_inSort`
would therefore put it in the function sort from Bool to Bool. Yet
`sortedValue` admits only wrapped Logos values of the form `.smt v`.
The generic `Link` would impose this impossible obligation even for a script
that declares only constants.

For the restricted reader, [`Cvc5.Reference.Embedding`](../Noesis/Proof/BoolInt.lean)
asks how to represent a Boolean or integer, how truth and sorts are preserved,
and how the [primitive operations](../Noesis/Proof/BoolIntOps.lean) evaluate.
[The shared bridge proves these properties](../probes/logos/LogosBridge.lean)
for the supplied scope after checking that declared names leave the
operators available. Given any satisfying assignment to the source constants,
the proof encodes it in a well-formed Logos model and obtains the same
Boolean values for the lowered assertions. This direction alone carries
a refutation back to the source. The [reader](../Noesis/Proof/BoolInt.lean)
excludes functions with arguments because the source structure contains
no function values.

**Recovering a model for `sat` goes the other way.** The reader proves
that declared names are distinct and every declaration has a ground type.
Given Telos's satisfying Logos model, `LogosBridge.satisfiableText_of_agreement`
reads the Boolean or integer stored under each matched key. Distinct names
let us assemble those values into a single assignment. The proof checks the
sort of each value, even if no assertion mentions its name. The same
comparison of assertions then shows that every source assertion is true.
See [Telos solving](spec.md#telos-solving) for the checks and theorem statements.

## 7. (B) Eunoia proofs

```lean
structure Query where
  consts : List (String × Term)
  formulas : List Term

def Proof.step (Γ : Scope) : Eunoia.Syntax.Command → Option (Scope × Step)
def Proof.elaborate (sig : Scope) (proof : List Sexp) : Option Query :=
  (Syntax.proof proof).bind (elaborateIn { sig with inProof := true })

def Proof.Refuted (sig : Scope) (proof : List Sexp) : Prop :=
  ∃ p, elaborate sig proof = some p ∧ M.RefutedTerms sig p.consts p.formulas

def Proof.RefutedText (sig : Scope) (text : String) : Prop :=
  ∃ xs cmds, Lexer.Reads .proof text.toList xs ∧ Syntax.proof xs = some cmds ∧
    Syntax.standalone cmds = true ∧ Refuted M sig xs
```

A proof is a Eunoia file over a signature. `Proof.step` reads one command with
the signature's scope and the proof's earlier declarations in scope:
`declare-const` declares a constant, `define` makes a macro, and `assume`
contributes the term its formula stands for. `step`, `assume-push`, `step-pop`,
`include` and `reference` contribute nothing. A proof has no `let` and cannot
name an `eo::` operator. A binder gets its variable-list shape from the
signature's `:binder`, so nothing in (B) is particular to CPC.

`Proof.readText` is the all-or-nothing reader. It parses every command,
refuses any `include` or `reference`, and elaborates the assumptions and
declarations. `Proof.readText_iff` proves
it returns exactly what the grammar and `elaborate` give. `Proof.refutedText_iff`
reduces `RefutedText` to `RefutedTerms` of the terms the reader returns, which
is what a checker proves about the terms it checked.

## 8. Relating the definitions

The theorems below relate readers to the definitions. Each is checked by Lean.
The reader and refutation theorems that the trust probe audits use only Lean's
standard axioms: `propext`, `Classical.choice` and `Quot.sound`.

| theorem | file | what it says |
| --- | --- | --- |
| `Lexer.readChars_iff` | [`Proof/Lexer.lean`](../Noesis/Proof/Lexer.lean) | the lexer returns exactly the grammar's reading |
| `SmtLib.Syntax.readProblem_iff`, `Eunoia.Syntax.readSignature_iff`, `Eunoia.Syntax.readProof_iff` | [`Proof/SyntaxReader.lean`](../Noesis/Proof/SyntaxReader.lean) | each text reader succeeds exactly when the lexical and concrete grammars give that tree |
| `Eunoia.readSignatureText_iff` | [`Proof/SyntaxReader.lean`](../Noesis/Proof/SyntaxReader.lean) | a signature text read gives exactly the scope specified by `Lexer.Reads` and `elabSignature` |
| `Problem.readText_iff`, `Problem.unsatisfiableText_iff` | [`ProblemAgrees.lean`](../Noesis/Proof/ProblemAgrees.lean) | given a successful read and a `Link`, the first query in the text is unsatisfiable exactly when the returned terms are refuted |
| `Proof.readText_iff`, `Proof.refutedText_iff` | [`Proof/ProofReader.lean`](../Noesis/Proof/ProofReader.lean) | the standalone proof reader is the definition, and refutation of the text is refutation of its terms |
| `Problem.readProblem_agrees`, `Problem.unsatisfiable_iff` | [`ProblemAgrees.lean`](../Noesis/Proof/ProblemAgrees.lean) | given a `Link`, each assertion the problem reader reads has the value `SmtLib.denote` gives it in `L.smt`, and the problem is `Unsatisfiable` exactly when its `Query` is refuted |
| `Problem.unsatisfiable_of_refuted_assumptions` | [`ProblemAgrees.lean`](../Noesis/Proof/ProblemAgrees.lean) | refuting proof assumptions that are among the problem's assertions refutes the problem |
| `Cvc5.readExpr_sound`, `Cvc5.lowerReadExpr_sound` | [`Cvc5Agrees.lean`](../Noesis/Proof/Cvc5Agrees.lean) | cvc5's typed tree, and its CPC lowering, have the value `SmtLib.denote` gives the expression, in the signature's structure with cvc5's arity rules as `op` |
| `Cvc5.Reference.readText_typed`, `Cvc5.Reference.readText_agrees` | [`BoolInt.lean`](../Noesis/Proof/BoolInt.lean) | the restricted reader agrees with the full typed read and gives every assertion its source Boolean value under sorted assignments |
| `Cvc5.Reference.unsatisfiableText_of_refuted` | [`BoolInt.lean`](../Noesis/Proof/BoolInt.lean) | given an embedding and successful read and lowering, refutation of the lowered terms implies unsatisfiability of the original problem |
| `Cvc5.Reference.ground_of_lower`, `Cvc5.Reference.satisfiableText_of_model` | [`BoolInt.lean`](../Noesis/Proof/BoolInt.lean) | names are distinct and declarations are ground, and a correctly typed satisfying assignment of the lowered terms gives a model of the text |
| `TelosSolver.solve_sat_correct`, `TelosSolver.solve_unsat_correct` | [`TelosSolver.lean`](../probes/telos/TelosSolver.lean) | both definite solver answers hold for the original problem in `BoolInt.smt` |
| `TelosSolver.solve_assertions_ok` | [`TelosSolver.lean`](../probes/telos/TelosSolver.lean) | every successful call requires a node for every assertion in the parsed Telos script, including when the answer is `unknown` |
| `TelosScript.readScript_terms`, `EremosCommands.readProblem?_terms` | [`TelosScript.lean`](../probes/telos/TelosScript.lean), [`EremosCommands.lean`](../probes/eremos/EremosCommands.lean) | for the texts that each theorem covers, the terms that Telos and Eremos solve are those that `LogosTheories.readProblem` gives. For Eremos these have no definitions |
| `KairosReference.correct_reference` | [`Reference.lean`](../probes/kairos/Reference.lean) | successful integrated reference checking implies unsatisfiability in `BoolInt.smt` |
| `Probes.*` | [`Probes.lean`](../Noesis/Proof/Probes.lean) | expected terms and refusals, including cases where Ethos can elaborate more terms |

With the problem, the parser to verify is the SMT-LIB one. A misread proof
assumption must still be one of the problem's assertions
([spec](spec.md#the-theorems-they-are-for)).

## 9. Instantiations

Each definition is meant to be instantiated with the parsers below. An
instantiation is a theorem, or failing that a differential test, that relates
what the parser returns to the definition. For a parser that returns
a signature's terms, the theorem has the shape of `Problem.unsatisfiable_iff`
or `Proof.refutedText_iff`. For a parser with its own terms, it is a
correspondence of values in corresponding models, as cvc5, Kairos and Telos have.
The Noesis entries reflect the grammar changes of 2026-12-19.

| | parser | how it reads | status in Noesis |
| --- | --- | --- | --- |
| (A) | [cvc5](https://github.com/cvc5/cvc5)'s SMT-LIB parser | built-in symbols, with its own arity rules | [`Cvc5.lean`](../Noesis/Proof/Cvc5.lean) models the quantifier-free Boolean and integer fragment of cvc5 `a307c0f79e`, with agreement and lowering theorems. [`probes/cvc5/`](../probes/cvc5/) compares it with cvc5's Term API |
| (A) | [Telos](https://github.com/ajreynol/telos) | reads terms as nodes, then checks the Boolean inputs in `Frontend.inputAssertions` | [Noesis checks agreement](spec.md#telos-solving) of the translated input nodes with an independent reading of the source before accepting either verdict. For more theories, its parser is [proved](spec.md#teloss-parser) to read the right terms in texts without definitions |
| (A) | [ethos](https://github.com/cvc5/ethos)'s `reference` reader | the problem read with the signature in scope; `define-fun` becomes an assertion | [`probes/problems/`](../probes/problems/) compares assumption membership with Noesis's readers |
| (A) | [pathos](https://github.com/daniel-larraz/pathos)'s reference reader | | none yet |
| (A) | [Kairos](https://github.com/ajreynol/kairos) with a reference | Kairos supplies its input store and Noesis reads the problem independently | [`correct_reference`](spec.md#kairos-reference-checking) uses a checked comparison with the reference assertions and the Kairos store soundness theorem |
| (A) | Noesis's `Problem.readText` | the first query read into the signature's terms, as a proof writes them | `Problem.unsatisfiableText_iff` under a `Link` and a successful read |
| (B) | ethos's proof reader | | [`probes/terms/`](../probes/terms/) compares assumption terms |
| (B) | [Logos](https://github.com/cvc5/logos)'s `Logos.Parser.parseProof`, which kairos also uses | a shared parser with a configuration generated from the calculus; Logos lists it as unverified | [`probes/kairos/Assumptions.lean`](../probes/kairos/Assumptions.lean) compares Noesis's assumptions with Logos's. [`probes/kairos/Standalone.lean`](../probes/kairos/Standalone.lean) composes Kairos's soundness with `Proof.refutedText_iff` for the first fragment |
| (B) | pathos's proof reader | tested rather than verified, per [kanon's glossary](https://github.com/ajreynol/kanon/blob/main/docs/glossary.md#pathos) | none yet |
| (B) | Noesis's `Proof.readText` | | proved: `Proof.readText_iff` |
| (C) | ethos's signature reader | | [`Probes.lean`](../Noesis/Proof/Probes.lean) checks individual examples. [`probes/lexer/`](../probes/lexer/) compares the grammar with ethos's lexer. `noesis signature` reads CPC's flattened signature whole |

For (B), kairos reads proofs with Logos's parser, so kairos and Logos are one
instantiation.

## 10. What has to be trusted

For the [Telos and Kairos problem examples](spec.md#why-the-input-text-matters),
start at [`SatisfiableText` and `UnsatisfiableText`](../Noesis/SmtLib.lean#L456).
Follow [`Lexer.Reads`](../Noesis/Lexer.lean) for the characters,
[`Syntax.problem`](../Noesis/SmtLib/Syntax.lean) for the first query and
[`BoolInt.smt`](../Noesis/SmtLib/BoolInt.lean) for the meanings of the
operators. The two conclusions together depend on **995 local source lines**.
The table below explains what that count covers.

**To review the claim about a file**, start with `Lexer.Reads`, the concrete
grammar (§3.1), and the definition of meaning for that language. The
executable `Syntax` equations are trusted. If a production is wrong, agreement
with that production can still be proved. Review the supported fragment,
the signature and the interpretation of its operators against the intended
language and checker.

**To review the proof**, check the statement, its hypotheses and the axioms
it uses. Lean checks the agreement proofs for the readers in
[`Noesis/Proof/`](../Noesis/Proof/). The module [`Noesis/Proof.lean`](../Noesis/Proof.lean)
defines proof meaning and belongs to the specification. The diagnostic CLI
in [`Noesis/Tool/`](../Noesis/Tool/) can skip rejected commands and supplies
no verdict.

Reproduce the counts with [the trust probe](../probes/trust/Measure.lean).

```sh
lake build Noesis
lake env lean probes/trust/Measure.lean
```

The probe follows declaration types and definition bodies within Noesis.
It counts each source line in Lean's recorded ranges once per row. It omits
theorem proof bodies and reports declarations without ranges separately.
It rejects dependencies from either concrete grammar into any other Noesis
module except `Sexp`, and from the specification into `Noesis.Proof.*` or
`Noesis.Tool`. For both Boolean and integer conclusions the only permitted local
dependencies are `Noesis.Sexp`, `Noesis.Lexer` and the `Noesis.SmtLib` modules.
The axiom audit follows proof bodies separately. It checks 17 local theorems
and fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`.
The [Kairos tests](../probes/kairos/ReferenceTests.lean) and
[Telos tests](../probes/telos/SolverTests.lean) enforce the same limit on
the three end-to-end soundness theorems and `solve_assertions_ok`, including
their external proof dependencies.

| part | root | source lines |
| --- | --- | ---: |
| lexical grammar | `Lexer.Reads` | 107 |
| (A) concrete grammar | `SmtLib.Syntax.problem` | 259 |
| (B) concrete grammar and standalone policy | `Eunoia.Syntax.proof`, `Eunoia.Syntax.standalone` | 118 |
| (C) concrete grammar | `Eunoia.Syntax.signature` | 135 |
| all three concrete grammars | | 436 |
| lexical and concrete grammars | | 539 |
| (C) term elaboration | `Eunoia.readTerm` | 601 |
| (C) signature elaboration | `Eunoia.elabSignature` | 926 |
| refuted terms in a model | `Model.RefutedTerms` | 251 |
| (B) proof refutation over an elaborated signature | `Proof.RefutedText` | 1,009 |
| (A) over any structure | `SmtLib.Unsatisfiable` | 827 |
| (A) from text over any structure | `SmtLib.UnsatisfiableText` | 935 |
| (A) Boolean and integer `unsat` conclusion | `SmtLib.UnsatisfiableText`, `SmtLib.BoolInt.smt` | **992** |
| (A) Boolean and integer `sat` conclusion | `SmtLib.SatisfiableText`, `SmtLib.BoolInt.smt` | **982** |
| (A) both Boolean and integer conclusions | | **995** |
| (A) over a signature | `SmtLib.Unsatisfiable`, `SmtLib.Structure.ofSignature` | 1,492 |
| combined generic specification | | **2,143** |
| combined with Ethos's native operators | includes `Eunoia.Scope.builtin` | **2,227** |
| combined with Ethos and the Boolean and integer structure | | **2,284** |

**The `unsat` conclusion depends on 992 local source lines** by this
measure. These are 348 lines of SMT-LIB semantics, 478 of concrete grammar and
sort expansion, 105 of the lexer, 57 of Boolean and integer semantics and four of
s-expressions. The 57 lines are the increment over the generic 935-line claim from
text. The `sat` conclusion shares almost all of its lines with `unsat`, since
`Unsatisfiable` already depends on `Satisfiable`. The combined count of 995
excludes the success conditions, readers, solver, checker and proof bodies.
Review each success condition to see which inputs are accepted. Lean checks
the proofs connecting these conditions to the conclusions.

**The definition of SMT-LIB grew for the other theories**, from 458 lines to 995
for both conclusions. It now has sort declarations and definitions, datatypes,
instances of sorts that take sorts,
literals, and indexed and qualified operators. The Boolean and integer readers refuse
all of these. The definition still has to be reviewed as a whole, because both
sets of results use it.

**The results for [more theories](spec.md#theories-through-logos) depend on 2,751
lines.** Of these, 932 are the general definitions above, 500 are
[the structure](../probes/logos/Theories.lean) that gives each SMT-LIB name its
Logos operator, and 1,319 are Logos's own SMT semantics at `0f941182`. The probe
does not include them, because they need a Logos build. They were counted in the
same way on 2026-12-26. Telos, Kairos and Eremos all use this version of Logos.

The rows overlap. The two concrete grammar modules contribute 177 Eunoia lines
and 484 SMT-LIB lines to the combined generic count, including the lines that pass
sorts to Eunoia. The rest comprises 825 lines of Eunoia, 365 of SMT-LIB, 122 of
models, 107 of lexical definitions, 59 of proof semantics and four of
s-expressions. Sort interpretation alone pulls in Eunoia elaboration
when using `Structure.ofSignature`.

These local counts exclude Lean's kernel and standard library. The language
definitions still need review against the intended standards.
[Differential tests](spec.md#how-far-the-code-is-from-this) provide evidence
for that match. For the signature-based problem theorem the caller must
also supply the model and prove `Link`. The Telos and Kairos reference
proofs discharge the operator and model obligations in Lean. As with any
imported Lean modules, a verification run relies on the provenance of
the compiled dependencies, including published Logos proofs if used.
Applying a result to files via a CLI also relies on faithful UTF-8 decoding,
file selection and execution of the checked function by the Lean toolchain.

## 11. What is not yet unified or covered

- **SMT-LIB's operators are not yet read from Eunoia declarations.** The
  structure of a signature takes `op` as a parameter. SMT-LIB's `:left-assoc`,
  `:right-assoc`, `:chainable` and `:pairwise` are also Eunoia attributes. A
  signature of SMT-LIB's theories written in Eunoia could therefore give `op` by
  SMT-LIB's own rules. `Link.op_eq` would then relate two signatures' sugar.
- **Atoms are read twice, on purpose.** `SmtLib.symbolName` and
  `Eunoia.symbolName` differ in their reserved words and literals, as the two
  languages do.
- **Sorts and datatypes.** (A) has datatypes with parameters and declared sorts that take
  arguments, but not a `define-sort` that passes its parameters on to one. (B) gives neither `declare-sort` nor datatype
  declarations a meaning. The generic problem reader over a signature refuses
  all of them, and `define-fun`. The [Logos reader](../probes/logos/Reader.lean)
  accepts what (A) has. The [specification](spec.md#how-far-the-code-is-from-this)
  lists the gaps.
- **Proof steps.** `Eunoia.Syntax.readProof` preserves labels, rule names,
  premises, arguments and optional conclusions. Name resolution in steps and
  validation of inferences remain the proof checker's responsibility.
