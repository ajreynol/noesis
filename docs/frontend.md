# Noesis: definitions of SMT-LIB problems, Eunoia proofs and Eunoia signatures

This document sets out the definitions Noesis gives in Lean, the types and key
methods they share, what has to be trusted, and the parsers each definition is
meant to be instantiated with. Its model is Logos's write-up of its SMT-LIB
semantics, specification and checker
([`smt-model-definitions.pdf`](https://github.com/cvc5/logos/blob/main/docs/smt-model-definitions.pdf)).
The [specification](spec.md) states the target scope and measures coverage.

## 1. Introduction

A checker's `correct` is a claim about a file: a proof's assumptions cannot all
hold, or a problem has no model. The checker's soundness theorem is stated about
terms it parsed, so the claim reaches the file only through a parser. Noesis
defines what the files mean, so that a parser can be proved, or tested, to agree
with that meaning.

There are three definitions. Each is a Lean function or proposition on the
s-expressions of a file, read with one lexical grammar.

- **(A) SMT-LIB problems.** When the assertions of a problem file are
  unsatisfiable. The definition holds for any signature. The symbols a problem
  may use and their sorts come from a signature given as Eunoia declarations and
  programs, such as cvc5's `Cpc.eo`.
- **(B) Eunoia proofs.** When the assumptions of a proof are refuted: the
  proof means something, and no interpretation of its declared constants makes
  every assumption true. The definition holds for any signature.
- **(C) Eunoia signatures.** The scope a signature file leaves: what each name
  stands for, how applications of it are desugared, the types of constants, and
  the programs and native operators that evaluation runs. It also gives the term
  that each expression of a signature or a proof stands for.

The three share one set of definitions. Text is read by one grammar into one
type of s-expressions. Terms are Eunoia's `Term`, read by (C). One notion of a
model of a signature gives values to the terms of (B) and to the text of (A).
The problem reader returns the same type as the proof reader, a `Query`, and
the two theorems about a checker's `correct` meet in `Model.RefutedTerms`.

```
          text ── Lexer.Reads ──► List Sexp
                                    │
   ┌────────────────────────────────┼─────────────────────────────┐
   (A) SmtLib                (C) Eunoia                     (B) Proof
   Structure, denote,        Term, Scope, readTerm,         elaborate : … → Query
   Unsatisfiable             elabSignature, typeOf, eval    Refuted, RefutedText
   │ Structure.ofSignature          │                             │
   └──────────────────► Model of a signature ◄────────────────────┘
                        value, RefutedTerms
```

### 1.1 What the definitions leave open, and where they depart from the languages

**Every definition is relative to a model.** No definition fixes a domain of
values. A model of the signature supplies the values, the sorts, and the
meaning of every constant. Logos's SMT-LIB semantics is the intended model, and
each checker that uses Noesis supplies its own and a correspondence with it. A
claim therefore holds in every model the caller supplies. It is not a claim
about SMT-LIB 2.7's models unless the caller's model is one.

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

**Only the commands that bear on the verdict have a meaning.** A problem's
meaning ends at its first `check-sat`. A `define-fun` is a definition, where
ethos's reference reader makes it an assertion. A proof's `step`,
`assume-push` and `step-pop` are skipped: if a step is misread, the checker
checks a different proof of the same assumptions.

**One lexical grammar.** All three files are read with ethos's grammar, as
ethos reads them, with one difference: `:` continues a symbol in a signature
and not in a proof or a problem. SMT-LIB's own grammar is narrower, with no
rationals and no numerals with a leading zero. The SMT-LIB definition gives such
atoms no meaning, so the difference reaches no theorem.

## 2. Overview of the core definitions

### 2.1 Types

| type | what it is | file |
| --- | --- | --- |
| `Sexp` | an atom, kept as written, or a list of s-expressions | [`Sexp.lean`](../Noesis/Sexp.lean) |
| `Lexer.Lexicon` | whether `:` continues a symbol: a signature, or a proof or problem | [`Lexer.lean`](../Noesis/Lexer.lean) |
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

**Text (91 lines).**

- `Lexer.Reads : Lexicon → List Char → List Sexp → Prop`. The grammar: the
  characters read as these s-expressions.

**(C) Eunoia signatures (843 lines).**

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

**(B) Eunoia proofs (915 lines).**

- `Proof.elaborate : Scope → List Sexp → Option Query`. A proof's declarations
  and assumptions, as terms.
- `Proof.Refuted : Model → Scope → List Sexp → Prop`. The proof's assumptions
  are refuted.
- `Proof.RefutedText : Model → Scope → String → Prop`. The same, of standalone
  proof text.

**(A) SMT-LIB problems (237 lines over any structure, 884 over a signature).**

- `SmtLib.denote : (S : Structure) → Env S → Sexp → Option S.Val`. The value of
  an expression in an environment. It builds no term.
- `SmtLib.problemMeaning : (S : Structure) → (String → S.Val) → Env S → List Sexp → Option (Reading S)`.
  What a problem file says under one interpretation of its declared symbols.
- `SmtLib.Unsatisfiable : Structure → List Sexp → Prop`. The file means
  something, and no sorted interpretation makes every assertion true.
- `SmtLib.Structure.ofSignature : (M : Model) → Scope → (String → Option (List M.Val → Option M.Val)) → Structure`.
  The SMT-LIB structure of a model of a signature, given SMT-LIB's operators.

### 2.3 The statements a checker's `correct` should mean

Write `Σ` for the scope `elabSignature Scope.builtin sigCmds` gives a signature
file, `M` for a model of it, and `op` for SMT-LIB's operators in `M`.

- **(A), given the problem:** `SmtLib.Unsatisfiable (SmtLib.Structure.ofSignature M Σ op) cmds`,
  where `Lexer.Reads .proof text.toList cmds`.
- **(B), without the problem:** `Proof.RefutedText M Σ text`.
- **(C):** the scope `Σ`, and the term `readTerm Σ e` of each expression `e`.
  (A) and (B) are stated with it.

## 3. Text

```lean
inductive Sexp where
  | atom : String → Sexp
  | expr : List Sexp → Sexp

structure Lexicon where
  colonInSymbols : Bool       -- true for a signature, false for a proof or problem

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

def readTerm (Γ : Scope) : Sexp → Option Term
def elabSignature (Γ : Scope) : List Sexp → Option Scope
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

**What is outside gives nothing.** A declaration the fragment cannot read makes
its name `outside`, and an expression that uses it has no term. Where typing or
evaluation needs what the fragment leaves out, the definition gives no term
rather than another one. The [specification](spec.md#eunoia-signatures) lists
the fragment.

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
  sort : Sexp → Option Ty                         -- the sort a sort expression denotes
  inSort : Ty → Val → Prop
  bool : Prop → Val
  numeral : Nat → Option Val
  op : String → Option (List Val → Option Val)    -- applied to all arguments at once
  apply : Val → List Val → Option Val             -- a declared function

inductive Entry where
  | val (v : M.Val)
  | fn (arity : Nat) (f : List M.Val → Option M.Val)

def Env := String → Option (Entry M)

def denote : Env M → Sexp → Option M.Val
def problemMeaning (I : String → M.Val) : Env M → List Sexp → Option (Reading M)

def Satisfiable (problem : List Sexp) : Prop :=
  ∃ I r, problemMeaning M I .empty problem = some r ∧ r.sorted ∧
    ∀ v ∈ r.assertions, v = some M.true

def Unsatisfiable (problem : List Sexp) : Prop :=
  (∀ I, ∃ r, problemMeaning M I .empty problem = some r ∧
    (r.sorted → ∀ v ∈ r.assertions, v.isSome)) ∧
  ¬ Satisfiable M problem

abbrev Structure.ofSignature (M : Model) (sig : Scope)
    (op : String → Option (List M.Val → Option M.Val)) : Structure where
  Val := M.Val
  Ty := M.Ty
  sort s := (sig.readSort s).bind M.sort
  inSort := M.inSort
  bool := M.bool
  numeral n := M.numeral n
  op := op
  apply := M.applyAllV
```

**The meaning is defined on the text.** `denote` looks each name up in an
environment and substitutes nothing, so nothing can capture. A quantifier binds
a name to each value of its sort. A `let` is parallel: its bindings are read in
the outer environment, and each is worked out where its name is used. A
`define-fun` names a function of its arguments, read where it is written.
`problemMeaning` reads `declare-const`, `declare-fun`, `define-fun`, `assert`
and `check-sat`, skips `set-logic`, `set-info` and `set-option`, and ends at the
first `check-sat`. A name is declared at most once.

**The signature supplies the symbols and their sorts.** In the structure of a
signature, a sort expression such as `Int` or `(Array Int Int)` denotes the sort
of the type term the signature reads it as (`Scope.readSort`, `readTerm` as a
proof reads it). A declared function of sort `(-> S1 … Sn S)` is applied one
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

A `Link` is not part of any definition. It holds the hypotheses of the problem
reader's theorem, which each model proves. `op_eq` is the fact about
operators: an operator applied to values at once has the value of the term the
signature's sugar builds from them. For CPC's `or`, this says that `or` is
associative with `false` as its identity. The remaining fields say that the
model gives sorts and function sorts their usual meaning, and its quantifiers
theirs.

## 7. (B) Eunoia proofs

```lean
structure Query where
  consts : List (String × Term)
  formulas : List Term

def Proof.step (Γ : Scope) : Sexp → Option (Scope × Step)
def Proof.elaborate (sig : Scope) (proof : List Sexp) : Option Query :=
  elaborateIn { sig with inProof := true } proof

def Proof.Refuted (sig : Scope) (proof : List Sexp) : Prop :=
  ∃ p, elaborate sig proof = some p ∧ M.RefutedTerms sig p.consts p.formulas

def Proof.RefutedText (sig : Scope) (text : String) : Prop :=
  ∃ cmds, Lexer.Reads .proof text.toList cmds ∧ standalone cmds = true ∧ Refuted M sig cmds
```

A proof is a Eunoia file over a signature. `Proof.step` reads one command with
the signature's scope and the proof's earlier declarations in scope:
`declare-const` declares a constant, `define` makes a macro, and `assume`
contributes the term its formula stands for. `step`, `assume-push`, `step-pop`,
`include` and `reference` contribute nothing. A proof has no `let` and cannot
name an `eo::` operator. A binder gets its variable-list shape from the
signature's `:binder`, so nothing in (B) is particular to CPC.

`Proof.readText` is the all-or-nothing reader. It lexes the text, refuses an
`include` or `reference`, and elaborates the rest. `Proof.readText_iff` proves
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
| `Proof.readText_iff`, `Proof.refutedText_iff` | [`Proof/ProofReader.lean`](../Noesis/Proof/ProofReader.lean) | the standalone proof reader is the definition, and refutation of the text is refutation of its terms |
| `Problem.readProblem_agrees`, `Problem.unsatisfiable_iff` | [`ProblemAgrees.lean`](../Noesis/Proof/ProblemAgrees.lean) | given a `Link`, each assertion the problem reader reads has the value `SmtLib.denote` gives it in `L.smt`, and the problem is `Unsatisfiable` exactly when its `Query` is refuted |
| `Problem.unsatisfiable_of_refuted_assumptions` | [`ProblemAgrees.lean`](../Noesis/Proof/ProblemAgrees.lean) | refuting proof assumptions that are among the problem's assertions refutes the problem |
| `Cvc5.readExpr_sound`, `Cvc5.lowerReadExpr_sound` | [`Cvc5Agrees.lean`](../Noesis/Proof/Cvc5Agrees.lean) | cvc5's typed tree, and its CPC lowering, have the value `SmtLib.denote` gives the expression, in the signature's structure with cvc5's arity rules as `op` |
| `Probes.*` | [`Probes.lean`](../Noesis/Proof/Probes.lean) | the Eunoia definition gives the term ethos builds on each probe, or refuses what ethos refuses |

With the problem, the parser to verify is the SMT-LIB one. A misread proof
assumption must still be one of the problem's assertions
([spec](spec.md#the-theorems-they-are-for)).

## 9. Instantiations

Each definition is meant to be instantiated with the parsers below. An
instantiation is a theorem, or failing that a differential test, that relates
what the parser returns to the definition. For a parser that returns
a signature's terms, the theorem has the shape of `Problem.unsatisfiable_iff`
or `Proof.refutedText_iff`. For a parser with its own terms, it is a
correspondence of values in corresponding models, as Cvc5 and Kairos have.
The tools' status is as of 2026-12-14.

| | parser | how it reads | status in Noesis |
| --- | --- | --- | --- |
| (A) | [cvc5](https://github.com/cvc5/cvc5)'s SMT-LIB parser | built-in symbols, with its own arity rules | [`Cvc5.lean`](../Noesis/Proof/Cvc5.lean) models the quantifier-free Boolean and integer fragment of cvc5 `a307c0f79e`, with agreement and lowering theorems. [`probes/cvc5/`](../probes/cvc5/) compares it with cvc5's Term API |
| (A) | [telos](https://github.com/ajreynol/telos)'s SMT-LIB front end | a symbol table generated from Logos's parser; telos lists the front end as unverified | none yet |
| (A) | [ethos](https://github.com/cvc5/ethos)'s `reference` reader | the problem read with the signature in scope; `define-fun` becomes an assertion | [`probes/problems/`](../probes/problems/) compares assumption membership with Noesis's readers |
| (A) | [pathos](https://github.com/daniel-larraz/pathos)'s reference reader | | none yet |
| (A) | [kairos](https://github.com/ajreynol/kairos)'s `--reference` | the problem translated into Eunoia commands and read by Logos's parser | `Problem.unsatisfiable_of_refuted_assumptions` is the theorem the integration needs. Instantiating `Link` in Kairos's model comes first ([spec](spec.md#what-comes-next)) |
| (A) | Noesis's `Problem.readProblem` | the problem read into the signature's terms, as a proof writes them | proved: `Problem.unsatisfiable_iff` |
| (B) | ethos's proof reader | | [`probes/terms/`](../probes/terms/) compares assumption terms |
| (B) | [Logos](https://github.com/cvc5/logos)'s `Logos.Parser.parseProof`, which kairos also uses | a shared parser with a configuration generated from the calculus; Logos lists it as unverified | [`probes/kairos/Assumptions.lean`](../probes/kairos/Assumptions.lean) compares Noesis's assumptions with Logos's. [`probes/kairos/Standalone.lean`](../probes/kairos/Standalone.lean) composes Kairos's soundness with `Proof.refutedText_iff` for the first fragment |
| (B) | pathos's proof reader | tested rather than verified, per [kanon's glossary](https://github.com/ajreynol/kanon/blob/main/docs/glossary.md#pathos) | none yet |
| (B) | Noesis's `Proof.readText` | | proved: `Proof.readText_iff` |
| (C) | ethos's signature reader | | [`Probes.lean`](../Noesis/Proof/Probes.lean) proves the definition builds ethos's term on each probe. [`probes/lexer/`](../probes/lexer/) compares the grammar with ethos's lexer. `noesis signature` reads CPC's flattened signature whole |

For (B), kairos reads proofs with Logos's parser, so kairos and Logos are one
instantiation.

## 10. What has to be trusted

The definitions are the trusted base. No reader appears in any definition's
footprint, and the readers' theorems are checked by Lean. The files directly in
[`Noesis/`](../Noesis/) and in [`Noesis/Eunoia/`](../Noesis/Eunoia/) hold the
definitions and import nothing else from Noesis. The readers and every theorem
are in [`Noesis/Proof/`](../Noesis/Proof/), and the `noesis` command's printing
is in [`Noesis/Tool/`](../Noesis/Tool/). The counts are from
`lake env lean probes/trust/Measure.lean` at the revision of this document,
after `lake build Noesis`.

| part | root | source lines |
| --- | --- | ---: |
| lexical grammar | `Lexer.Reads` | 91 |
| (C) term elaboration | `Eunoia.readTerm` | 589 |
| (C) signature elaboration | `Eunoia.elabSignature` | 843 |
| refuted terms in a model | `Model.RefutedTerms` | 251 |
| (B) proof refutation | `Proof.RefutedText` | 915 |
| (A) over any structure | `SmtLib.Unsatisfiable` | 237 |
| (A) over a signature | `SmtLib.Unsatisfiable`, `SmtLib.Structure.ofSignature` | 884 |
| all of the above | | 1,400 |
| with ethos's native operators | `Eunoia.Scope.builtin` | 1,484 |

Of the 1,400 lines, 871 are the Eunoia definition, 247 SMT-LIB, 122 models,
89 the grammar, 67 proofs and 4 s-expressions. (A) over a signature includes
590 lines of the Eunoia definition, because sort expressions are read as the
signature's terms.

Outside the Lean code, a guarantee also rests on:

- **the signature file**, such as `Cpc.eo`, whose declarations and programs the
  definitions read;
- **the model** a checker supplies, its correspondence with Logos's SMT-LIB
  semantics, and SMT-LIB's operators `op`;
- **the language references.** Whether the grammar is ethos's, and the Eunoia
  definition ethos's reading, is tested, not proved. The
  [specification](spec.md#how-far-the-code-is-from-this) records the probes;
- **UTF-8 decoding and Lean's kernel.**

A `Link`'s facts are hypotheses, not trusted assumptions. Each model has to
prove them.

## 11. What is not yet unified or covered

- **SMT-LIB's operators are not yet read from Eunoia declarations.** The
  structure of a signature takes `op` as a parameter. SMT-LIB's `:left-assoc`,
  `:right-assoc`, `:chainable` and `:pairwise` are also Eunoia attributes. A
  signature of SMT-LIB's theories written in Eunoia could therefore give `op` by
  SMT-LIB's own rules. `Link.op_eq` would then relate two signatures' sugar.
- **Atoms are read twice, on purpose.** `SmtLib.symbolName` and
  `Eunoia.symbolName` differ in their reserved words and literals, as the two
  languages do.
- **Sorts and datatypes.** Neither (A) nor (B) gives `declare-sort` or datatype
  declarations a meaning yet, and the problem reader refuses `define-fun`. The
  [specification](spec.md#how-far-the-code-is-from-this) lists the gaps.
- **Proof steps.** A syntax-only reader of proof commands could have the type
  `String → Option (List ProofCommand)`, keeping step labels, rule names and
  premises, which `Proof.elaborate` skips. Resolving names in their terms needs
  the scope, as `Proof.step` does.
