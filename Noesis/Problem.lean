import Noesis.SmtLib
import Noesis.Cpc

/-!
# Reading an SMT-LIB problem into terms of a signature

A checker given the problem compares the proof's assumptions with the problem's
assertions, as terms of the signature. This file reads a problem into such terms
and proves that the reading is right: under every interpretation, each term has
the value its text has, as `Noesis.SmtLib` defines it. So the problem is
unsatisfiable exactly when its terms are refuted, as `Noesis.Cpc` values them.

**The two meanings are linked, not identified.** SMT-LIB applies an operator to
all of its arguments at once, and a signature applies it one argument at a
time, nested as its declaration says: CPC's `(or a b c)` is
`(or a (or b (or c false)))`. That this has the value of SMT-LIB's `or` of three
arguments is a fact about the operator, not about reading. So the theorems take a
`Link` between an SMT-LIB model and a model of the signature, which states that
fact for each operator, and how the two models' sorts correspond. Logos's model
is the intended one. Nothing here is particular to CPC.

**The reader is the Eunoia definition's, restricted.** An application of an
operator is desugared by `Eunoia.desugar`, a quantifier's variables are listed
as the signature's `:binder` says, and a function's sort is written with `->`,
as cvc5 declares it in a proof. So where this reader accepts a problem, its terms
are the ones a proof of it would write.

**A `let` is substituted, unless that would capture.** A name a `let` binds
stands for its expression's term, as ethos reads it. A variable is a name and a
type, so the term `(eo::var "x" Int)` that `y` stands for in
`(exists ((x Int)) (let ((y x)) (exists ((x Int)) (not (= y x)))))` would be the
inner `x` once put in place of `y`. The reader refuses `y` there. It refuses a
name whose term mentions a variable that a quantifier has bound again since the
`let`, and only if the name is used.

It refuses what its theorem does not cover:

- `define-fun`, which needs substitution into a body;
- operators the signature declares with `:pairwise`, `:arg-list` or `:binder`,
  or with a nil terminator that is not a constant or a literal, and operators a
  `define` stands for unless it stands for a constant;
- an operator declared `:chainable`, `:right-assoc` or `:left-assoc` applied to
  fewer than two arguments, and one with a nil terminator applied to none. It
  reads `(and a)`, which SMT-LIB does not allow, as ethos does: as
  `(and a true)`;
- applying a name a `let` bound, which SMT-LIB does not allow either;
- `eo::` names, and literals other than numerals.
-/

namespace Noesis.Problem

open Noesis.Eunoia

/-! ## The reader -/

/-- What a name stands for while an assertion is read, other than what the signature gives it. -/
inductive Local where
  /-- A symbol the problem declared: the constant of that name. -/
  | const
  /-- A variable a quantifier bound: the variable of that name and this type. -/
  | var (type : Term)
  /-- A name a `let` bound: the term of its expression. -/
  | term (t : Term)
  /--
  A name a `let` bound to a term that mentions a variable a quantifier has
  bound again since. Putting the term in its place would capture the variable,
  so the name is refused.
  -/
  | captured
  deriving DecidableEq

/-- Whether the variable `x` of type `ty` occurs in `t`. -/
def mentions (x : String) (ty : Term) : Term → Bool
  | .var y ty' => decide (y = x ∧ ty' = ty)
  | .app f a => mentions x ty f || mentions x ty a
  | _ => false

/-- The names the problem has declared, and that quantifiers have bound. -/
def Locals := String → Option Local

def Locals.empty : Locals := fun _ => none

/-- `Δ` with `x` now standing for `l`. Any outer `x` is hidden. -/
def Locals.bind (Δ : Locals) (x : String) (l : Local) : Locals :=
  fun y => if y = x then some l else Δ y

/--
`Δ` with `x` bound to the variable of that name and type `ty`. A name a `let`
bound to a term that mentions that variable is now `captured`.
-/
def Locals.bindVar (Δ : Locals) (x : String) (ty : Term) : Locals :=
  fun y => if y = x then some (.var ty) else
    match Δ y with
    | some (.term t) => if mentions x ty t then some .captured else some (.term t)
    | l => l

/-- `Δ` with each name bound to its variable, in order. -/
def Locals.bindVars (Δ : Locals) : List (String × Term) → Locals
  | [] => Δ
  | (x, ty) :: rest => (Δ.bindVar x ty).bindVars rest

/-- `Δ` with each name bound to its term, in order. -/
def Locals.bindTerms (Δ : Locals) : List (String × Term) → Locals
  | [] => Δ
  | (x, t) :: rest => (Δ.bind x (.term t)).bindTerms rest

/-- The term of the signature that an SMT-LIB sort expression names, such as `Int`. -/
def readSort (sig : Scope) (s : Sexp) : Option Term := readTerm { sig with inProof := true } s

/-- The terms of a list of sort expressions. -/
def readSorts (sig : Scope) : List Sexp → Option (List Term)
  | [] => some []
  | s :: ss => do
    let t ← readSort sig s
    let ts ← readSorts sig ss
    some (t :: ts)

/--
The sort of `(declare-fun f (S1 … Sn) S)` as a term: `(-> S1 (-> … (-> Sn S)))`,
which is how the Eunoia definition reads `(-> S1 … Sn S)`, as cvc5 writes the
declaration in a proof. With no arguments it is `S`.
-/
def funSort (sig : Scope) (args : List Sexp) (s : Sexp) : Option Term := do
  let tys ← readSorts sig args
  let ty ← readSort sig s
  some (rightNest "->" (tys ++ [ty]))

/-- A nil terminator this reader accepts: a constant of the signature, or a literal. -/
def atomNil (sig : Scope) : Term → Bool
  | .const d => (sig.find d).isSome
  | .numeral _ | .rational _ _ | .binary _ | .string _ => true
  | _ => false

/-- Whether `assoc c attr`, applied to `n` arguments, is in this reader's fragment. -/
def assocOk (sig : Scope) : Option Attr → Nat → Bool
  | none, _ => true
  | some (.rightAssocNil nil), n => n ≥ 1 && atomNil sig nil
  | some (.leftAssocNil nil), n => n ≥ 1 && atomNil sig nil
  | some .rightAssoc, n => n ≥ 2
  | some .leftAssoc, n => n ≥ 2
  | _, _ => false

/--
Whether `desugar sig c attr`, applied to `n` arguments, is in this reader's
fragment. A chainable operator needs two arguments, and with three or more, its
combiner must be one this reader nests.
-/
def sugarOk (sig : Scope) : Option Attr → Nat → Bool
  | some (.chainable comb), n =>
    n == 2 || (n ≥ 3 &&
      match declHead sig comb with
      | some (.sugar c a) => c != "eo::var" && assocOk sig a (n - 1)
      | _ => false)
  | attr, n => assocOk sig attr n

/--
The constant of the signature that the symbol `x` names at the head of an
application, with its attribute. A `define` that stands for a constant names
that constant, as CPC's `@list` names `eo::List::cons`.
-/
def sigHead (sig : Scope) (x : String) : Option (String × Option Attr) :=
  if x.startsWith "eo::" then none else
  match declHead sig x with
  | some (.sugar c attr) => if c = "eo::var" then none else some (c, attr)
  | _ => none

/-- The operator `x` of the signature applied to `ts`, if this reader's fragment has it. -/
def sigApply (sig : Scope) (x : String) (ts : List Term) : Option Term := do
  let (c, attr) ← sigHead sig x
  if sugarOk sig attr ts.length then desugar sig c attr ts else none

/-- A quantifier's variables, `((x S) …)`: each name with the term of its sort. -/
def sortedVars (sig : Scope) : List Sexp → Option (List (String × Term))
  | [] => some []
  | .expr [.atom y, s] :: rest => do
    let name ← SmtLib.symbolName y
    let ty ← readSort sig s
    let vs ← sortedVars sig rest
    some ((name, ty) :: vs)
  | _ => none

/--
The quantifier `q` over the variables `vs`, as a term: `(q (cons x … nil) body)`,
with the list built as the signature declares `q`'s `:binder`.
-/
def quantTerm (sig : Scope) (q : String) (vs : List (String × Term)) (body : Term) :
    Option Term := do
  let (cons, nil) ← Cpc.binderShape sig q
  let list := vs.foldr (fun (y, ty) acc => app2 cons (.var y ty) acc) nil
  if vs ≠ [] ∧ Cpc.binderList cons nil list = some vs then
    some (.app (.app (.const q) list) body)
  else none

mutual

/--
The term an SMT-LIB expression stands for, with the names of `Δ` and then those
of the signature in scope.
-/
def readExpr (sig : Scope) (Δ : Locals) : Sexp → Option Term
  | .atom a =>
    match SmtLib.numeralValue a with
    | some n => some (.numeral n)
    | none => do
      let x ← SmtLib.symbolName a
      match Δ x with
      | some .const => some (.const x)
      | some (.var ty) => some (.var x ty)
      | some (.term t) => some t
      | some .captured => none
      | none => sigApply sig x []
  | .expr [.atom "let", .expr bindings, body] => do
    -- Every expression is read with `Δ` in scope: SMT-LIB's `let` is parallel.
    let bs ← readBindings sig Δ bindings
    readExpr sig (Δ.bindTerms bs) body
  | .expr [.atom "forall", .expr vars, body] => do
    let vs ← sortedVars sig vars
    let t ← readExpr sig (Δ.bindVars vs) body
    quantTerm sig "forall" vs t
  | .expr [.atom "exists", .expr vars, body] => do
    let vs ← sortedVars sig vars
    let t ← readExpr sig (Δ.bindVars vs) body
    quantTerm sig "exists" vs t
  | .expr (.atom f :: arg :: args) => do
    let x ← SmtLib.symbolName f
    let ts ← readExprs sig Δ (arg :: args)
    match Δ x with
    | some .const => some (applyAll (.const x) ts)
    | some (.var ty) => some (applyAll (.var x ty) ts)
    | some (.term _) | some .captured => none
    | none => sigApply sig x ts
  | _ => none

/-- The terms of a list of expressions, all with `Δ` in scope. -/
def readExprs (sig : Scope) (Δ : Locals) : List Sexp → Option (List Term)
  | [] => some []
  | s :: ss => do
    let t ← readExpr sig Δ s
    let ts ← readExprs sig Δ ss
    some (t :: ts)

/-- The bindings of a `let`, `((y e) …)`: each name with the term of its expression. -/
def readBindings (sig : Scope) (Δ : Locals) : List Sexp → Option (List (String × Term))
  | [] => some []
  | .expr [.atom y, e] :: rest => do
    let name ← SmtLib.symbolName y
    let t ← readExpr sig Δ e
    let bs ← readBindings sig Δ rest
    some ((name, t) :: bs)
  | _ => none

end

/-- What a problem declares and asserts, as terms of the signature. -/
structure Problem where
  /-- The symbols the problem declares, each with the term of its sort. -/
  consts : List (String × Term)
  /-- The term each assertion stands for, in order. -/
  assertions : List Term
  deriving DecidableEq, Repr

/--
The name of a declared symbol `x`, with `sort`, the term of its sort. A name the
signature has, or that the problem has declared, is refused, and so is an `eo::`
name.
-/
def declared (sig : Scope) (Δ : Locals) (x : String) (sort : Option Term) :
    Option (String × Term) := do
  let name ← SmtLib.symbolName x
  if (Δ name).isSome ∨ (sig.find name).isSome ∨ name.startsWith "eo::" then none else
  let ty ← sort
  some (name, ty)

/--
What a problem declares and asserts, with `Δ` in scope. Commands after the first
`check-sat` are not read, and a problem with none has no reading.
-/
def readProblemIn (sig : Scope) (Δ : Locals) : List Sexp → Option Problem
  | [] => none
  | .expr [.atom "check-sat"] :: _ => some ⟨[], []⟩
  | .expr [.atom "declare-const", .atom x, s] :: rest => do
    let (name, ty) ← declared sig Δ x (readSort sig s)
    let p ← readProblemIn sig (Δ.bind name .const) rest
    some { p with consts := (name, ty) :: p.consts }
  | .expr [.atom "declare-fun", .atom x, .expr args, s] :: rest => do
    let (name, ty) ← declared sig Δ x (funSort sig args s)
    let p ← readProblemIn sig (Δ.bind name .const) rest
    some { p with consts := (name, ty) :: p.consts }
  | .expr [.atom "assert", F] :: rest => do
    let t ← readExpr sig Δ F
    let p ← readProblemIn sig Δ rest
    some { p with assertions := t :: p.assertions }
  | .expr (.atom c :: _) :: rest =>
    if c ∈ SmtLib.skippedCommands then readProblemIn sig Δ rest else none
  | _ => none

/-- What a problem declares and asserts, over the scope `sig` that its signature leaves. -/
def readProblem (sig : Scope) (problem : List Sexp) : Option Problem :=
  readProblemIn sig .empty problem

/-! ## Values

The value a term the reader builds has, from the values of its arguments. An
argument may have none, so these take `Option` values, in the order
`Cpc.value` takes them.
-/

section Values

variable (N : Cpc.Model)

/-- A function value applied to an argument value, either of which may be missing. -/
def appO (f a : Option N.Val) : Option N.Val :=
  f.bind fun fv => a.bind fun av => N.apply fv av

/-- `f` applied to each argument in turn. -/
def applyAllO (f : Option N.Val) (os : List (Option N.Val)) : Option N.Val :=
  os.foldl (appO N) f

/-- The constant `c` of the signature applied to `a` and then `b`. -/
def app2O (c : String) (a b : Option N.Val) : Option N.Val :=
  appO N (appO N (N.const c) a) b

/-- `(c a1 (c a2 … (c an-1 an)))`, as `rightNest` builds it. -/
def rightNestO (c : String) : List (Option N.Val) → Option N.Val
  | [] => N.const c
  | [o] => o
  | o :: os => app2O N c o (rightNestO c os)

/-- The value of a nil terminator, which mentions no symbol of the problem. -/
def nilValue (sig : Scope) (nil : Term) : Option N.Val :=
  Cpc.value N sig (fun _ => none) .empty nil

/-- The value of `assoc c attr` applied to arguments with values `os`. -/
def assocO (sig : Scope) (c : String) : Option Attr → List (Option N.Val) → Option N.Val
  | none, os => applyAllO N (N.const c) os
  | some (.rightAssocNil nil), os => os.foldr (app2O N c) (nilValue N sig nil)
  | some (.leftAssocNil nil), os => os.foldl (app2O N c) (nilValue N sig nil)
  | some .rightAssoc, os => rightNestO N c os
  | some .leftAssoc, o :: os => os.foldl (app2O N c) o
  | _, _ => none

/-- The value of `desugar sig c attr` applied to arguments with values `os`. -/
def sugarO (sig : Scope) (c : String) : Option Attr → List (Option N.Val) → Option N.Val
  | some (.chainable comb), os =>
    if os.length = 2 then applyAllO N (N.const c) os else
    match declHead sig comb with
    | some (.sugar c' a) => assocO N sig c' a ((os.zip os.tail).map fun (x, y) => app2O N c x y)
    | _ => none
  | attr, os => assocO N sig c attr os

/--
The value of the term the signature's sugar builds when the constant `c`,
declared with `attr`, is applied to the values `vs`.
-/
def sugarValue (sig : Scope) (c : String) (attr : Option Attr) (vs : List N.Val) : Option N.Val :=
  sugarO N sig c attr (vs.map some)

/-- A function value applied to argument values one at a time, as a signature applies it. -/
def applyAllV (f : N.Val) (vs : List N.Val) : Option N.Val :=
  applyAllO N (some f) (vs.map some)

end Values

/-! ## The link between the two models -/

/--
An SMT-LIB model and a model of the signature `sig`, over the same values and
sorts, with the facts that make the signature's terms mean what SMT-LIB's text
means. `->` is Eunoia's builtin, so the facts about it hold of any signature's
model that gives function sorts their usual meaning.
-/
structure Link (N : Cpc.Model) (sig : Scope) where
  /-- The sort an SMT-LIB sort expression denotes. -/
  sort : Sexp → Option N.Ty
  /-- SMT-LIB's operators, each applied to all of its arguments at once. -/
  op : String → Option (List N.Val → Option N.Val)
  /-- A declared function applied to all of its arguments at once. -/
  apply : N.Val → List N.Val → Option N.Val
  /-- A sort expression denotes the sort its term in the signature denotes. -/
  sort_eq : ∀ s ty, readSort sig s = some ty → sort s = N.sort ty
  /-- Every sort has a value, as SMT-LIB requires of its sorts. -/
  nonempty : ∀ ty S, N.sort ty = some S → ∃ v, N.inSort S v
  /-- `(-> A B)` denotes a sort exactly when `A` and `B` do. -/
  arrow_sort : ∀ a b, (N.sort (app2 "->" a b)).isSome ↔ (N.sort a).isSome ∧ (N.sort b).isSome
  /--
  A value of the sort `(-> A B)` is a function from `A` to `B`: applied to a
  value of `A`, it gives a value of `B`. With `nonempty`, this makes a value of
  `(-> S1 (-> … (-> Sn S)))` what SMT-LIB's `declare-fun` asks of a function
  from `S1 … Sn` to `S`.
  -/
  arrow_inSort : ∀ a b sa sb S f, N.sort a = some sa → N.sort b = some sb →
    N.sort (app2 "->" a b) = some S →
    (N.inSort S f ↔ ∀ v, N.inSort sa v → ∃ w, N.apply f v = some w ∧ N.inSort sb w)
  /-- Applying a function to its arguments at once is applying it to each in turn. -/
  apply_eq : ∀ f vs, vs ≠ [] → apply f vs = applyAllV N f vs
  /-- If the signature's `forall` is a binder, it is the universal quantifier. -/
  forall_eq : (Cpc.binderShape sig "forall").isSome → N.quantifier "forall" = some true
  /-- If the signature's `exists` is a binder, it is the existential quantifier. -/
  exists_eq : (Cpc.binderShape sig "exists").isSome → N.quantifier "exists" = some false
  /--
  The n-ary facts: an operator applied to values at once has the value of the
  term the signature's sugar builds from them. For CPC's `or` this says that
  `or` is associative with `false` as its identity, and for `=` that `(= a b c)`
  has the value of `(and (= a b) (and (= b c) true))`.
  -/
  op_eq : ∀ x c attr vs, sigHead sig x = some (c, attr) → sugarOk sig attr vs.length →
    (op x).bind (· vs) = sugarValue N sig c attr vs

/-- The SMT-LIB model that `L` links to `N`: its values, sorts and Booleans are `N`'s. -/
abbrev Link.smt {N : Cpc.Model} {sig : Scope} (L : Link N sig) : SmtLib.Model where
  Val := N.Val
  Ty := N.Ty
  sort := L.sort
  inSort := N.inSort
  bool := N.bool
  numeral n := N.numeral n
  op := L.op
  apply := L.apply

end Noesis.Problem
