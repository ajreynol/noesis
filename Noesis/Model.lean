import Noesis.Eunoia

/-!
# Models of a signature

A signature's terms are given values here, in a model of the signature's
constants and types. This is the one notion of model in Noesis. A proof's
assumptions are valued with it (`Noesis.Proof`), the SMT-LIB structure of a
signature is built from it (`SmtLib.Structure.ofSignature`), and a problem's
terms, as `Noesis.Problem` reads them, are valued with it too.

Nothing here is particular to a calculus. What a constant of the signature means
is the model's, and how a binder writes its variables is the signature's:
`forall`, declared `:binder @list` in CPC, takes a list built with `@list` and
ended by its nil.

A term's value depends on a value for each constant a problem or proof declares,
and on a value for each variable, which is a name and a type. A quantifier, such
as `(forall (eo::List::cons x … eo::List::nil) body)`, gives the variables of its
list each value of their sort, and asks whether the body holds. That is the only
binding there is. Which variable a symbol in the text meant was settled when the
term was built.
-/

namespace Noesis

open Noesis.Eunoia

/-! ## What the caller supplies -/

/--
What a model of a signature supplies. The definitions below decide only how a
term's value is put together from the values of its parts. What the operators
mean belongs to the model.
-/
structure Model where
  /-- The values a term can have. -/
  Val : Type
  /-- The sorts. -/
  Ty : Type
  /-- The sort that a type term denotes, such as `Int` or `(-> Int Bool)`. -/
  sort : Term → Option Ty
  /-- `inSort s v`: `v` is a value of sort `s`. -/
  inSort : Ty → Val → Prop
  /-- The Boolean value of a proposition. In a real model this is classical. -/
  bool : Prop → Val
  /--
  The value of a constant of the signature, such as `or`. A function is applied
  one argument at a time, so this is the value of `or` alone.
  -/
  const : String → Option Val
  numeral : Int → Option Val
  /-- A rational in lowest terms, as `Term.rational` holds it. -/
  rational : Int → Nat → Option Val
  binary : List Bool → Option Val
  string : String → Option Val
  /-- Apply a function value to one argument. -/
  apply : Val → Val → Option Val
  /--
  Which binders are quantifiers: `some true` for a universal one such as
  `forall`, and `some false` for an existential one such as `exists`. That a
  constant is a binder, and how it writes its variables, is the signature's.
  -/
  quantifier : String → Option Bool

variable {M : Model}

/-- A value for each variable, by name and type. -/
def Model.Assignment (M : Model) := String → Term → Option M.Val

def Model.Assignment.empty : M.Assignment := fun _ _ => none

/-- `σ` with the variable `x` of type `ty` now standing for `v`. -/
def Model.Assignment.bind (σ : M.Assignment) (x : String) (ty : Term) (v : M.Val) :
    M.Assignment :=
  fun y ty' => if y = x ∧ ty' = ty then some v else σ y ty'

variable (M)

/-- The truth of a proposition, as a value. -/
abbrev Model.true : M.Val := M.bool True

/-! ## Application

A function value is applied one argument at a time. Either may be missing, as a
term may have no value, so these take `Option` values.
-/

/-- A function value applied to an argument value, either of which may be missing. -/
def Model.appO (f a : Option M.Val) : Option M.Val :=
  f.bind fun fv => a.bind fun av => M.apply fv av

/-- `f` applied to each argument in turn. -/
def Model.applyAllO (f : Option M.Val) (os : List (Option M.Val)) : Option M.Val :=
  os.foldl M.appO f

/-- A function value applied to argument values one at a time, as a signature applies it. -/
def Model.applyAllV (f : M.Val) (vs : List M.Val) : Option M.Val :=
  M.applyAllO (some f) (vs.map some)

/-! ## Terms -/

/--
A quantifier over `vars`, one variable at a time. `body` gives the value of the
body under an assignment.
-/
def Model.quantify (universal : Bool) (body : M.Assignment → Option M.Val) :
    M.Assignment → List (String × Term) → Option M.Val
  | σ, [] => body σ
  | σ, (x, ty) :: rest => do
    let s ← M.sort ty
    let holds := fun v => Model.quantify universal body (σ.bind x ty v) rest = some M.true
    if universal then some (M.bool (∀ v, M.inSort s v → holds v))
    else some (M.bool (∃ v, M.inSort s v ∧ holds v))

/-- The value of a constant: one the problem or proof declares, given by `I`, or one of the signature. -/
def Model.constValue (I : String → Option M.Val) (c : String) : Option M.Val :=
  match I c with
  | some v => some v
  | none => M.const c

/--
The value of a term under `I`, which gives the declared constants their values,
and `σ`, which gives the variables theirs. `sig` is the scope the signature
leaves, which says how each binder writes its variables.
-/
def Model.value (sig : Scope) (I : String → Option M.Val) : M.Assignment → Term → Option M.Val
  | σ, .var x ty => σ x ty
  | _, .const c => M.constValue I c
  | _, .numeral n => M.numeral n
  | _, .rational n d => M.rational n d
  | _, .binary bits => M.binary bits
  | _, .string s => M.string s
  | _, .param _ => none
  | σ, .app (.app (.const q) vars) body =>
    match M.quantifier q, binderShape sig q with
    | some universal, some (cons, nil) => do
      let xs ← binderList cons nil vars
      M.quantify universal (fun σ' => Model.value sig I σ' body) σ xs
    | _, _ => do
      let f ← M.constValue I q
      let g ← M.apply f (← Model.value sig I σ vars)
      M.apply g (← Model.value sig I σ body)
  | σ, .app f a => do
    let fv ← Model.value sig I σ f
    let av ← Model.value sig I σ a
    M.apply fv av

/-! ## Verdicts -/

/-- `J`, restricted to the constants of `consts`. -/
def Model.interp (consts : List (String × Term)) (J : String → M.Val) :
    String → Option M.Val :=
  fun c => if c ∈ consts.map (·.1) then some (J c) else none

/-- Every constant of `consts` has, under `J`, a value of its declared type. -/
def Model.Sorted (consts : List (String × Term)) (J : String → M.Val) : Prop :=
  ∀ c ∈ consts, ∃ s, M.sort c.2 = some s ∧ M.inSort s (J c.1)

/--
Some interpretation of the constants `consts` declares, each of its declared
type, makes every term true. `sig` is the scope the signature leaves.
-/
def Model.SatisfiableTerms (sig : Scope) (consts : List (String × Term)) (terms : List Term) :
    Prop :=
  ∃ J, M.Sorted consts J ∧ ∀ t ∈ terms, M.value sig (M.interp consts J) .empty t = some M.true

/--
The terms mean something and cannot all be true: each declared type denotes a
sort, each term has a value under every interpretation that gives each
constant a value of its type, and no such interpretation makes them all true.
The first two conjuncts stop terms that mean nothing from counting as refuted.

This is what a checker's `correct` should mean of the terms it checked. The
proof definition and the problem definition both come down to it.
-/
def Model.RefutedTerms (sig : Scope) (consts : List (String × Term)) (terms : List Term) : Prop :=
  (∀ c ∈ consts, (M.sort c.2).isSome) ∧
  (∀ J, M.Sorted consts J → ∀ t ∈ terms, (M.value sig (M.interp consts J) .empty t).isSome) ∧
  ¬ M.SatisfiableTerms sig consts terms

end Noesis
