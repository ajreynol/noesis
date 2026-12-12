import Noesis.Eunoia

/-!
# What the assumptions of a CPC proof mean

A CPC proof is a Eunoia file over CPC's signature. `Noesis.Eunoia` says which
term each assumption stands for. This file gives each of those terms a value, in
a model of CPC's operators, and says what a checker's `correct` about the proof
should mean when it is not given the problem.

A term's value depends on a value for each constant the proof declares, and on a
value for each variable, which is a name and a type. A quantifier, such as
`(forall (eo::List::cons x … eo::List::nil) body)`, gives the variables of its
list each value of their sort, and asks whether the body holds. That is the only
binding there is. Which variable a symbol in the text meant was settled when the
term was built.
-/

namespace Noesis.Cpc

open Noesis.Eunoia

/-! ## What the caller supplies -/

/--
What CPC's signature and its model supply. The definitions below decide only how
a term's value is put together from the values of its parts. What the operators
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
  numeral : Nat → Option Val
  string : String → Option Val
  /-- Apply a function value to one argument. -/
  apply : Val → Val → Option Val
  /--
  Which constants are quantifiers: `some true` for a universal one such as
  `forall`, and `some false` for an existential one such as `exists`.
  -/
  quantifier : String → Option Bool

variable {M : Model}

/-- A value for each variable, by name and type. -/
def Assignment (M : Model) := String → Term → Option M.Val

def Assignment.empty : Assignment M := fun _ _ => none

/-- `σ` with the variable `x` of type `ty` now standing for `v`. -/
def Assignment.bind (σ : Assignment M) (x : String) (ty : Term) (v : M.Val) : Assignment M :=
  fun y ty' => if y = x ∧ ty' = ty then some v else σ y ty'

variable (M)

/-- The truth of a proposition, as a value. -/
abbrev Model.true : M.Val := M.bool True

/-! ## Terms -/

/-- The variables of a binder's list, `(eo::List::cons x … eo::List::nil)`. -/
def binderList : Term → Option (List (String × Term))
  | .const "eo::List::nil" => some []
  | .app (.app (.const "eo::List::cons") (.var x ty)) rest => do
    let vs ← binderList rest
    some ((x, ty) :: vs)
  | _ => none

/--
A quantifier over `vars`, one variable at a time. `body` gives the value of the
body under an assignment.
-/
def quantify (universal : Bool) (body : Assignment M → Option M.Val) :
    Assignment M → List (String × Term) → Option M.Val
  | σ, [] => body σ
  | σ, (x, ty) :: rest => do
    let s ← M.sort ty
    let holds := fun v => quantify universal body (σ.bind x ty v) rest = some M.true
    if universal then some (M.bool (∀ v, M.inSort s v → holds v))
    else some (M.bool (∃ v, M.inSort s v ∧ holds v))

/-- The value of a constant: one the proof declares, given by `I`, or one of the signature. -/
def constValue (I : String → Option M.Val) (c : String) : Option M.Val :=
  match I c with
  | some v => some v
  | none => M.const c

/--
The value of a term under `I`, which gives the proof's constants their values,
and `σ`, which gives the variables theirs.
-/
def value (I : String → Option M.Val) : Assignment M → Term → Option M.Val
  | σ, .var x ty => σ x ty
  | _, .const c => constValue M I c
  | _, .numeral n => M.numeral n
  | _, .string s => M.string s
  | _, .param _ => none
  | σ, .app (.app (.const q) vars) body =>
    match M.quantifier q with
    | some universal => do
      let xs ← binderList vars
      quantify M universal (fun σ' => value I σ' body) σ xs
    | none => do
      let f ← constValue M I q
      let g ← M.apply f (← value I σ vars)
      M.apply g (← value I σ body)
  | σ, .app f a => do
    let fv ← value I σ f
    let av ← value I σ a
    M.apply fv av

/-! ## Proofs -/

/-- `J`, restricted to the constants the proof declares. -/
def interp (p : Proof) (J : String → M.Val) : String → Option M.Val :=
  fun c => if c ∈ p.consts.map (·.1) then some (J c) else none

/-- Every constant the proof declares has, under `J`, a value of its declared type. -/
def Sorted (p : Proof) (J : String → M.Val) : Prop :=
  ∀ c ∈ p.consts, ∃ s, M.sort c.2 = some s ∧ M.inSort s (J c.1)

/--
Some interpretation of the proof's constants, each of its declared type, makes
every assumption true. `sig` is the scope the proof's signature leaves.
-/
def Satisfiable (sig : Scope) (proof : List Sexp) : Prop :=
  ∃ p J, elabProof sig proof = some p ∧ Sorted M p J ∧
    ∀ t ∈ p.assumptions, value M (interp M p J) .empty t = some M.true

/--
What a checker's `correct` should mean when it is not given the problem: the
proof's assumptions have a value under every interpretation of its constants,
and they cannot all be true. The first conjunct stops a file that means nothing
from counting as refuted.
-/
def Refuted (sig : Scope) (proof : List Sexp) : Prop :=
  (∃ p, elabProof sig proof = some p ∧ ∀ J, Sorted M p J →
    ∀ t ∈ p.assumptions, (value M (interp M p J) .empty t).isSome) ∧
  ¬ Satisfiable M sig proof

end Noesis.Cpc
