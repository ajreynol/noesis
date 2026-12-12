import Noesis.Eunoia
import Noesis.Lexer

/-!
# What the assumptions of a proof mean

A proof is a Eunoia file over a signature. `Noesis.Eunoia` says which term each
assumption stands for. This file gives each of those terms a value, in a model
of the signature's operators, and says what a checker's `correct` about the
proof should mean when it is not given the problem.

Nothing here is particular to CPC. What a constant of the signature means is the
model's, and how a binder writes its variables is the signature's: `forall`,
declared `:binder @list`, takes a list built with `@list` and ended by its nil.
CPC is the signature this project is for, and its examples use CPC's
declarations. The signature's own rules and programs are not studied here.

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
What a model of the signature supplies. The definitions below decide only how a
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
def Assignment (M : Model) := String → Term → Option M.Val

def Assignment.empty : Assignment M := fun _ _ => none

/-- `σ` with the variable `x` of type `ty` now standing for `v`. -/
def Assignment.bind (σ : Assignment M) (x : String) (ty : Term) (v : M.Val) : Assignment M :=
  fun y ty' => if y = x ∧ ty' = ty then some v else σ y ty'

variable (M)

/-- The truth of a proposition, as a value. -/
abbrev Model.true : M.Val := M.bool True

/-! ## Terms -/

/--
How the binder `q` writes its variables, if the signature declares it
`:binder cons`: the constant its list is built with, and that list's nil. For
CPC's `forall` they are `eo::List::cons` and `eo::List::nil`, which `@list` names.
A `cons` with no nil is outside the fragment.
-/
def binderShape (sig : Scope) (q : String) : Option (String × Term) :=
  match sig.find q with
  | some (.const (some (.binder cons))) =>
    match declHead sig cons with
    | some (.sugar c (some (.rightAssocNil nil))) => some (c, nil)
    | _ => none
  | _ => none

/-- The variables of a list `(cons x … nil)`. -/
def binderList (cons : String) (nil : Term) (t : Term) : Option (List (String × Term)) :=
  if t = nil then some [] else
  match t with
  | .app (.app (.const c) (.var x ty)) rest =>
    if c = cons then ((x, ty) :: ·) <$> binderList cons nil rest else none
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
and `σ`, which gives the variables theirs. `sig` is the scope the signature
leaves, which says how each binder writes its variables.
-/
def value (sig : Scope) (I : String → Option M.Val) : Assignment M → Term → Option M.Val
  | σ, .var x ty => σ x ty
  | _, .const c => constValue M I c
  | _, .numeral n => M.numeral n
  | _, .rational n d => M.rational n d
  | _, .binary bits => M.binary bits
  | _, .string s => M.string s
  | _, .param _ => none
  | σ, .app (.app (.const q) vars) body =>
    match M.quantifier q, binderShape sig q with
    | some universal, some (cons, nil) => do
      let xs ← binderList cons nil vars
      quantify M universal (fun σ' => value sig I σ' body) σ xs
    | _, _ => do
      let f ← constValue M I q
      let g ← M.apply f (← value sig I σ vars)
      M.apply g (← value sig I σ body)
  | σ, .app f a => do
    let fv ← value sig I σ f
    let av ← value sig I σ a
    M.apply fv av

/-! ## Verdicts -/

/-- `J`, restricted to the constants of `consts`. -/
def interp (consts : List (String × Term)) (J : String → M.Val) : String → Option M.Val :=
  fun c => if c ∈ consts.map (·.1) then some (J c) else none

/-- Every constant of `consts` has, under `J`, a value of its declared type. -/
def Sorted (consts : List (String × Term)) (J : String → M.Val) : Prop :=
  ∀ c ∈ consts, ∃ s, M.sort c.2 = some s ∧ M.inSort s (J c.1)

/--
Some interpretation of the constants `consts` declares, each of its declared
type, makes every term true. `sig` is the scope the signature leaves.
-/
def SatisfiableTerms (sig : Scope) (consts : List (String × Term)) (terms : List Term) : Prop :=
  ∃ J, Sorted M consts J ∧ ∀ t ∈ terms, value M sig (interp M consts J) .empty t = some M.true

/--
The terms mean something and cannot all be true: each declared type denotes a
sort, each term has a value under every interpretation that gives each
constant a value of its type, and no such interpretation makes them all true.
The first two conjuncts stop terms that mean nothing from counting as refuted.
-/
def RefutedTerms (sig : Scope) (consts : List (String × Term)) (terms : List Term) : Prop :=
  (∀ c ∈ consts, (M.sort c.2).isSome) ∧
  (∀ J, Sorted M consts J → ∀ t ∈ terms, (value M sig (interp M consts J) .empty t).isSome) ∧
  ¬ SatisfiableTerms M sig consts terms

/--
Some interpretation of the proof's constants, each of its declared type, makes
every assumption true.
-/
def Satisfiable (sig : Scope) (proof : List Sexp) : Prop :=
  ∃ p, elabProof sig proof = some p ∧ SatisfiableTerms M sig p.consts p.assumptions

/--
What a checker's `correct` should mean when it is not given the problem: the
proof has a meaning, and its assumptions are refuted.
-/
def Refuted (sig : Scope) (proof : List Sexp) : Prop :=
  ∃ p, elabProof sig proof = some p ∧ RefutedTerms M sig p.consts p.assumptions

/-! ## Standalone proof text -/

/-- Standalone proof text uses the supplied signature and declares its own constants. -/
def standalone (cmds : List Sexp) : Bool :=
  cmds.all fun
    | .expr (.atom "include" :: _) | .expr (.atom "reference" :: _) => false
    | _ => true

/-- Read all declarations and assumptions over an already elaborated signature. -/
def readProofText (sig : Scope) (text : String) : Option Proof := do
  let cmds ← Lexer.readText .proof text
  if standalone cmds then elabProof sig cmds else none

/-- The reader returns exactly the declarations and assumptions the text writes. -/
theorem readProofText_iff {sig : Scope} {text : String} {p : Proof} :
    readProofText sig text = some p ↔
      ∃ cmds, Lexer.Reads .proof text.toList cmds ∧
        standalone cmds = true ∧ elabProof sig cmds = some p := by
  simp [readProofText, Option.bind_eq_bind, Option.bind_eq_some_iff, Lexer.readText_iff]

/-- The declarations and assumptions of this standalone text have a meaning and are refuted. -/
def RefutedText (sig : Scope) (text : String) : Prop :=
  ∃ cmds, Lexer.Reads .proof text.toList cmds ∧ standalone cmds = true ∧ Refuted M sig cmds

/-- A checker can establish refutation using the exact declarations and assumptions read. -/
theorem refutedText_iff {sig : Scope} {text : String} :
    RefutedText M sig text ↔
      ∃ p, readProofText sig text = some p ∧ RefutedTerms M sig p.consts p.assumptions := by
  constructor
  · rintro ⟨cmds, hlex, hstandalone, p, helab, hrefuted⟩
    exact ⟨p, readProofText_iff.mpr ⟨cmds, hlex, hstandalone, helab⟩, hrefuted⟩
  · rintro ⟨p, hread, hrefuted⟩
    obtain ⟨cmds, hlex, hstandalone, helab⟩ := readProofText_iff.mp hread
    exact ⟨cmds, hlex, hstandalone, p, helab, hrefuted⟩

end Noesis.Cpc
