import ReaderOperators
import Cpc.Proofs.Canonical.Eval
import Noesis.Proof.Lexer

/-!
# Reading SMT-LIB text as Logos terms

`readProblem` turns the first query of a file into Logos terms: one for each
assertion. We prove that they mean what `Theories.smt` says the file means, so a
checker's answer about these terms is an answer about the text:

* `satisfiableText`: if a model makes the terms true, the text is satisfiable.
* `unsatisfiableText`: if no model makes them all true, the text is unsatisfiable.

No checker is involved. A checker's own reading of the file is compared with this one, which is
written in the checker's `Dialect`.

Logos has no `let` and no defined functions. A name bound by `let`, and an argument of
a defined function, is replaced by its term. A quantifier in between must not capture a
variable of that term, so its variable is renamed, as cvc5 and Telos do: `x!1`, `x!2`. Other
checkers number all variables instead.
The proof relies only on the check in `Scope.bind` that nothing is captured.
-/

namespace Noesis.LogosTheories

set_option autoImplicit false
-- `Dialect` is an instance with no parameters, so it is given wherever it is needed.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

open Smtm SmtEval
open SmtLib (symbolName numeralValue literalValue Env Entry Reading)
open SmtLib.Syntax (Expr Command SortedVar Constructor Datatype Instance)

/-! ## The reader -/

variable [Dialect]

/-- A quantified variable: its name in the Logos term, and its sort. -/
abbrev Variable := native_String × SmtType

/-- A term that has been read. `free` has every free variable of `term`. Terms share their
parts, and `size` is how many there are without that. -/
structure Read where
  term : SmtTerm
  sort : SmtType
  free : List Variable
  size : Nat

/-- What a name stands for. -/
inductive Item where
  /-- A declared symbol, a quantified variable, or an argument of a defined function. -/
  | value (r : Read)
  /-- A name bound by `let`, or a defined function with no parameters. -/
  | term (r : Read)
  /-- A defined function. It is given the variables that are bound where it is used. -/
  | function (arity : Nat) (body : List Variable → List Read → Option Read)
  /-- A constructor of a datatype. `value` is its term if it has no fields, and if it is known which
  sort it is of. -/
  | constructor (value : Option Read) (arity : Nat) (body : List Variable → List Read → Option Read)

def Item.free : Item → List Variable
  | .value r | .term r => r.free
  | .function .. | .constructor .. => []

structure Scope where
  items : List (String × Item) := []
  /-- The variables of the enclosing quantifiers. -/
  binders : List Variable := []
  /-- The free variables of the terms that names here are replaced by. -/
  replaced : List Variable := []

/-- The checker's terms for the operators in this scope. -/
def Scope.builder (scope : Scope) : String → Option Builder :=
  if scope.binders.isEmpty then Dialect.outerBuilder else Dialect.builder

/-- The union of the free variables. -/
def freeOf (rs : List Read) : List Variable := (rs.flatMap (·.free)).eraseDups

def sizeOf (rs : List Read) : Nat := rs.foldl (· + ·.size) 1

/-- Some term of the sort `T`. -/
def sample (T : SmtType) : SmtTerm := .UConst [] T

/-- Apply an operator. Its sort depends only on the sorts of the arguments, so it is worked
out from samples, which are small. Its term repeats the arguments up to `copies` times. -/
def build (g : Builder) (args : List Read) (copies : Nat := 1) : Option Read := do
  let Ts := args.map (·.sort)
  let t ← g Ts (args.map (·.term))
  let samples := Ts.map sample
  if sortsOf samples = Ts then
    let T := __smtx_typeof (← g Ts samples)
    if T = .None then none else some ⟨t, T, freeOf args, copies * sizeOf args⟩
  else none

/-- How often Logos's term for an operator of a datatype repeats its arguments. -/
def copies : SmtLib.DatatypeOp → List Read → Nat
  | .updater i _, r :: _ =>
    match r.sort with
    | .Datatype x block => (fieldSorts x block i).length + 2
    | _ => 1
  | _, _ => 1

/-- Terms that Logos applies as functions. -/
def applicable : SmtTerm → Bool
  | .UConst .. | .Var .. | .Apply .. => true
  | _ => false

/-- Apply a function to its arguments, one at a time. -/
def applyAll : Read → List Read → Option Read
  | f, [] => some f
  | f, a :: rest =>
    match f.sort with
    | .FunType A B =>
      let t := castTerm A a.sort a.term
      if A = castSort A a.sort ∧ B ≠ .None ∧ applicable f.term then
        applyAll ⟨.Apply f.term t, B, freeOf [f, a], sizeOf [f, a]⟩ rest
      else none
    | _ => none

def readAtom (scope : Scope) (a : String) : Option Read :=
  match numeralValue a with
  | some n => some ⟨.Numeral n, .Int, [], 1⟩
  | none =>
    match symbolName a with
    | none => do
      let t ← literalTerm (← literalValue a)
      let T := __smtx_typeof t
      if T = .None then none else some ⟨t, T, [], 1⟩
    | some x =>
      match scope.items.lookup x with
      | some (.value r) | some (.term r) => some r
      | some (.constructor value ..) => value
      | some (.function ..) => none
      | none => do build (← Dialect.builder x) []

/-- Apply what a name stands for, where the variables `binders` are bound. -/
def Item.applyTo (binders : List Variable) : Item → List Read → Option Read
  | .value r, args => applyAll r args
  | .term r, [] => some r
  | .term _, _ => none
  | .function n body, args | .constructor _ n body, args =>
    if args.length = n then body binders args else none

def readApplication (builder : String → Option Builder) (scope : Scope) (f : String)
    (args : List Read) : Option Read := do
  let x ← symbolName f
  match scope.items.lookup x with
  | some i => i.applyTo scope.binders args
  | none => build (← builder x) args (Dialect.copies x [] args.length)

/-- The variable for a quantifier of `x`. It is `x`, unless an enclosing quantifier has the
same variable and a name here is replaced by a term that uses it. A checker that numbers its
variables names number `n` by `n` times the letter `x`, as Eremos does. -/
def Scope.variableFor (scope : Scope) (x : String) (T : SmtType) : Variable :=
  let v := (native_string_lit x, T)
  if Dialect.numbersVariables then (List.replicate scope.binders.length 'x'.toNat, T)
  else if scope.binders.contains v && scope.replaced.contains v then
    let renamed := (List.range (scope.binders.length + 1)).map fun i =>
      (native_string_lit s!"{x}!{i + 1}", T)
    (renamed.find? fun w => !scope.binders.contains w).getD v
  else v

/-- Bring a quantified variable into scope. -/
def Scope.bind (scope : Scope) (x : String) (T : SmtType) : Option (native_String × Scope) :=
  let v := scope.variableFor x T
  if v.2 = T ∧ scope.items.all fun (y, i) => y = x || !i.free.contains v then
    some (v.1, {
      items := (x, .value ⟨.Var v.1 T, T, [(v.1, T)], 1⟩) :: scope.items
      binders := v :: scope.binders
      replaced := if v.1 = native_string_lit x then scope.replaced else v :: scope.replaced })
  else none

/-- Bring names into scope that are replaced by terms. -/
def Scope.replace (scope : Scope) (item : Read → Item) : List (String × Read) → Scope
  | [] => scope
  | (x, r) :: rest => Scope.replace
      { scope with items := (x, item r) :: scope.items, replaced := r.free ++ scope.replaced }
      item rest

/-- The quantifier that is an operator in the checker's terms. -/
def quantifier : native_String → SmtType → SmtTerm → SmtTerm :=
  if Dialect.primitiveForall then .forall else .exists

/-- Whether a quantifier is the dual of the checker's operator: if that is `exists`, then
`(forall xs F)` is `(not (exists xs (not F)))`. -/
def isDual (universal : Bool) : Bool := universal != Dialect.primitiveForall

/-- `(not r)`, if `b`. -/
def Read.notIf (b : Bool) (r : Read) : Read := if b then { r with term := .not r.term } else r

/-- Quantify over `vars`, one at a time, with `quantifier`. -/
def readQuantifier (body : Scope → Option Read) : Scope → List SortedVar → Option Read
  | scope, [] => body scope
  | scope, (x, s) :: rest => do
    let T ← sort s
    let (v, inner) ← scope.bind (← symbolName x) T
    let r ← readQuantifier body inner rest
    some ⟨quantifier v T r.term, .Bool, r.free.filter (· ≠ (v, T)), r.size + 1⟩

mutual

def read : Scope → Expr → Option Read
  | scope, .atom a => readAtom scope a
  | scope, .letE bindings body => do
    let rs ← readBindings scope bindings
    read (scope.replace .term rs) body
  | scope, .forallE vars body => do
    let r ← readQuantifier (fun inner => do
      let r ← read inner body
      if r.sort = .Bool then some (r.notIf (isDual true)) else none) scope vars
    some (r.notIf (isDual true))
  | scope, .existsE vars body => do
    let r ← readQuantifier (fun inner => do
      let r ← read inner body
      if r.sort = .Bool then some (r.notIf (isDual false)) else none) scope vars
    some (r.notIf (isDual false))
  | scope, .note body ps => do
    -- The patterns must have a meaning too.
    let r ← read scope body
    let _ ← readAll scope ps
    some r
  | scope, .app f args => do readApplication scope.builder scope f (← readAll scope args)
  | scope, .indexed f indices args => do
    let rs ← readAll scope args
    match (SmtLib.declaredIndexed f indices).bind (scope.items.lookup ·) with
    | some i => i.applyTo scope.binders rs
    | none =>
      let copies := if f = "tuple.update" then copies (.updater 0 0) rs
        else Dialect.copies f indices rs.length
      build (← Dialect.indexedBuilder f indices) rs copies
  | scope, .qualified f s args => do
    let rs ← readAll scope args
    match (symbolName f).bind (scope.items.lookup ·) with
    | some (.constructor ..) => do
      let i ← (SmtLib.declaredQualified f s).bind (scope.items.lookup ·)
      i.applyTo scope.binders rs
    | some i => do
      let r ← i.applyTo scope.binders rs
      if sort s = some r.sort then some r else none
    | none => build (← Dialect.qualifiedBuilder f (← sort s)) rs

def readAll : Scope → List Expr → Option (List Read)
  | _, [] => some []
  | scope, e :: es => do
    let r ← read scope e
    let rs ← readAll scope es
    some (r :: rs)

def readBindings : Scope → List (String × Expr) → Option (List (String × Read))
  | _, [] => some []
  | scope, (x, e) :: rest => do
    let name ← symbolName x
    let r ← read scope e
    let rs ← readBindings scope rest
    some ((name, r) :: rs)

end

def readAssertion (scope : Scope) : Expr → Option Read
  | .app f args => do readApplication Dialect.assertedBuilder scope f (← readAll scope args)
  | F => read scope F

/-- A declared symbol: its name in the file, and its name and sort in the Logos terms. -/
structure Constant where
  name : String
  id : native_String
  sort : SmtType
deriving DecidableEq

/-- The first query of a file. -/
structure Problem where
  constants : List Constant
  assertions : List SmtTerm
  /-- The size of the assertions, without sharing. -/
  size : Nat := 0

/-- Declare a symbol. Checkers name the symbols differently, so `naming` says how: it is given
how many were declared before, and the name in the file. -/
def declare (naming : Nat → String → native_String) (n : Nat) (name : String) (T : SmtType) :
    Option (Constant × Item) :=
  let id := naming n name
  if (__smtx_typeof (.UConst id T) = T ∧ T ≠ .None) ∧ reserved id = false then
    some (⟨name, id, T⟩, .value ⟨.UConst id T, T, [], 1⟩)
  else none

/-- `r` where a term of the sort `T` is declared. -/
def castRead (T : SmtType) (r : Read) : Option Read :=
  if T = castSort T r.sort then some { r with term := castTerm T r.sort r.term, sort := T } else none

def castReads : List SmtType → List Read → Option (List Read)
  | [], [] => some []
  | T :: Ts, r :: rs => do
    let r ← castRead T r
    let rs ← castReads Ts rs
    some (r :: rs)
  | _, _ => none

/-- Apply a defined function. -/
def applyDefined (items : List (String × Item)) (params : List String) (Ts : List SmtType)
    (T : SmtType) (body : Expr) (binders : List Variable) (args : List Read) : Option Read := do
  let args ← castReads Ts args
  castRead T (← read (Scope.replace { items, binders } .value (params.zip args)) body)

/-- A defined function. With no parameters, it is a name for its body. Its body must have the
sort declared even if the function is not used, so it is read once with samples. -/
def readFunction (items : List (String × Item)) (params : List String) (Ts : List SmtType)
    (T : SmtType) (body : Expr) : Option Item :=
  match params with
  | [] => (applyDefined items [] Ts T body [] []).map .term
  | params =>
    let samples := (params.zip Ts).map fun (x, T) =>
      (⟨.Var (native_string_lit x) T, T, [(native_string_lit x, T)], 1⟩ : Read)
    if (applyDefined items params Ts T body [] samples).isSome then
      some (.function params.length (applyDefined items params Ts T body))
    else none

/-- The operator `op` of a datatype, with `n` arguments. `g` builds the datatype's terms. -/
def operatorItem (g : SmtLib.DatatypeOp → Builder) (n : Nat) (op : SmtLib.DatatypeOp) : Item :=
  .function n fun _ args => build (g op) args (copies op args)

/-- Constructor `i`, which has `n` fields. With none, it is a name for its value, if it is
known which sort it is of. -/
def constructorItem (g : SmtLib.DatatypeOp → Builder) (n i : Nat) : Item :=
  match if n = 0 then build (g (.constructor i)) [] else none with
  | some r => .term r
  | none => operatorItem g n (.constructor i)

/-- The same under the constructor's own name. -/
def namedItem (g : SmtLib.DatatypeOp → Builder) (n i : Nat) : Item :=
  .constructor (if n = 0 then build (g (.constructor i)) [] else none) n fun _ args =>
    build (g (.constructor i)) args (copies (.constructor i) args)

/-- What `SmtLib.constructorEntries` brings into scope. -/
def constructorItems (g : SmtLib.DatatypeOp → Builder) (sorts : List (String × SmtType))
    (c : Constructor) (i : Nat) : Option (List (String × Item)) := do
  let name ← symbolName c.name
  let selectors ← SmtLib.paramNames c.fields
  let ascribed := sorts.map fun (x, T) =>
    (SmtLib.ascribedName name x, constructorItem (datatypeTerm T) c.fields.length i)
  let make := if c.inferred then namedItem g c.fields.length i
    else .constructor none c.fields.length fun _ _ => none
  some ((name, make) :: ascribed ++
    (SmtLib.testerName name, operatorItem g 1 (.tester i)) ::
    selectors.zipIdx.flatMap fun (s, j) =>
      [(s, operatorItem g 1 (.selector i j)),
        (SmtLib.updaterName s, operatorItem g 2 (.updater i j))])

def datatypeItems (block : List Datatype) : Option (List (String × Item)) := do
  let sorts ← SmtLib.Syntax.blockSorts block
  let items ← block.mapM fun d => do
    let x ← symbolName d.name
    let T ← sort (.datatype x sorts)
    let items ← d.constructors.zipIdx.mapM fun (c, i) =>
      constructorItems (datatypeTerm T) [(x, T)] c i
    some items.flatten
  some items.flatten

def instanceItems (block : List (Datatype × List Instance)) : Option (List (String × Item)) := do
  let items ← block.mapM fun (d, is) => do
    let Ts ← (is.map (·.sort)).mapM sort
    let items ← d.constructors.zipIdx.mapM fun (c, i) =>
      constructorItems (instanceTerm Ts) ((is.map (·.name)).zip Ts) c i
    some items.flatten
  some items.flatten

def readCommands (naming : Nat → String → native_String) :
    Nat → List (String × Item) → List Command → Option Problem
  | _, _, [] => none
  | _, _, .checkSat :: _ => some { constants := [], assertions := [] }
  | n, items, .declareConst x s :: rest => do
    let name ← symbolName x
    if (items.lookup name).isSome then none else
    let (c, item) ← declare naming n name (← sort s)
    let p ← readCommands naming (n + 1) ((name, item) :: items) rest
    some { p with constants := c :: p.constants }
  | n, items, .declareFun x args s :: rest => do
    let name ← symbolName x
    if (items.lookup name).isSome then none else
    let Ts ← args.mapM sort
    let (c, item) ← declare naming n name (Ts.foldr .FunType (← sort s))
    let p ← readCommands naming (n + 1) ((name, item) :: items) rest
    some { p with constants := c :: p.constants }
  | n, items, .defineFun f params s body :: rest => do
    let name ← symbolName f
    if (items.lookup name).isSome then none else
    let names ← SmtLib.paramNames params
    let item ← readFunction items names (← (params.map (·.2)).mapM sort) (← sort s) body
    readCommands naming n ((name, item) :: items) rest
  | n, items, .declareDatatypes block :: rest => do
    let new ← datatypeItems block
    let names := new.map (·.1)
    if names.any (fun x => (items.lookup x).isSome) ∨ ¬ names.Nodup then none else
    readCommands naming n (new.foldl (fun items i => i :: items) items) rest
  | n, items, .declareInstances block :: rest => do
    let new ← instanceItems block
    let names := new.map (·.1)
    if names.any (fun x => (items.lookup x).isSome) ∨ ¬ names.Nodup then none else
    readCommands naming n (new.foldl (fun items i => i :: items) items) rest
  | n, items, .assertion F :: rest => do
    let r ← readAssertion { items } F
    if r.sort ≠ .Bool then none else
    let p ← readCommands naming n items rest
    some { p with assertions := r.term :: p.assertions, size := r.size + p.size }
  | n, items, .setLogic _ :: rest | n, items, .setInfo .. :: rest
  | n, items, .setOption .. :: rest => readCommands naming n items rest
  | _, _, .declareSort .. :: _ | _, _, .defineSort .. :: _ | _, _, .exit :: _ => none

/-- No two constants have the same name and sort in the Logos terms. -/
def Distinct (cs : List Constant) : Prop :=
  cs.Pairwise fun a b => ¬(a.id = b.id ∧ a.sort = b.sort)

instance (cs : List Constant) : Decidable (Distinct cs) := by unfold Distinct; infer_instance

/-- Read the first query of a file, given the instances of its datatypes with parameters and of
its declared sorts that take sorts. -/
def readProblem (naming : Nat → String → native_String) (text : String) (instances : List Instance := []) :
    Option Problem := do
  let xs ← Lexer.readText .problem text
  let cs ← SmtLib.Syntax.problem xs
  let p ← readCommands naming 0 [] (← SmtLib.Syntax.resolve cs instances)
  if Distinct p.constants then some p else none

/-- How large a problem may be, with every `let` written out, for a checker to compare its
terms with these. A comparison does not see what terms share, and a small file with many nested
`let`s can stand for more than fits in memory. -/
def maxSize : Nat := 5000000

/-! ## Models that give the declared symbols their values -/

variable {M : SmtModel} {I : String → SmtValue} {D : List Constant}

/-- `W` is the model `M`, but its constants have the values that `I` gives them. Its
variables may have any values. -/
structure World (M : SmtModel) (I : String → SmtValue) (D : List Constant) (W : SmtModel) : Prop
    extends Near M W where
  constants : ∀ c ∈ D, native_model_lookup W c.id c.sort = I c.name

theorem World.push {W : SmtModel} (hW : World M I D W) (x : native_String) {T : SmtType}
    {v : SmtValue} (hT : __smtx_type_wf T = true) (hv : InSort M T v) :
    World M I D (native_model_push W x T v) where
  wf := model_total_typed_push hW.wf x T v hT hv.1 (by
    change __smtx_value_canonical _ v = true
    rw [hW.domain]
    exact hv.2)
  functions := hW.functions
  domain := hW.domain
  reserved s T' h := by
    rw [← hW.reserved s T' h]
    simp [native_model_lookup, native_model_push, model_key]
  constants c hc := by
    rw [← hW.constants c hc]
    simp [native_model_lookup, native_model_push, model_key]

theorem push_same (W : SmtModel) (x : native_String) (T : SmtType) (v : SmtValue) :
    native_model_var_lookup (native_model_push W x T v) x T = v := by
  simp [native_model_var_lookup, native_model_push]

theorem push_other (W : SmtModel) {x y : native_String} {T U : SmtType} (v : SmtValue)
    (h : (y, U) ≠ (x, T)) : native_model_var_lookup (native_model_push W x T v) y U =
      native_model_var_lookup W y U := by
  have : ¬(y = x ∧ U = T) := by simpa using h
  simp [native_model_var_lookup, native_model_push, this]

/-! ## The invariants of what is read -/

/-- The sort is right, and the value depends only on the free variables. -/
structure Read.Ok (M : SmtModel) (I : String → SmtValue) (D : List Constant) (r : Read) :
    Prop where
  sort : __smtx_typeof r.term = r.sort
  sorted : r.sort ≠ .None
  stable : ∀ {W W'}, World M I D W → World M I D W' →
    (∀ v ∈ r.free, native_model_var_lookup W v.1 v.2 = native_model_var_lookup W' v.1 v.2) →
    __smtx_model_eval W r.term = __smtx_model_eval W' r.term

/-- The values of some arguments. -/
noncomputable abbrev valuesOf (W : SmtModel) (rs : List Read) : List SmtValue :=
  rs.map fun r => __smtx_model_eval W r.term

/-- An item stands for the same thing as an entry of the environment. -/
inductive ItemOk (M : SmtModel) (I : String → SmtValue) (D : List Constant) (W : SmtModel) :
    Item → Entry (smt M) → Prop
  | value {r} : r.Ok M I D → ItemOk M I D W (.value r) (.val (__smtx_model_eval W r.term))
  | term {r g} : r.Ok M I D → g [] = some (__smtx_model_eval W r.term) →
      ItemOk M I D W (.term r) (.fn 0 g)
  | function {n body g} : (∀ {binders args r}, args.length = n → (∀ a ∈ args, a.Ok M I D) →
        body binders args = some r →
        r.Ok M I D ∧ ∀ {W'}, World M I D W' →
          g (valuesOf W' args) = some (__smtx_model_eval W' r.term)) →
      ItemOk M I D W (.function n body) (.fn n g)
  | constructor {value n body g} : (∀ {r}, value = some r →
        n = 0 ∧ r.Ok M I D ∧ ∀ {W}, World M I D W → g [] = some (__smtx_model_eval W r.term)) →
      ItemOk M I D W (.function n body) (.fn n g) →
      ItemOk M I D W (.constructor value n body) (.constructor n g)

/-- The names in scope, and what they stand for, are those of the environment. -/
def Related (M : SmtModel) (I : String → SmtValue) (D : List Constant) (W : SmtModel)
    (items : List (String × Item)) (ρ : Env (smt M)) : Prop :=
  ∀ x, Option.Rel (ItemOk M I D W) (items.lookup x) (ρ x)

theorem Related.bind {W : SmtModel} {items : List (String × Item)} {ρ : Env (smt M)}
    (h : Related M I D W items ρ) (x : String) {i : Item} {e : Entry (smt M)}
    (hi : ItemOk M I D W i e) : Related M I D W ((x, i) :: items) (ρ.bind x e) := by
  intro y
  by_cases hy : y = x
  · subst hy
    simpa [Env.bind] using Option.Rel.some hi
  · have : (y == x) = false := by simpa using hy
    simpa [Env.bind, hy, List.lookup_cons, this] using h y

theorem mem_freeOf {rs : List Read} {r : Read} (hr : r ∈ rs) {v : Variable} (hv : v ∈ r.free) :
    v ∈ freeOf rs := by
  rw [freeOf, List.mem_eraseDups]
  exact List.mem_flatMap.mpr ⟨r, hr, hv⟩

/-- Arguments whose free variables have the same values have the same values. -/
theorem valuesOf_stable {rs : List Read} (hrs : ∀ r ∈ rs, r.Ok M I D) {W W' : SmtModel}
    (hW : World M I D W) (hW' : World M I D W')
    (h : ∀ v ∈ freeOf rs, native_model_var_lookup W v.1 v.2 = native_model_var_lookup W' v.1 v.2) :
    valuesOf W rs = valuesOf W' rs :=
  List.map_congr_left fun r hr => (hrs r hr).stable hW hW' fun v hv => h v (mem_freeOf hr hv)

theorem Read.Ok.isTyped {r : Read} (h : r.Ok M I D) : typed r.term := by
  simpa [typed, h.sort] using h.sorted

/-! ## Operators and functions -/

theorem build_ok {f : Meaning} {g : Builder} (hfg : Builds M f g) {args : List Read} {r : Read}
    {copies : Nat} (hargs : ∀ a ∈ args, a.Ok M I D) (h : build g args copies = some r) :
    r.Ok M I D ∧ ∀ {W}, World M I D W →
      f.inModel M (valuesOf W args) = some (__smtx_model_eval W r.term) := by
  simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, h⟩ := h
  split at h <;> try contradiction
  rename_i hsample
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨t', ht', h⟩ := h
  split at h <;> try contradiction
  rename_i hT
  obtain rfl := Option.some.inj h
  have hsorts : args.map (·.sort) = sortsOf (args.map (·.term)) := by
    rw [sortsOf, List.map_map]
    exact List.map_congr_left fun a ha => (hargs a ha).sort.symm
  rw [hsorts] at ht ht' hsample
  have hsort : __smtx_typeof t = __smtx_typeof t' := by
    obtain ⟨u, hu, hTu⟩ := hfg.sort hsample.symm ht
    rw [ht'] at hu
    rw [← hTu, Option.some.inj hu]
  have htyped : typed t := by simpa [typed, hsort] using hT
  have heval : ∀ {W}, World M I D W →
      f M (valuesOf W args) = some (__smtx_model_eval W t) := by
    intro W hW
    have := hfg.eval hW.toNear (by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (hargs b hb).isTyped) ht
    simpa [valuesOf, List.map_map, Function.comp_def] using this
  refine ⟨⟨hsort, hT, ?_⟩, ?_⟩
  · intro W W' hW hW' hfree
    have := heval hW
    rw [valuesOf_stable hargs hW hW' hfree, heval hW'] at this
    exact (Option.some.inj this).symm
  · intro W hW
    rw [Meaning.inModel, heval hW]
    exact eval_value hW.wf htyped

private theorem eval_apply (W : SmtModel) {f : SmtTerm} (a : SmtTerm) (h : applicable f) :
    __smtx_model_eval W (.Apply f a) =
      __smtx_model_eval_apply W (__smtx_model_eval W f) (__smtx_model_eval W a) := by
  cases f <;> first | rfl | simp [applicable] at h

private theorem typeof_apply {f a : SmtTerm} {A B : SmtType} (h : applicable f)
    (hf : __smtx_typeof f = .FunType A B) (ha : __smtx_typeof a = A) (hA : A ≠ .None) :
    __smtx_typeof (.Apply f a) = B := by
  have : __smtx_typeof (.Apply f a) = __smtx_typeof_apply (__smtx_typeof f) (__smtx_typeof a) := by
    cases f <;> first | rfl | simp [applicable] at h
  rw [this, hf, ha]
  simp [__smtx_typeof_apply, __smtx_typeof_guard, native_ite, native_Teq, hA]

theorem applyAll_ok {args : List Read} : ∀ {f r : Read}, f.Ok M I D → (∀ a ∈ args, a.Ok M I D) →
    applyAll f args = some r →
    r.Ok M I D ∧ ∀ {W}, World M I D W →
      (smt M).apply (__smtx_model_eval W f.term) (valuesOf W args) =
        some (__smtx_model_eval W r.term) := by
  induction args with
  | nil =>
    intro f r hf _ h
    obtain rfl := Option.some.inj h
    exact ⟨hf, fun _ => rfl⟩
  | cons a rest ih =>
    intro f r hf hargs h
    simp only [applyAll] at h
    split at h <;> try contradiction
    rename_i A B hAB
    split at h <;> try contradiction
    rename_i hc
    obtain ⟨hA, hB, happ⟩ := hc
    have ha := hargs a (by simp)
    have hcast : ∀ {W}, World M I D W → __smtx_model_eval W (castTerm A a.sort a.term) =
        cast A (__smtx_model_eval W a.term) := by
      intro W hW
      rw [← ha.sort]
      exact cast_eval hW.wf A ha.isTyped
    have hsort : __smtx_typeof (castTerm A a.sort a.term) = A := by
      rw [← ha.sort, cast_sort, ha.sort]
      exact hA.symm
    have hA' : A ≠ .None := by
      rw [hA, castSort]
      split
      · simp
      · exact ha.sorted
    have hT : __smtx_typeof (.Apply f.term (castTerm A a.sort a.term)) = B :=
      typeof_apply happ (hf.sort.trans hAB) hsort hA'
    have hnew : Read.Ok M I D
        ⟨.Apply f.term (castTerm A a.sort a.term), B, freeOf [f, a], sizeOf [f, a]⟩ := by
      refine ⟨hT, hB, ?_⟩
      intro W W' hW hW' hfree
      simp only [eval_apply _ _ happ, hW.apply, hW'.apply, hcast hW, hcast hW']
      rw [hf.stable hW hW' fun v hv => hfree v (mem_freeOf (by simp) hv),
        ha.stable hW hW' fun v hv => hfree v (mem_freeOf (by simp) hv)]
    obtain ⟨hr, heval⟩ := ih hnew (fun b hb => hargs b (by simp [hb])) h
    refine ⟨hr, fun {W} hW => ?_⟩
    have := heval hW
    have hstep : applyOne M (__smtx_model_eval W f.term) (__smtx_model_eval W a.term) =
        some (__smtx_model_eval W (.Apply f.term (castTerm A a.sort a.term))) := by
      have hf' := (eval_type hW.wf hf.isTyped).trans (hf.sort.trans hAB)
      simp only [applyOne, hf', ← hcast hW, ← hW.apply, ← eval_apply _ _ happ]
      exact eval_value hW.wf (by simpa [typed, hT] using hB)
    simp only [smt, valuesOf, List.map_cons, List.foldlM_cons, hstep, Option.bind_eq_bind,
      Option.bind_some] at this ⊢
    exact this

/-! ## Names -/

theorem readAtom_ok {scope : Scope} {ρ : Env (smt M)} {W : SmtModel} {a : String} {r : Read}
    (hW : World M I D W) (hρ : Related M I D W scope.items ρ) (h : readAtom scope a = some r) :
    r.Ok M I D ∧ SmtLib.denoteAtom (smt M) ρ a = some (__smtx_model_eval W r.term) := by
  unfold readAtom at h
  unfold SmtLib.denoteAtom
  split at h
  · rename_i n hn
    obtain rfl := Option.some.inj h
    simp only [hn]
    exact ⟨⟨rfl, by simp, fun _ _ _ => rfl⟩, rfl⟩
  · rename_i hn
    simp only [hn]
    split at h
    · rename_i hs
      simp only [hs]
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨l, hl, t, ht, h⟩ := h
      split at h <;> try contradiction
      rename_i hT
      obtain rfl := Option.some.inj h
      have heval := literal_eval ht
      refine ⟨⟨rfl, hT, fun {W W'} _ _ _ => Option.some.inj ((heval W).symm.trans (heval W'))⟩, ?_⟩
      simp only [hl, smt, Option.bind_some, heval W]
      exact eval_value hW.wf (by simpa [typed] using hT)
    · rename_i x hs
      simp only [hs]
      have hx := hρ x
      split at h
      · rename_i r' hi
        obtain rfl := Option.some.inj h
        rw [hi] at hx
        cases he : ρ x with
        | none => rw [he] at hx; cases hx
        | some e =>
          rw [he] at hx
          cases hx with | some hx => cases hx with | value hr => exact ⟨hr, rfl⟩
      · rename_i r' hi
        obtain rfl := Option.some.inj h
        rw [hi] at hx
        cases he : ρ x with
        | none => rw [he] at hx; cases hx
        | some e =>
          rw [he] at hx
          cases hx with | some hx => cases hx with | term hr hg => exact ⟨hr, hg⟩
      · rename_i hi
        rw [hi] at hx
        cases he : ρ x with
        | none => rw [he] at hx; cases hx
        | some e =>
          rw [he] at hx
          cases hx with | some hx => cases hx with | constructor hv _ =>
            obtain ⟨rfl, hr, hg⟩ := hv h
            exact ⟨hr, hg hW⟩
      · contradiction
      · rename_i hi
        rw [hi] at hx
        cases he : ρ x with
        | some e => rw [he] at hx; cases hx
        | none =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨g, hg, h⟩ := h
          obtain ⟨f, hf, hfg⟩ := Dialect.builder_agrees hg M
          obtain ⟨hr, heval⟩ := build_ok hfg (by simp) h
          refine ⟨hr, ?_⟩
          simp only [smt, hf, Option.map_some, Option.bind_eq_bind, Option.bind_some]
          exact heval hW

theorem ItemOk.applyTo_ok {i : Item} {e : Entry (smt M)} {binders : List Variable} {W : SmtModel}
    {args : List Read} {r : Read} (hi : ItemOk M I D W i e) (hW : World M I D W)
    (hargs : ∀ a ∈ args, a.Ok M I D) (h : i.applyTo binders args = some r) :
    r.Ok M I D ∧ e.applyTo (smt M) (valuesOf W args) = some (__smtx_model_eval W r.term) := by
  cases hi with
  | value hr =>
    obtain ⟨hr, heval⟩ := applyAll_ok hr hargs h
    exact ⟨hr, heval hW⟩
  | term hr hv =>
    cases args with
    | nil =>
      obtain rfl := Option.some.inj h
      exact ⟨hr, (ite_eq_left rfl).trans hv⟩
    | cons => contradiction
  | function hb =>
    simp only [Item.applyTo] at h
    split at h <;> try contradiction
    rename_i hn
    obtain ⟨hr, heval⟩ := hb hn hargs h
    exact ⟨hr, (ite_eq_left ((List.length_map ..).trans hn)).trans (heval hW)⟩
  | constructor _ hf =>
    cases hf with | function hb =>
    simp only [Item.applyTo] at h
    split at h <;> try contradiction
    rename_i hn
    obtain ⟨hr, heval⟩ := hb hn hargs h
    exact ⟨hr, (ite_eq_left ((List.length_map ..).trans hn)).trans (heval hW)⟩

/-- The value of a term is one of its sort. -/
theorem Read.Ok.inSort {r : Read} {W : SmtModel} (hr : r.Ok M I D) (hW : World M I D W) :
    InSort M r.sort (__smtx_model_eval W r.term) := by
  have ht : typed r.term = true := by simpa [typed, hr.sort] using hr.sorted
  refine ⟨(eval_type hW.wf ht).trans hr.sort, ?_⟩
  rw [← hW.domain]
  exact model_eval_canonical W hW.wf r.term (by simpa [typed, term_has_non_none_type] using ht)

/-- A name that may not be there stands for the same in both scopes. -/
theorem Related.lookup {W : SmtModel} {items : List (String × Item)} {ρ : Env (smt M)}
    (h : Related M I D W items ρ) (x : Option String) :
    Option.Rel (ItemOk M I D W) (x.bind (items.lookup ·)) (x.bind ρ) := by
  cases x with
  | none => exact .none
  | some x => exact h x

theorem readApplication_ok {builder : String → Option Builder}
    (hb : ∀ {x g}, builder x = some g → ∀ M, ∃ f, operators.lookup x = some f ∧ Builds M f g)
    {scope : Scope} {ρ : Env (smt M)} {W : SmtModel} {f : String}
    {args : List Read} {r : Read} (hW : World M I D W) (hρ : Related M I D W scope.items ρ)
    (hargs : ∀ a ∈ args, a.Ok M I D) (h : readApplication builder scope f args = some r) :
    r.Ok M I D ∧
      SmtLib.applyName (smt M) ρ f (valuesOf W args) = some (__smtx_model_eval W r.term) := by
  simp only [readApplication, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hs, h⟩ := h
  simp only [SmtLib.applyName, hs, Option.bind_eq_bind, Option.bind_some]
  have hx := hρ x
  generalize scope.items.lookup x = i at hx h
  generalize ρ x = e at hx ⊢
  cases hx with
  | some hi => exact hi.applyTo_ok hW hargs h
  | none =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    obtain ⟨f, hf, hfg⟩ := hb hg M
    obtain ⟨hr, heval⟩ := build_ok hfg hargs h
    refine ⟨hr, ?_⟩
    simp only [smt, hf, Option.map_some, Option.bind_some]
    exact heval hW

theorem Scope.builder_agrees {scope : Scope} {x : String} {g : Builder} (h : scope.builder x = some g)
    (M : SmtModel) : ∃ f, operators.lookup x = some f ∧ Builds M f g := by
  unfold Scope.builder at h
  split at h
  · exact Dialect.outerBuilder_agrees h M
  · exact Dialect.builder_agrees h M

/-! ## Quantifiers -/

theorem sort_wf {s : SmtLib.Syntax.SortExpr} {T : SmtType} (h : sort s = some T) :
    __smtx_type_wf T = true := by
  simp only [sort, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨U, _, h⟩ := h
  split at h <;> simp_all

theorem wf_some {T : SmtType} (h : __smtx_type_wf T = true) : T ≠ .None := by
  rintro rfl
  simp [__smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec, native_and] at h

private theorem lookup_mem {α : Type} {x : String} {a : α} {xs : List (String × α)}
    (h : xs.lookup x = some a) : (x, a) ∈ xs := by
  obtain ⟨l, r, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

/-- Nothing in scope mentions the variable that `Scope.bind` picks, so giving it a value
changes nothing else. -/
theorem bind_related {scope inner : Scope} {ρ : Env (smt M)} {W : SmtModel} {x : String}
    {T : SmtType} {y : native_String} {v : SmtValue} (hW : World M I D W)
    (hρ : Related M I D W scope.items ρ) (hT : __smtx_type_wf T = true) (hv : InSort M T v)
    (h : scope.bind x T = some (y, inner)) :
    Related M I D (native_model_push W y T v) inner.items (ρ.bind x (.val v)) := by
  have hW' := hW.push y hT hv
  unfold Scope.bind at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨hvT, hfree⟩ := hc
  generalize scope.variableFor x T = w at *
  obtain ⟨y, U⟩ := w
  obtain rfl : U = T := hvT
  intro z
  by_cases hz : z = x
  · subst hz
    have hvar : Read.Ok M I D ⟨.Var y U, U, [(y, U)], 1⟩ := by
      refine ⟨?_, wf_some hT, ?_⟩
      · simp [__smtx_typeof, __smtx_typeof_guard_wf, native_ite, hT]
      · intro W W' _ _ h
        exact h (y, U) (by simp)
    have := ItemOk.value (W := native_model_push W y U v) hvar
    have he : __smtx_model_eval (native_model_push W y U v) (.Var y U) = v := push_same W y U v
    rw [he] at this
    simpa [Env.bind] using Option.Rel.some this
  · have hz' : (z == x) = false := by simpa using hz
    simp only [Env.bind, hz, ↓reduceIte, List.lookup_cons, hz']
    have hrel := hρ z
    cases hi : scope.items.lookup z with
    | none =>
      rw [hi] at hrel
      cases he : ρ z with
      | none => exact .none
      | some e => rw [he] at hrel; cases hrel
    | some i =>
      rw [hi] at hrel
      have hnot : (y, U) ∉ i.free := by
        have := List.all_eq_true.mp hfree _ (lookup_mem hi)
        simpa [hz] using this
      have hstable : ∀ {r : Read}, r.Ok M I D → r.free = i.free →
          __smtx_model_eval W r.term = __smtx_model_eval (native_model_push W y U v) r.term := by
        intro r hr hf
        exact hr.stable hW hW' fun u hu =>
          (push_other W v fun he => hnot (he ▸ hf ▸ hu)).symm
      cases he : ρ z with
      | none => rw [he] at hrel; cases hrel
      | some e =>
        rw [he] at hrel
        cases hrel with | some hrel =>
          refine .some ?_
          cases hrel with
          | value hr => rw [hstable hr rfl]; exact .value hr
          | term hr hg => rw [hstable hr rfl] at hg; exact .term hr hg
          | function hb => exact .function hb
          | constructor hv hf =>
            cases hf with | function hb =>
            exact .constructor hv (.function hb)

theorem bool_iff {p : Prop} {b : Bool} :
    (smt M).bool p = .Boolean b ↔ (p ↔ b = true) := by
  cases b <;> simp [smt]

/-- `quantifier` evaluates to whether the body is true for every value, or for some value. -/
theorem eval_quantifier {W : SmtModel} (hW : World M I D W) (x : native_String)
    (T : SmtType) (b : SmtTerm) :
    __smtx_model_eval W (quantifier x T b) = (smt M).bool (
      if Dialect.primitiveForall then ∀ v, InSort M T v →
        __smtx_model_eval (native_model_push W x T v) b = .Boolean true
      else ∃ v, InSort M T v ∧
        __smtx_model_eval (native_model_push W x T v) b = .Boolean true) := by
  have h : ∀ v, InSort M T v ↔
      __smtx_typeof_value v = T ∧ __smtx_value_canonical W.usortDom v = true := by
    intro v
    rw [hW.domain]
    rfl
  simp only [h, and_assoc, and_imp]
  unfold quantifier
  split <;> simp only [__smtx_model_eval] <;> split <;> rename_i h
  · exact (bool_iff.mpr (iff_of_true h rfl)).symm
  · exact (bool_iff.mpr (iff_of_false h (by simp))).symm
  · exact (bool_iff.mpr (iff_of_true h rfl)).symm
  · exact (bool_iff.mpr (iff_of_false h (by simp))).symm

/-- A quantifier and its dual. For each value, `Q` is what the body of the checker's quantifier is,
and `P` is what the body in the file is. -/
private theorem dual {S P Q : SmtValue → Prop} (universal primitive : Bool)
    (h : ∀ v, S v → (Q v ↔ (P v ↔ universal = primitive))) :
    ∃ b, (if universal then some ((smt M).bool (∀ v, S v → P v))
        else some ((smt M).bool (∃ v, S v ∧ P v))) = some (.Boolean b) ∧
      (smt M).bool (if primitive then ∀ v, S v → Q v else ∃ v, S v ∧ Q v) =
        .Boolean (b ^^ (universal != primitive)) := by
  classical
  have hall : (∀ v, S v → Q v) ↔ ∀ v, S v → (P v ↔ universal = primitive) :=
    forall_congr' fun v => imp_congr_right (h v)
  have hsome : (∃ v, S v ∧ Q v) ↔ ∃ v, S v ∧ (P v ↔ universal = primitive) :=
    exists_congr fun v => and_congr_right (h v)
  rw [hall, hsome]
  refine ⟨decide (if universal then ∀ v, S v → P v else ∃ v, S v ∧ P v), ?_, ?_⟩
  · split <;> exact congrArg some (bool_iff.mpr (by simp))
  · cases universal <;> cases primitive <;> exact bool_iff.mpr (by simp)

/-- What a quantifier's body must satisfy, and what the quantifier then does. One that is not
the checker's operator is read as the negation of the other one, so its term has the opposite
value. -/
def QuantifierOk (M : SmtModel) (I : String → SmtValue) (D : List Constant) (universal : Bool)
    (read : Scope → Option Read) (value : Env (smt M) → Option SmtValue) : Prop :=
  ∀ {scope ρ W r}, World M I D W → Related M I D W scope.items ρ → read scope = some r →
    r.Ok M I D ∧ r.sort = .Bool ∧
      ∃ b : Bool, value ρ = some (.Boolean b) ∧ __smtx_model_eval W r.term =
        .Boolean (b ^^ isDual universal)

theorem readQuantifier_ok {universal : Bool} {body : Scope → Option Read}
    {value : Env (smt M) → Option SmtValue} (h : QuantifierOk M I D universal body value)
    (vars : List SortedVar) :
    QuantifierOk M I D universal (fun scope => readQuantifier body scope vars)
      (fun ρ => SmtLib.quantify (smt M) universal value ρ vars) := by
  induction vars with
  | nil => exact h
  | cons xs rest ih =>
    obtain ⟨x, s⟩ := xs
    intro scope ρ W r hW hρ hr
    simp only [readQuantifier, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨T, hT, x', hx, ⟨y, inner⟩, hb, r', hr', hr⟩ := hr
    obtain rfl := Option.some.inj hr
    have hwf := sort_wf hT
    -- The body, with a value for the variable.
    have step : ∀ {v}, InSort M T v → r'.Ok M I D ∧ r'.sort = .Bool ∧
        ∃ b : Bool, SmtLib.quantify (smt M) universal value (ρ.bind x' (.val v)) rest =
            some (.Boolean b) ∧
          __smtx_model_eval (native_model_push W y T v) r'.term =
            .Boolean (b ^^ isDual universal) :=
      fun hv => ih (hW.push y hwf hv) (bind_related hW hρ hwf hv hb) hr'
    have hsome : InSort M T (W.values ⟨true, [], T⟩) :=
      ⟨hW.wf.1 _ _ _ hwf, hW.domain ▸ hW.wf.2.1 _ _ _ hwf⟩
    obtain ⟨hok, hbool, _⟩ := step hsome
    refine ⟨⟨?_, by simp, ?_⟩, rfl, ?_⟩
    · unfold quantifier
      split <;>
        simp [__smtx_typeof, hok.sort, hbool, __smtx_typeof_guard_wf, native_ite, native_Teq, hwf]
    · intro W W' hW hW' hfree
      have hbody : ∀ v, InSort M T v → __smtx_model_eval (native_model_push W y T v) r'.term =
          __smtx_model_eval (native_model_push W' y T v) r'.term := by
        intro v hv
        refine hok.stable (hW.push y hwf hv) (hW'.push y hwf hv) fun u hu => ?_
        by_cases he : u = (y, T)
        · subst he
          rw [push_same, push_same]
        · rw [push_other _ _ he, push_other _ _ he]
          exact hfree u (by simp [hu, he])
      have hall : (∀ v, InSort M T v →
            __smtx_model_eval (native_model_push W y T v) r'.term = .Boolean true) ↔
          ∀ v, InSort M T v →
            __smtx_model_eval (native_model_push W' y T v) r'.term = .Boolean true :=
        forall_congr' fun v => imp_congr_right fun hv => by rw [hbody v hv]
      have hsome : (∃ v, InSort M T v ∧
            __smtx_model_eval (native_model_push W y T v) r'.term = .Boolean true) ↔
          ∃ v, InSort M T v ∧
            __smtx_model_eval (native_model_push W' y T v) r'.term = .Boolean true :=
        exists_congr fun v => and_congr_right fun hv => by rw [hbody v hv]
      simp only [eval_quantifier hW, eval_quantifier hW', hall, hsome]
      rfl
    · simp only [SmtLib.quantify, hx, Option.bind_eq_bind, Option.bind_some,
        show (smt M).sort s = some T from hT, eval_quantifier hW]
      have inner : ∀ v, InSort M T v →
          (__smtx_model_eval (native_model_push W y T v) r'.term = .Boolean true ↔
          ((SmtLib.quantify (smt M) universal value (ρ.bind x' (.val v)) rest =
            some (smt M).true) ↔ universal = Dialect.primitiveForall)) := by
        intro v hv
        obtain ⟨_, _, b, hq, he⟩ := step hv
        rw [he, hq, isDual]
        have ht : (smt M).true = .Boolean true := bool_iff.mpr (by simp)
        have hb : (some (.Boolean b) : Option (smt M).Val) = some (smt M).true ↔ b = true := by
          rw [ht]
          exact ⟨fun h => by injection h with h; injection h, fun h => h ▸ rfl⟩
        rw [hb]
        cases b <;> cases universal <;> cases Dialect.primitiveForall <;> simp
      -- The body has a value, whatever the value of the variable.
      have hvalue : ¬(smt M).requires (∀ v, (smt M).inSort T v →
          (SmtLib.quantify (smt M) universal value (ρ.bind x' (.val v)) rest).isSome) = false := by
        refine fun h => @of_decide_eq_false _ (Classical.propDecidable _) h fun v hv => ?_
        obtain ⟨_, _, b, hq, _⟩ := step hv
        exact hq ▸ rfl
      exact (dual universal Dialect.primitiveForall inner).imp fun b h =>
        ⟨(ite_eq_right hvalue).trans h.1, h.2⟩

/-! ## Expressions -/

/-- Names that are replaced by terms stand for those terms' values. `item` and `entry` say
how: as a `let` binding or as an argument. -/
theorem replace_related {W : SmtModel} {item : Read → Item} {rs : List (String × Read)}
    {es : List (String × Entry (smt M))}
    (h : List.Forall₂ (fun r e => r.1 = e.1 ∧ ItemOk M I D W (item r.2) e.2) rs es) :
    ∀ {scope : Scope} {ρ : Env (smt M)}, Related M I D W scope.items ρ →
      Related M I D W (scope.replace item rs).items (ρ.bindEntries es) := by
  induction h with
  | nil => exact id
  | @cons r e rs es hre _ ih =>
    obtain ⟨x, r⟩ := r
    obtain ⟨y, e⟩ := e
    obtain ⟨rfl, hi⟩ := hre
    exact fun hρ => ih (hρ.bind x hi)

private theorem not_ok {r : Read} (h : r.Ok M I D) (hb : r.sort = .Bool) :
    Read.Ok M I D { r with term := .not r.term } := by
  refine ⟨?_, h.sorted, ?_⟩
  · simp [__smtx_typeof, h.sort, hb, native_ite, native_Teq]
  · intro W W' hW hW' hfree
    simp only [__smtx_model_eval, h.stable hW hW' hfree]

private theorem eval_boolean {r : Read} {W : SmtModel} (hW : World M I D W) (h : r.Ok M I D)
    (hb : r.sort = .Bool) : ∃ b, __smtx_model_eval W r.term = .Boolean b :=
  smt_model_eval_bool_is_boolean W hW.wf r.term (h.sort.trans hb)

private theorem eval_not {W : SmtModel} {t : SmtTerm} {b : Bool}
    (h : __smtx_model_eval W t = .Boolean b) : __smtx_model_eval W (.not t) = .Boolean !b := by
  simp only [__smtx_model_eval, h]
  rfl

private theorem notIf_ok {r : Read} (d : Bool) (h : r.Ok M I D) (hb : r.sort = .Bool) :
    (r.notIf d).Ok M I D ∧ (r.notIf d).sort = .Bool ∧ ∀ {W b},
      __smtx_model_eval W r.term = .Boolean b →
        __smtx_model_eval W (r.notIf d).term = .Boolean (b ^^ d) := by
  cases d with
  | false => exact ⟨h, hb, fun h => by simpa [Read.notIf] using h⟩
  | true => exact ⟨not_ok h hb, hb, fun h => by simpa [Read.notIf] using eval_not h⟩

/-- `forall` or `exists`, as the checker's operator or as its dual. -/
private theorem quantified_ok {universal : Bool} {vars : List SortedVar}
    {body : Scope → Option Read} {value : Env (smt M) → Option SmtValue}
    (hbody : ∀ {scope : Scope} {ρ : Env (smt M)} {W : SmtModel} {r : Read}, World M I D W →
      Related M I D W scope.items ρ → body scope = some r →
      r.Ok M I D ∧ value ρ = some (__smtx_model_eval W r.term))
    {scope : Scope} {ρ : Env (smt M)} {W : SmtModel} {r : Read} (hW : World M I D W)
    (hρ : Related M I D W scope.items ρ)
    (h : (readQuantifier (fun inner => (body inner).bind fun r =>
        if r.sort = .Bool then some (r.notIf (isDual universal)) else none)
      scope vars).bind (fun r => some (r.notIf (isDual universal))) = some r) :
    r.Ok M I D ∧
      SmtLib.quantify (smt M) universal value ρ vars = some (__smtx_model_eval W r.term) := by
  generalize hd : isDual universal = d at h
  obtain ⟨r', hr', h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  obtain ⟨hok, hb, b, hq, he⟩ := readQuantifier_ok (universal := universal) (value := value) (by
    intro scope ρ W r hW hρ hr
    obtain ⟨r', hr', hr⟩ := Option.bind_eq_some_iff.mp hr
    split at hr <;> try contradiction
    rename_i hb
    obtain rfl := Option.some.inj hr
    obtain ⟨hok, hv⟩ := hbody hW hρ hr'
    obtain ⟨b, he⟩ := eval_boolean hW hok hb
    obtain ⟨hok', hb', he'⟩ := notIf_ok d hok hb
    exact ⟨hok', hb', b, hv.trans (congrArg some he), hd ▸ he' he⟩) vars hW hρ hr'
  obtain ⟨hok', _, he'⟩ := notIf_ok d hok hb
  refine ⟨hok', hq.trans (congrArg some ?_)⟩
  rw [he' he, hd]
  cases b <;> cases d <;> rfl

mutual

/-- What an expression is read as has the value that the expression denotes. -/
theorem read_ok : ∀ (e : Expr) {scope : Scope} {ρ : Env (smt M)} {W : SmtModel} {r : Read},
    World M I D W → Related M I D W scope.items ρ → read scope e = some r →
    r.Ok M I D ∧ SmtLib.denote (smt M) ρ e = some (__smtx_model_eval W r.term)
  | .atom a, scope, ρ, W, r, hW, hρ, h => by
    simp only [read] at h
    simpa only [SmtLib.denote] using readAtom_ok hW hρ h
  | .letE bindings body, scope, ρ, W, r, hW, hρ, h => by
    simp only [read, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hrs, h⟩ := h
    obtain ⟨es, hes, hrel⟩ := readBindings_ok bindings hW hρ hrs
    obtain ⟨hr, hv⟩ := read_ok body hW (replace_related hrel hρ) h
    exact ⟨hr, by simp only [SmtLib.denote, hes, Option.bind_eq_bind, Option.bind_some]; exact hv⟩
  | .forallE vars body, scope, ρ, W, r, hW, hρ, h => by
    simp only [read] at h
    simp only [SmtLib.denote]
    exact quantified_ok (fun hW hρ hr => read_ok body hW hρ hr) hW hρ h
  | .existsE vars body, scope, ρ, W, r, hW, hρ, h => by
    simp only [read] at h
    simp only [SmtLib.denote]
    exact quantified_ok (fun hW hρ hr => read_ok body hW hρ hr) hW hρ h
  | .note body ps, scope, ρ, W, r, hW, hρ, h => by
    simp only [read, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r', hr, _, -, h⟩ := h
    obtain rfl := Option.some.inj h
    simpa only [SmtLib.denote] using read_ok body hW hρ hr
  | .app f args, scope, ρ, W, r, hW, hρ, h => by
    simp only [read, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hrs, h⟩ := h
    obtain ⟨hok, hv⟩ := readAll_ok args hW hρ hrs
    obtain ⟨hr, hv'⟩ := readApplication_ok Scope.builder_agrees hW hρ hok h
    exact ⟨hr, by simp only [SmtLib.denote, hv, Option.bind_eq_bind]; exact hv'⟩
  | .indexed f indices args, scope, ρ, W, r, hW, hρ, h => by
    simp only [read, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hrs, h⟩ := h
    obtain ⟨hok, hv⟩ := readAll_ok args hW hρ hrs
    have hx := hρ.lookup (SmtLib.declaredIndexed f indices)
    simp only [SmtLib.denote, hv, Option.bind_eq_bind]
    generalize (SmtLib.declaredIndexed f indices).bind (scope.items.lookup ·) = i at hx h
    generalize (SmtLib.declaredIndexed f indices).bind ρ = e at hx ⊢
    cases hx with
    | some hi => exact hi.applyTo_ok hW hok h
    | none =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      obtain ⟨m, hm, hmg⟩ := Dialect.indexedBuilder_agrees hg M
      obtain ⟨hr, hv'⟩ := build_ok hmg hok h
      exact ⟨hr, by
        simp only [show (smt M).indexed f indices =
          some (m.inModel M) from congrArg (Option.map _) hm]
        exact hv' hW⟩
  | .qualified f s args, scope, ρ, W, r, hW, hρ, h => by
    simp only [read, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hrs, h⟩ := h
    obtain ⟨hok, hv⟩ := readAll_ok args hW hρ hrs
    have hx := hρ.lookup (SmtLib.declaredQualified f s)
    have hy := hρ.lookup (symbolName f)
    simp only [SmtLib.denote, hv, Option.bind_eq_bind]
    generalize (symbolName f).bind (scope.items.lookup ·) = i at hy h
    generalize (symbolName f).bind ρ = e at hy ⊢
    -- What a name other than a constructor's stands for has the sort `s`.
    have other {i : Item} {e : Entry (smt M)} (hi : ItemOk M I D W i e)
        (h : ((i.applyTo scope.binders rs).bind fun r => if sort s = some r.sort then some r else none) =
          some r) : r.Ok M I D ∧ ((e.applyTo (smt M) (valuesOf W rs)).bind fun v =>
        ((smt M).sort s).bind fun ty =>
          @_root_.ite _ ((smt M).inSort ty v) (Classical.propDecidable _) (some v) none) =
          some (__smtx_model_eval W r.term) := by
      obtain ⟨r', h1, h2⟩ := Option.bind_eq_some_iff.mp h
      split at h2 <;> try contradiction
      rename_i hs
      obtain rfl := Option.some.inj h2
      obtain ⟨hr, he⟩ := hi.applyTo_ok hW hok h1
      refine ⟨hr, ?_⟩
      rw [he, show (smt M).sort s = some r'.sort from hs]
      exact ite_eq_left (hr.inSort hW)
    cases hy with
    | some hi =>
      cases hi with
      | value hr => exact other (.value hr) h
      | term hr hg => exact other (.term hr hg) h
      | function hb => exact other (.function hb) h
      | constructor hc hf =>
        dsimp only at h ⊢
        generalize (SmtLib.declaredQualified f s).bind (scope.items.lookup ·) = i at hx h
        generalize (SmtLib.declaredQualified f s).bind ρ = e at hx ⊢
        cases hx with
        | some hi => exact hi.applyTo_ok hW hok h
        | none => contradiction
    | none =>
      dsimp only at h ⊢
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨T, hT, g, hg, h⟩ := h
      obtain ⟨m, hm, hmg⟩ := Dialect.qualifiedBuilder_agrees hg M
      obtain ⟨hr, hv'⟩ := build_ok hmg hok h
      exact ⟨hr, by
        have hm' : (smt M).qualified f T = some (m.inModel M) := congrArg (Option.map _) hm
        simp only [show (smt M).sort s = some T from hT]
        change ((smt M).qualified f T).bind (fun o => o (valuesOf W rs)) = _
        rw [hm']
        exact hv' hW⟩

theorem readAll_ok : ∀ (es : List Expr) {scope : Scope} {ρ : Env (smt M)} {W : SmtModel}
    {rs : List Read}, World M I D W → Related M I D W scope.items ρ →
    readAll scope es = some rs →
    (∀ r ∈ rs, r.Ok M I D) ∧ SmtLib.denoteList (smt M) ρ es = some (valuesOf W rs)
  | [], scope, ρ, W, rs, _, _, h => by
    obtain rfl := Option.some.inj h
    exact ⟨by simp, rfl⟩
  | e :: es, scope, ρ, W, rs, hW, hρ, h => by
    simp only [readAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, rs', hrs, h⟩ := h
    obtain rfl := Option.some.inj h
    obtain ⟨hok, hv⟩ := read_ok e hW hρ hr
    obtain ⟨hoks, hvs⟩ := readAll_ok es hW hρ hrs
    refine ⟨by simpa using ⟨hok, hoks⟩, ?_⟩
    simp only [SmtLib.denoteList, hv, hvs, Option.bind_eq_bind]
    rfl

theorem readBindings_ok : ∀ (bs : List (String × Expr)) {scope : Scope} {ρ : Env (smt M)}
    {W : SmtModel} {rs : List (String × Read)}, World M I D W → Related M I D W scope.items ρ →
    readBindings scope bs = some rs →
    ∃ es, SmtLib.letBindings (smt M) ρ bs = some es ∧
      List.Forall₂ (fun r e => r.1 = e.1 ∧ ItemOk M I D W (.term r.2) e.2) rs es
  | [], scope, ρ, W, rs, _, _, h => by
    obtain rfl := Option.some.inj h
    exact ⟨[], rfl, .nil⟩
  | (x, e) :: bs, scope, ρ, W, rs, hW, hρ, h => by
    simp only [readBindings, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨name, hx, r, hr, rs', hrs, h⟩ := h
    obtain rfl := Option.some.inj h
    obtain ⟨hok, hv⟩ := read_ok e hW hρ hr
    obtain ⟨es, hes, hrel⟩ := readBindings_ok bs hW hρ hrs
    exact ⟨(name, .fn 0 fun _ => SmtLib.denote (smt M) ρ e) :: es,
      by simp only [SmtLib.letBindings, hx, hes, Option.bind_eq_bind, Option.bind_some],
      .cons ⟨rfl, .term hok hv⟩ hrel⟩

end

theorem readAssertion_ok {F : Expr} {scope : Scope} {ρ : Env (smt M)} {W : SmtModel} {r : Read}
    (hW : World M I D W) (hρ : Related M I D W scope.items ρ)
    (h : readAssertion scope F = some r) :
    r.Ok M I D ∧ SmtLib.denote (smt M) ρ F = some (__smtx_model_eval W r.term) := by
  unfold readAssertion at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hrs, h⟩ := h
    obtain ⟨hok, hv⟩ := readAll_ok _ hW hρ hrs
    obtain ⟨hr, hv'⟩ := readApplication_ok Dialect.assertedBuilder_agrees hW hρ hok h
    exact ⟨hr, by simp only [SmtLib.denote, hv, Option.bind_eq_bind]; exact hv'⟩
  · exact read_ok F hW hρ h

/-! ## Commands -/

theorem Related.isSome {W : SmtModel} {items : List (String × Item)} {ρ : Env (smt M)}
    (h : Related M I D W items ρ) (x : String) : (items.lookup x).isSome = (ρ x).isSome := by
  have := h x
  cases hi : items.lookup x <;> cases he : ρ x <;> rw [hi, he] at this <;>
    first | rfl | cases this

/-- The names in scope are those of the environment, whatever they stand for. -/
def SameNames (items : List (String × Item)) (ρ : Env (smt M)) : Prop :=
  ∀ x, (items.lookup x).isSome = (ρ x).isSome

theorem SameNames.bind {items : List (String × Item)} {ρ : Env (smt M)} (h : SameNames items ρ)
    (x : String) (i : Item) (e : Entry (smt M)) : SameNames ((x, i) :: items) (ρ.bind x e) := by
  intro y
  by_cases hy : y = x
  · simp [Env.bind, hy]
  · have : (y == x) = false := by simpa using hy
    simpa [Env.bind, hy, List.lookup_cons, this] using h y

theorem declare_ok {naming : Nat → String → native_String} {n : Nat} {name : String} {T : SmtType}
    {c : Constant} {i : Item} (h : declare naming n name T = some (c, i)) :
    c.name = name ∧ c.sort = T ∧ (reserved c.id = false ∧ __smtx_type_wf c.sort) ∧
      (c ∈ D → ∀ {W}, World M I D W → ItemOk M I D W i (.val (I name))) := by
  simp only [declare] at h
  split at h <;> try contradiction
  rename_i hc
  obtain ⟨hT, hid⟩ := hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have hwf : __smtx_type_wf T = true := by
    by_contra hn
    refine hT.2 (hT.1.symm.trans ?_)
    simp [__smtx_typeof, __smtx_typeof_guard_wf, native_ite, hn]
  refine ⟨rfl, rfl, ⟨hid, hwf⟩, fun hc W hW => ?_⟩
  have hv := hW.constants _ hc
  dsimp only at hv
  rw [← hv]
  exact .value ⟨hT.1, hT.2, fun {W W'} hW hW' _ =>
    (hW.constants _ hc).trans (hW'.constants _ hc).symm⟩

theorem sorts_mapM (ss : List SmtLib.Syntax.SortExpr) :
    SmtLib.sorts (smt M) ss = ss.mapM sort := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [SmtLib.sorts, ih, List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
    rfl

/-- What the file means, whatever the values of its constants: it has a meaning, and these
are the constants that must have values of their sorts. `P` is assumed of the names that
were in scope already. -/
structure CommandsOk (M : SmtModel) (I : String → SmtValue) (D : List Constant)
    (ρ : Env (smt M)) (P : Prop) (p : Problem) (r : Reading (smt M)) : Prop where
  sorted : r.sorted ↔ ∀ c ∈ p.constants, InSort M c.sort (I c.name)
  ids : ∀ c ∈ p.constants, reserved c.id = false ∧ __smtx_type_wf c.sort
  fresh : ∀ c ∈ p.constants, ρ c.name = none
  names : p.constants.Pairwise (·.name ≠ ·.name)
  assertions : P → p.constants ⊆ D → ∀ {W}, World M I D W →
    r.assertions = p.assertions.map fun t => some (__smtx_model_eval W t)

private theorem paramNames_nil {ps : List SortedVar} (h : SmtLib.paramNames ps = some []) :
    ps = [] := by
  cases ps with
  | nil => rfl
  | cons p ps => simp [SmtLib.paramNames, Option.bind_eq_some_iff] at h

/-- The arguments of a defined function, in the environment its body is read in. -/
private theorem arguments_related {W : SmtModel} (binders : List Variable) :
    ∀ (names : List String) {args : List Read} {replaced : List Variable}
      {items : List (String × Item)} {ρ : Env (smt M)}, Related M I D W items ρ →
      (∀ a ∈ args, a.Ok M I D) →
      Related M I D W (Scope.replace { items, binders, replaced } .value (names.zip args)).items
        (ρ.bindAll (names.zip (valuesOf W args))) := by
  intro names
  induction names with
  | nil => intro args replaced items ρ hρ _; exact hρ
  | cons x names ih =>
    intro args replaced items ρ hρ hargs
    cases args with
    | nil => exact hρ
    | cons a args =>
      exact ih (hρ.bind x (.value (hargs a (by simp)))) fun b hb => hargs b (by simp [hb])

/-! ### Defined functions -/

theorem castRead_ok {T : SmtType} {r r' : Read} (hr : r.Ok M I D)
    (h : castRead T r = some r') : r'.Ok M I D ∧ ∀ {W}, World M I D W →
      __smtx_model_eval W r'.term = cast T (__smtx_model_eval W r.term) := by
  unfold castRead at h
  split at h <;> try contradiction
  rename_i hT
  obtain rfl := Option.some.inj h
  have hcast : ∀ {W}, World M I D W → __smtx_model_eval W (castTerm T r.sort r.term) =
      cast T (__smtx_model_eval W r.term) := by
    intro W hW
    rw [← hr.sort]
    exact cast_eval hW.wf T hr.isTyped
  refine ⟨⟨?_, ?_, fun {W W'} hW hW' hfree => ?_⟩, hcast⟩
  · show __smtx_typeof (castTerm T r.sort r.term) = T
    rw [← hr.sort, cast_sort, hr.sort]
    exact hT.symm
  · show T ≠ .None
    rw [hT, castSort]
    split
    · simp
    · exact hr.sorted
  · show __smtx_model_eval W (castTerm T r.sort r.term) = __smtx_model_eval W' _
    rw [hcast hW, hcast hW', hr.stable hW hW' hfree]

theorem castReads_ok : ∀ {Ts : List SmtType} {rs rs' : List Read},
    (∀ r ∈ rs, r.Ok M I D) → castReads Ts rs = some rs' →
    (∀ r ∈ rs', r.Ok M I D) ∧ ∀ {W}, World M I D W →
      valuesOf W rs' = List.zipWith cast Ts (valuesOf W rs)
  | [], [], rs', _, h => by
    obtain rfl := Option.some.inj h
    exact ⟨by simp, fun _ => rfl⟩
  | T :: Ts, r :: rs, rs', hrs, h => by
    simp only [castReads, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, ht, ts, hts, h⟩ := h
    obtain rfl := Option.some.inj h
    obtain ⟨hok, hv⟩ := castRead_ok (hrs r (by simp)) ht
    obtain ⟨hoks, hvs⟩ := castReads_ok (fun a ha => hrs a (by simp [ha])) hts
    refine ⟨fun a ha => ?_, fun {W} hW => ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hok
      · exact hoks a ha
    · have := hvs hW
      simp only [valuesOf] at this
      simp only [valuesOf, List.map_cons, List.zipWith_cons_cons, hv hW, this]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [castReads] at h

theorem applyDefined_ok {items : List (String × Item)} {ρ : Env (smt M)}
    {names : List String} {Ts : List SmtType} {T : SmtType} {body : Expr}
    {binders : List Variable} {args : List Read} {r : Read}
    (hargs : ∀ a ∈ args, a.Ok M I D)
    (h : applyDefined items names Ts T body binders args = some r) :
    (∀ {W}, World M I D W → Related M I D W items ρ → r.Ok M I D ∧
      ∀ {W'}, World M I D W' → Related M I D W' items ρ →
        (SmtLib.denote (smt M) (ρ.bindAll (names.zip (List.zipWith (smt M).cast Ts
          (valuesOf W' args)))) body).map ((smt M).cast T) = some (__smtx_model_eval W' r.term)) := by
  intro W hW hρ
  simp only [applyDefined, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨args', ha, b, hb, h⟩ := h
  obtain ⟨hargs', hvs⟩ := castReads_ok hargs ha
  have go := fun {W} (hW : World M I D W) (hρ : Related M I D W items ρ) => read_ok body hW
    (arguments_related binders names hρ hargs') hb
  obtain ⟨hok, hv⟩ := castRead_ok (go hW hρ).1 h
  refine ⟨hok, fun {W'} hW' hρ' => ?_⟩
  have := (go hW' hρ').2
  rw [hvs hW'] at this
  exact (congrArg (Option.map (cast T)) this).trans (congrArg some (hv hW').symm)

/-- What a definition means, as `SmtLib.meaning` has it. -/
noncomputable abbrev meaningOf (M : SmtModel) (ρ : Env (smt M)) (names : List String)
    (Ts : List SmtType) (T : SmtType) (body : Expr) : List (smt M).Val → Option (smt M).Val :=
  fun args =>
    if args.length = names.length then
      (SmtLib.denote (smt M) (ρ.bindAll (names.zip (List.zipWith (smt M).cast Ts args)))
        body).map ((smt M).cast T) else none

theorem readFunction_ok {items : List (String × Item)} {ρ : Env (smt M)} {names : List String}
    {Ts : List SmtType} {T : SmtType} {body : Expr} {item : Item} {W : SmtModel}
    (hi : readFunction items names Ts T body = some item) (hW : World M I D W)
    (hρ : ∀ {W}, World M I D W → Related M I D W items ρ) :
    ItemOk M I D W item (.fn names.length (meaningOf M ρ names Ts T body)) := by
  cases names with
  | nil =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
    obtain ⟨hok, hv⟩ := applyDefined_ok (by simp) hr hW (hρ hW)
    exact .term hok (hv hW (hρ hW))
  | cons y names =>
    simp only [readFunction] at hi
    split at hi <;> try contradiction
    obtain rfl := Option.some.inj hi
    refine .function fun {binders args r} hn hargs hr => ?_
    obtain ⟨hok, hv⟩ := applyDefined_ok hargs hr hW (hρ hW)
    exact ⟨hok, fun {W'} hW' =>
      (ite_eq_left ((List.length_map ..).trans hn)).trans (hv hW' (hρ hW'))⟩

/-! ### Datatypes -/

/-- The same names, each standing for the same in every world. -/
def Brings (M : SmtModel) (I : String → SmtValue) (D : List Constant) :
    List (String × Item) → List (String × Entry (smt M)) → Prop :=
  List.Forall₂ fun i e => i.1 = e.1 ∧ ∀ {W}, World M I D W → ItemOk M I D W i.2 e.2

private theorem Brings.append {is is' : List (String × Item)} {es es' : List (String × Entry (smt M))}
    (h : Brings M I D is es) (h' : Brings M I D is' es') : Brings M I D (is ++ is') (es ++ es') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

private theorem mapM_brings {α : Type} {f : α → Option (List (String × Item))}
    {g : α → Option (List (String × Entry (smt M)))}
    (h : ∀ a {is}, f a = some is → ∃ es, g a = some es ∧ Brings M I D is es) :
    ∀ (as : List α) {iss}, as.mapM f = some iss →
      ∃ ess, as.mapM g = some ess ∧ Brings M I D iss.flatten ess.flatten
  | [], _, hs => by
    obtain rfl := Option.some.inj hs
    exact ⟨[], rfl, .nil⟩
  | a :: as, _, hs => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨is, hi, iss, his, hs⟩ := hs
    obtain rfl := Option.some.inj hs
    obtain ⟨es, he, hb⟩ := h a hi
    obtain ⟨ess, hes, hbs⟩ := mapM_brings h as his
    exact ⟨es :: ess, by simp [List.mapM_cons, he, hes], hb.append hbs⟩

/-- What a datatype's operators mean, and how their terms are built. -/
private abbrev OpsOk (M : SmtModel) (op : SmtLib.DatatypeOp → List (smt M).Val → Option (smt M).Val)
    (g : SmtLib.DatatypeOp → Builder) : Prop :=
  ∀ o, ∃ f : Meaning, op o = f.inModel M ∧ Builds M f (g o)

private theorem datatype_ops (T : SmtType) : OpsOk M ((smt M).datatypeOp T) (datatypeTerm T) :=
  fun o => ⟨_, rfl, datatype_agrees M T o⟩

private theorem instance_ops (Ts : List SmtType) :
    OpsOk M ((smt M).instanceOp Ts) (instanceTerm Ts) :=
  fun o => ⟨_, rfl, instance_agrees M Ts o⟩

variable {op : SmtLib.DatatypeOp → List (smt M).Val → Option (smt M).Val}
  {g : SmtLib.DatatypeOp → Builder}

private theorem operator_ok (h : OpsOk M op g) {o : SmtLib.DatatypeOp} {n : Nat} {W : SmtModel} :
    ItemOk M I D W (operatorItem g n o) (.fn n (op o)) := by
  obtain ⟨f, hf, hfg⟩ := h o
  rw [hf]
  exact .function fun _ hargs h => build_ok hfg hargs h

private theorem make_ok (h : OpsOk M op g) {n i : Nat} {W : SmtModel} (hW : World M I D W) :
    ItemOk M I D W (constructorItem g n i) (.fn n (op (.constructor i))) := by
  unfold constructorItem
  split
  · rename_i r hr
    split at hr <;> try contradiction
    rename_i hn
    obtain ⟨f, hf, hfg⟩ := h (.constructor i)
    obtain ⟨hok, hv⟩ := build_ok hfg (by simp) hr
    rw [hn, hf]
    exact .term hok (hv hW)
  · exact operator_ok h

private theorem named_ok (h : OpsOk M op g) {n i : Nat} {W : SmtModel} :
    ItemOk M I D W (namedItem g n i) (.constructor n (op (.constructor i))) := by
  refine .constructor (fun hr => ?_) (operator_ok h)
  split at hr <;> try contradiction
  rename_i hn
  obtain ⟨f, hf, hfg⟩ := h (.constructor i)
  obtain ⟨hok, hv⟩ := build_ok hfg (by simp) hr
  rw [hf]
  exact ⟨hn, hok, hv⟩

private theorem selectors_bring (h : OpsOk M op g) {i : Nat} : ∀ ss : List (String × Nat),
    Brings M I D (ss.flatMap fun (s, j) => [(s, operatorItem g 1 (.selector i j)),
        (SmtLib.updaterName s, operatorItem g 2 (.updater i j))])
      (ss.flatMap fun (s, j) => [(s, .fn 1 (op (.selector i j))),
        (SmtLib.updaterName s, .fn 2 (op (.updater i j)))])
  | [] => .nil
  | _ :: ss => .cons ⟨rfl, fun _ => operator_ok h⟩
      (.cons ⟨rfl, fun _ => operator_ok h⟩ (selectors_bring h ss))

private theorem ascribed_bring {name : String} {n i : Nat} : ∀ sorts : List (String × SmtType),
    Brings M I D (sorts.map fun (x, T) =>
        (SmtLib.ascribedName name x, constructorItem (datatypeTerm T) n i))
      (sorts.map fun (x, T) =>
        (SmtLib.ascribedName name x, .fn n ((smt M).datatypeOp T (.constructor i))))
  | [] => .nil
  | (_, T) :: sorts => .cons ⟨rfl, make_ok (datatype_ops T)⟩ (ascribed_bring sorts)

private theorem constructor_brings (hop : OpsOk M op g) {sorts : List (String × SmtType)}
    {c : Constructor} {i : Nat} {is : List (String × Item)}
    (h : constructorItems g sorts c i = some is) :
    ∃ es, SmtLib.constructorEntries (smt M) op sorts c i = some es ∧ Brings M I D is es := by
  simp only [constructorItems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨name, hname, selectors, hsel, h⟩ := h
  obtain rfl := Option.some.inj h
  simp only [SmtLib.constructorEntries, hname, hsel, Option.bind_eq_bind, Option.bind_some]
  have make {W : SmtModel} (hW : World M I D W) :
      ItemOk M I D W (if c.inferred then namedItem g c.fields.length i
        else .constructor none c.fields.length fun _ _ => none)
        (.constructor c.fields.length (if c.inferred then op (.constructor i) else fun _ => none)) := by
    split
    · exact named_ok hop
    · exact .constructor (fun h => nomatch h) (.function fun _ _ h => nomatch h)
  exact ⟨_, rfl, (Brings.append (.cons ⟨rfl, make⟩ (ascribed_bring sorts))
    (.cons ⟨rfl, fun _ => operator_ok hop⟩ (selectors_bring hop selectors.zipIdx)))⟩

private theorem constructors_bring (hop : OpsOk M op g) {sorts : List (String × SmtType)}
    (cs : List (Constructor × Nat)) {iss : List (List (String × Item))}
    (h : cs.mapM (fun (c, i) => constructorItems g sorts c i) = some iss) :
    ∃ ess, cs.mapM (fun (c, i) => SmtLib.constructorEntries (smt M) op sorts c i) = some ess ∧
      Brings M I D iss.flatten ess.flatten :=
  mapM_brings (fun _ _ h => constructor_brings hop h) cs h

theorem datatype_brings {block : List Datatype} {is : List (String × Item)}
    (h : datatypeItems block = some is) :
    ∃ es, SmtLib.datatypeEntries (smt M) block = some es ∧ Brings M I D is es := by
  simp only [datatypeItems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨sorts, hsorts, iss, his, h⟩ := h
  obtain rfl := Option.some.inj h
  obtain ⟨ess, hes, hb⟩ := mapM_brings (M := M) (I := I) (D := D)
    (g := fun d => do
      let x ← symbolName d.name
      let ty ← (smt M).sort (.datatype x sorts)
      let entries ← d.constructors.zipIdx.mapM fun (c, i) =>
        SmtLib.constructorEntries (smt M) ((smt M).datatypeOp ty) [(x, ty)] c i
      some entries.flatten) (by
    intro d is h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, T, hT, iss, his, h⟩ := h
    obtain rfl := Option.some.inj h
    obtain ⟨ess, hes, hb⟩ := constructors_bring (M := M) (I := I) (D := D) (datatype_ops T) _ his
    refine ⟨ess.flatten, ?_, hb⟩
    simp only [hx, show (smt M).sort (.datatype x sorts) = some T from hT, Option.bind_eq_bind,
      Option.bind_some]
    exact (congrArg (·.bind fun es => some (List.flatten es)) hes).trans rfl) _ his
  refine ⟨ess.flatten, ?_, hb⟩
  simp only [SmtLib.datatypeEntries, hsorts, Option.bind_eq_bind, Option.bind_some]
  exact (congrArg (·.bind fun es => some (List.flatten es)) hes).trans rfl

theorem instance_brings {block : List (Datatype × List Instance)}
    {is : List (String × Item)} (h : instanceItems block = some is) :
    ∃ es, SmtLib.instanceEntries (smt M) block = some es ∧ Brings M I D is es := by
  simp only [instanceItems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨iss, his, h⟩ := h
  obtain rfl := Option.some.inj h
  obtain ⟨ess, hes, hb⟩ := mapM_brings (M := M) (I := I) (D := D)
    (g := fun (d, is) => do
      let tys ← SmtLib.sorts (smt M) (is.map (·.sort))
      let entries ← d.constructors.zipIdx.mapM fun (c, i) =>
        SmtLib.constructorEntries (smt M) ((smt M).instanceOp tys) ((is.map (·.name)).zip tys) c i
      some entries.flatten) (by
    rintro ⟨d, is⟩ items h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨Ts, hTs, iss, his, h⟩ := h
    obtain rfl := Option.some.inj h
    obtain ⟨ess, hes, hb⟩ := constructors_bring (M := M) (I := I) (D := D) (instance_ops Ts) _ his
    refine ⟨ess.flatten, ?_, hb⟩
    rw [← sorts_mapM (M := M)] at hTs
    simp only [hTs, Option.bind_eq_bind]
    exact (congrArg (·.bind fun es => some (List.flatten es)) hes).trans rfl) _ his
  refine ⟨ess.flatten, ?_, hb⟩
  simp only [SmtLib.instanceEntries, Option.bind_eq_bind]
  exact (congrArg (·.bind fun es => some (List.flatten es)) hes).trans rfl

private theorem Brings.names {is : List (String × Item)} {es : List (String × Entry (smt M))}
    (h : Brings M I D is es) : is.map (·.1) = es.map (·.1) := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h.1, ih]

/-- Bring items into scope, in order. -/
abbrev bindItems (items new : List (String × Item)) : List (String × Item) :=
  new.foldl (fun items i => i :: items) items

private theorem Brings.same {new : List (String × Item)} {es : List (String × Entry (smt M))}
    (h : Brings M I D new es) : ∀ {items : List (String × Item)} {ρ : Env (smt M)},
    SameNames items ρ → SameNames (bindItems items new) (ρ.bindEntries es) := by
  induction h with
  | nil => exact fun h => h
  | @cons i e _ _ hi _ ih =>
    intro items ρ h
    obtain ⟨x, i⟩ := i
    obtain ⟨_, e⟩ := e
    obtain ⟨rfl, _⟩ := hi
    exact ih (h.bind x i e)

theorem Brings.related {W : SmtModel} (hW : World M I D W) {new : List (String × Item)}
    {es : List (String × Entry (smt M))} (h : Brings M I D new es) :
    ∀ {items : List (String × Item)} {ρ : Env (smt M)}, Related M I D W items ρ →
      Related M I D W (bindItems items new) (ρ.bindEntries es) := by
  induction h with
  | nil => exact fun h => h
  | @cons i e _ _ hi _ ih =>
    intro items ρ h
    obtain ⟨x, i⟩ := i
    obtain ⟨_, e⟩ := e
    obtain ⟨rfl, hi⟩ := hi
    exact ih (h.bind x (hi hW))

private theorem bindEntries_none : ∀ {es : List (String × Entry (smt M))} {ρ : Env (smt M)}
    {x : String}, ρ.bindEntries es x = none → ρ x = none
  | [], _, _, h => h
  | (y, e) :: es, ρ, x, h => by
    have := bindEntries_none (es := es) h
    by_cases hy : x = y <;> simp [Env.bind, hy] at this
    exact this

theorem readCommands_ok {naming : Nat → String → native_String} (cs : List Command) :
    ∀ {n : Nat} {items : List (String × Item)} {ρ : Env (smt M)} {p : Problem} {P : Prop},
      readCommands naming n items cs = some p → SameNames items ρ →
      (P → ∀ {W}, World M I D W → Related M I D W items ρ) →
      ∃ r, SmtLib.meaning (smt M) I ρ cs = some r ∧ CommandsOk M I D ρ P p r := by
  induction cs with
  | nil => intro n items ρ p P h; simp [readCommands] at h
  | cons c rest ih =>
    intro n items ρ p P h hnames hρ
    -- A symbol declared with the sort `T`.
    have declared : ∀ {name T k i p'} {ok : Prop}, declare naming n name T = some (k, i) →
        (items.lookup name).isSome = false →
        readCommands naming (n + 1) ((name, i) :: items) rest = some p' →
        p = { p' with constants := k :: p'.constants } → (ok ↔ InSort M T (I name)) →
        ∃ r, SmtLib.meaning (smt M) I (ρ.bind name (.val (I name))) rest = some r ∧
          CommandsOk M I D ρ P p { r with sorted := ok ∧ r.sorted } := by
      intro name T k i p' ok hd hnew hp' hp hok
      obtain ⟨hname, hsort, hid, hitem⟩ := declare_ok (I := I) (D := D) (M := M) hd
      subst hp
      obtain ⟨r, hr, hcs⟩ := ih (P := P ∧ k ∈ D) hp' (hnames.bind name i (.val (I name)))
        fun hP W hW => (hρ hP.1 hW).bind name (hitem hP.2 hW)
      have hother : ∀ c ∈ p'.constants, c.name ≠ name ∧ ρ c.name = none := by
        intro c hc
        have := hcs.fresh c hc
        by_cases h : c.name = name <;> simp [Env.bind, h] at this ⊢
        exact this
      refine ⟨r, hr, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hok, hcs.sorted, hname, hsort]
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hid
        · exact hcs.ids c hc
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · rw [hnames name] at hnew
          simpa [hname] using hnew
        · exact (hother c hc).2
      · exact List.pairwise_cons.mpr
          ⟨fun c hc => hname ▸ (hother c hc).1.symm, hcs.names⟩
      · intro hP hD
        exact hcs.assertions ⟨hP, hD (by simp)⟩ fun c hc => hD (List.mem_cons_of_mem _ hc)
    cases c with
    | declareConst x s =>
      simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨name, hx, h⟩ := h
      split at h <;> try contradiction
      rename_i hnew
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨T, hT, ⟨k, i⟩, hd, p', hp', h⟩ := h
      obtain ⟨r, hr, hcs⟩ := declared (ok := InSort M T (I name)) hd (Bool.eq_false_of_ne_true hnew) hp'
        (Option.some.inj h).symm Iff.rfl
      rw [hnames name] at hnew
      refine ⟨_, ?_, hcs⟩
      simp only [SmtLib.meaning, hx, hnew, show (smt M).sort s = some T from hT, hr,
        Option.bind_eq_bind, Option.bind_some]
      rfl
    | declareFun x args s =>
      simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨name, hx, h⟩ := h
      split at h <;> try contradiction
      rename_i hnew
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨Ts, hTs, T, hT, ⟨k, i⟩, hd, p', hp', h⟩ := h
      obtain ⟨r, hr, hcs⟩ := declared
        (ok := if Ts = [] then (smt M).inSort T (I name)
          else SmtLib.hasFunctionSort (smt M) (I name) Ts T) hd (Bool.eq_false_of_ne_true hnew) hp'
        (Option.some.inj h).symm (by
            split
            · subst_vars; exact Iff.rfl
            · exact Iff.rfl)
      rw [hnames name] at hnew
      rw [← sorts_mapM (M := M)] at hTs
      refine ⟨_, ?_, hcs⟩
      simp only [SmtLib.meaning, hx, hnew, hTs, show (smt M).sort s = some T from hT, hr,
        Option.bind_eq_bind, Option.bind_some]
      rfl
    | defineFun f params s body =>
      simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨name, hx, h⟩ := h
      split at h <;> try contradiction
      rename_i hnew
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨names, hps, Ts, hTs, T, hT, item, hi, hp⟩ := h
      let g := meaningOf M ρ names Ts T body
      have hitem : P → ∀ {W}, World M I D W → ItemOk M I D W item (.fn names.length g) :=
        fun hP _ hW => readFunction_ok hi hW (hρ hP)
      obtain ⟨r, hr, hcs⟩ := ih (P := P) hp (hnames.bind name item (.fn names.length g))
        fun hP W hW => (hρ hP hW).bind name (hitem hP hW)
      rw [hnames name] at hnew
      refine ⟨r, ?_, hcs.sorted, hcs.ids, fun c hc => ?_, hcs.names, hcs.assertions⟩
      rotate_left
      · have := hcs.fresh c hc
        by_cases h : c.name = name <;> simp [Env.bind, h] at this
        exact this
      rw [← sorts_mapM (M := M)] at hTs
      simp only [SmtLib.meaning, hx, hnew, hps, hTs, show (smt M).sort s = some T from hT,
        Option.bind_eq_bind, Option.bind_some]
      exact hr
    | declareDatatypes block =>
      simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨new, hnew, h⟩ := h
      split at h <;> try contradiction
      rename_i hfree
      obtain ⟨es, hes, hb⟩ := datatype_brings (M := M) (I := I) (D := D) hnew
      obtain ⟨r, hr, hcs⟩ := ih (P := P) h (hb.same hnames)
        fun hP W hW => hb.related hW (hρ hP hW)
      refine ⟨r, ?_, hcs.sorted, hcs.ids, fun c hc => bindEntries_none (hcs.fresh c hc),
        hcs.names, hcs.assertions⟩
      simp only [hnames _, hb.names] at hfree
      simp only [SmtLib.meaning, hes, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_right hfree]
      exact hr
    | declareInstances block =>
      simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨new, hnew, h⟩ := h
      split at h <;> try contradiction
      rename_i hfree
      obtain ⟨es, hes, hb⟩ := instance_brings (M := M) (I := I) (D := D) hnew
      obtain ⟨r, hr, hcs⟩ := ih (P := P) h (hb.same hnames)
        fun hP W hW => hb.related hW (hρ hP hW)
      refine ⟨r, ?_, hcs.sorted, hcs.ids, fun c hc => bindEntries_none (hcs.fresh c hc),
        hcs.names, hcs.assertions⟩
      simp only [hnames _, hb.names] at hfree
      simp only [SmtLib.meaning, hes, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_right hfree]
      exact hr
    | assertion F =>
      simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨t, ht, h⟩ := h
      split at h <;> try contradiction
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨p', hp', h⟩ := h
      obtain rfl := Option.some.inj h
      obtain ⟨r, hr, hcs⟩ := ih hp' hnames hρ
      refine ⟨{ r with assertions := SmtLib.denote (smt M) ρ F :: r.assertions }, ?_, ?_⟩
      · simp only [SmtLib.meaning, hr, Option.bind_eq_bind, Option.bind_some]
      · refine ⟨hcs.sorted, hcs.ids, hcs.fresh, hcs.names, fun hP hD W hW => ?_⟩
        have hv := (readAssertion_ok hW (hρ hP hW) ht).2
        simp only [List.map_cons, ← hcs.assertions hP hD hW]
        exact congrArg (· :: r.assertions) hv
    | setLogic l => exact ih h hnames hρ
    | setInfo k v => exact ih h hnames hρ
    | setOption k v => exact ih h hnames hρ
    | checkSat =>
      obtain rfl := Option.some.inj h
      exact ⟨⟨True, []⟩, rfl, by simp, by simp, by simp, .nil, fun _ _ _ _ => rfl⟩
    | declareSort x k => simp [readCommands] at h
    | defineSort x ps s => simp [readCommands] at h
    | exit => simp [readCommands] at h

/-! ## Texts -/

/-- `M`, with the constants `cs` given their values. -/
def withConstants (M : SmtModel) (I : String → SmtValue) (cs : List Constant) : SmtModel :=
  { M with values := fun key =>
      match cs.find? fun c => key = model_key c.id c.sort with
      | some c => I c.name
      | none => M.values key }

private theorem Distinct.eq : ∀ {cs : List Constant}, Distinct cs → ∀ {c d}, c ∈ cs → d ∈ cs →
    c.id = d.id → c.sort = d.sort → c = d := by
  intro cs h
  induction h with
  | nil => simp
  | @cons a cs ha _ ih =>
    intro c d hc hd hid hs
    rcases List.mem_cons.mp hc with rfl | hc' <;> rcases List.mem_cons.mp hd with rfl | hd'
    · rfl
    · exact absurd ⟨hid, hs⟩ (ha d hd')
    · exact absurd ⟨hid.symm, hs.symm⟩ (ha c hc')
    · exact ih hc' hd' hid hs

theorem withConstants_world (hM : model_wf M) (hD : Distinct D)
    (hids : ∀ c ∈ D, reserved c.id = false ∧ __smtx_type_wf c.sort)
    (hI : ∀ c ∈ D, InSort M c.sort (I c.name)) : World M I D (withConstants M I D) := by
  have hvalues : ∀ isVar s T, __smtx_type_wf T = true →
      InSort M T ((withConstants M I D).values ⟨isVar, s, T⟩) := by
    intro isVar s T hT
    simp only [withConstants]
    split
    · rename_i c hc
      have hkey := List.find?_some hc
      have := hI c (List.mem_of_find?_eq_some hc)
      simp only [model_key, SmtModelKey.mk.injEq, decide_eq_true_eq] at hkey
      rwa [hkey.2.2]
    · exact ⟨hM.1 _ _ _ hT, hM.2.1 _ _ _ hT⟩
  refine ⟨⟨⟨fun b s T h => (hvalues b s T h).1, fun b s T h => (hvalues b s T h).2,
    hM.2.2.1, hM.2.2.2⟩, rfl, rfl, ?_⟩, ?_⟩
  · intro s T hs
    simp only [native_model_lookup, withConstants]
    split
    · rename_i c hc
      have hkey := List.find?_some hc
      simp only [model_key, SmtModelKey.mk.injEq, decide_eq_true_eq] at hkey
      have hid := (hids c (List.mem_of_find?_eq_some hc)).1
      rw [← hkey.2.1, hs] at hid
      contradiction
    · rfl
  · intro c hc
    simp only [native_model_lookup, withConstants]
    split
    · rename_i d hd
      have hkey := List.find?_some hd
      simp only [model_key, SmtModelKey.mk.injEq, decide_eq_true_eq] at hkey
      rw [hD.eq hc (List.mem_of_find?_eq_some hd) hkey.2.1 hkey.2.2]
    · rename_i h
      have := List.find?_eq_none.mp h c hc
      simp at this

/-- What `readProblem` returns, given a model and values for the constants. -/
theorem readProblem_ok {naming : Nat → String → native_String} {text : String} {instances : List Instance}
    {p : Problem} (h : readProblem naming text instances = some p) :
    Distinct p.constants ∧ ∃ xs, Lexer.Reads .problem text.toList xs ∧
      ∀ (M : SmtModel) (I : String → SmtValue),
        ∃ r, SmtLib.problemMeaning (smt M) I .empty xs instances = some r ∧
          CommandsOk M I p.constants .empty True p r := by
  simp only [readProblem, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨xs, hxs, cs, hcs, cs', hcs', p', hp, h⟩ := h
  split at h <;> try contradiction
  rename_i hd
  obtain rfl := Option.some.inj h
  refine ⟨hd, xs, Lexer.readText_iff.mp hxs, fun M I => ?_⟩
  obtain ⟨r, hr, hok⟩ := readCommands_ok (M := M) (I := I) (D := p'.constants) (P := True)
    (ρ := .empty) cs' hp (fun _ => rfl) (fun _ _ _ _ => .none)
  exact ⟨r, by simp only [SmtLib.problemMeaning, hcs, hcs', Option.bind_some, hr], hok⟩

theorem names_eq : ∀ {cs : List Constant}, cs.Pairwise (·.name ≠ ·.name) →
    ∀ {c d}, c ∈ cs → d ∈ cs → c.name = d.name → c = d := by
  intro cs h
  induction h with
  | nil => simp
  | @cons a cs ha _ ih =>
    intro c d hc hd hn
    rcases List.mem_cons.mp hc with rfl | hc' <;> rcases List.mem_cons.mp hd with rfl | hd'
    · rfl
    · exact absurd hn (ha d hd')
    · exact absurd hn.symm (ha c hc')
    · exact ih hc' hd' hn

/-- If a model makes every assertion true, the text is satisfiable. -/
theorem satisfiableText {naming : Nat → String → native_String} {text : String} {instances : List Instance}
    {p : Problem} (h : readProblem naming text instances = some p) (hM : model_wf M)
    (ht : ∀ t ∈ p.assertions, __smtx_model_eval M t = .Boolean true) : SatisfiableText text := by
  obtain ⟨hd, xs, hxs, hp⟩ := readProblem_ok h
  -- Each symbol has the value that the model gives its constant.
  let I : String → SmtValue := fun x =>
    match p.constants.find? (·.name = x) with
    | some c => native_model_lookup M c.id c.sort
    | none => .NotValue
  obtain ⟨r, hr, hok⟩ := hp M I
  have hI : ∀ c ∈ p.constants, native_model_lookup M c.id c.sort = I c.name := by
    intro c hc
    simp only [I]
    split
    · rename_i d hd
      have hname : d.name = c.name := by simpa using List.find?_some hd
      rw [names_eq hok.names (List.mem_of_find?_eq_some hd) hc hname]
    · rename_i h
      simpa using List.find?_eq_none.mp h c hc
  have hW : World M I p.constants M := ⟨⟨hM, rfl, rfl, fun _ _ _ => rfl⟩, hI⟩
  refine ⟨inferInstance, xs, instances, hxs, M, hM, I, r, hr, hok.sorted.mpr fun c hc => ?_, fun v hv => ?_⟩
  · rw [← hI c hc]
    exact ⟨hM.1 _ _ _ (hok.ids c hc).2, hM.2.1 _ _ _ (hok.ids c hc).2⟩
  · rw [hok.assertions trivial (List.Subset.refl _) hW] at hv
    obtain ⟨t, htp, rfl⟩ := List.mem_map.mp hv
    rw [ht t htp]
    exact congrArg some (bool_iff.mpr (by simp)).symm

/-- If no model makes every assertion true, the text is unsatisfiable. -/
theorem unsatisfiableText {naming : Nat → String → native_String} {text : String} {instances : List Instance}
    {p : Problem} (h : readProblem naming text instances = some p)
    (hf : ∀ W, model_wf W → ¬∀ t ∈ p.assertions, __smtx_model_eval W t = .Boolean true) :
    UnsatisfiableText text := by
  obtain ⟨hd, xs, hxs, hp⟩ := readProblem_ok h
  refine ⟨inferInstance, xs, instances, hxs, fun M hM => ⟨fun I => ?_, ?_⟩⟩
  · obtain ⟨r, hr, hok⟩ := hp M I
    refine ⟨r, hr, fun hs v hv => ?_⟩
    have hW := withConstants_world hM hd hok.ids (hok.sorted.mp hs)
    rw [hok.assertions trivial (List.Subset.refl _) hW] at hv
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
    rfl
  · rintro ⟨I, r, hr, hs, htrue⟩
    obtain ⟨r', hr', hok⟩ := hp M I
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    have hW := withConstants_world hM hd hok.ids (hok.sorted.mp hs)
    refine hf _ hW.wf fun t ht => ?_
    rw [hok.assertions trivial (List.Subset.refl _) hW] at htrue
    have := Option.some.inj (htrue _ (List.mem_map_of_mem ht))
    simpa [SmtLib.Structure.true, smt] using this

end Noesis.LogosTheories
