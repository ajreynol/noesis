import Reader

/-!
# Definitions that are assertions

Kairos reads `(define-fun f ((x S)) T t)` as a declaration of `f` and the assertion
`(forall ((x S)) (= (f x) t))`, as Ethos does. In Noesis `f` is a name for a function, and
`(f a)` is read as `t` with `a` for `x`. Here we read a problem in Kairos's way.
-/

namespace Noesis.LogosTheories

set_option autoImplicit false
set_option linter.concreteInstances false

open Smtm SmtEval
open SmtLib (symbolName)
open SmtLib.Syntax (Expr Command Instance)

variable [Dialect]

/-- A defined symbol: the constant for it, and what it stands for. Its body has no defined
symbols. -/
structure Definition where
  constant : Constant
  params : List Variable
  result : SmtType
  body : SmtTerm

/-- A problem in which definitions are assertions. -/
structure Asserted where
  constants : List Constant := []
  definitions : List Definition := []
  assertions : List SmtTerm := []
  size : Nat := 0

/-- `(forall xs F)`, as `readQuantifier` writes it. -/
def forAll (xs : List Variable) (t : SmtTerm) : SmtTerm :=
  if xs.isEmpty then t else
  let not (t : SmtTerm) := if isDual true then .not t else t
  not (xs.foldr (fun x t => quantifier x.1 x.2 t) (not t))

/-- The variable `x` as a term. -/
def Variable.read (x : Variable) : Read := ⟨.Var x.1 x.2, x.2, [x], 1⟩

/-- A defined symbol as a constant. Its arguments are written as `applyDefined` writes them. -/
def constantItem (c : Constant) (Ts : List SmtType) : Item :=
  let f : Read := ⟨.UConst c.id c.sort, c.sort, [], 1⟩
  if Ts.isEmpty then .term f
  else .function Ts.length fun _ args => do applyAll f (← castReads Ts args)

/-- Read a definition. `items` stand for what they do in Noesis, and in `asserted` the defined
symbols are constants. -/
def readDefinition (items asserted : List (String × Item)) (c : Constant) (names : List String)
    (Ts : List SmtType) (T : SmtType) (body : Expr) : Option (Definition × Read) :=
  if names.length ≠ Ts.length then none else do
  let params := (names.zip Ts).map fun (x, T) => ((native_string_lit x, T) : Variable)
  let args := params.map Variable.read
  let inlined ← applyDefined items names Ts T body [] args
  let value ← applyDefined asserted names Ts T body [] args
  let f ← (constantItem c Ts).applyTo [] args
  some (⟨c, params, T, inlined.term⟩,
    { value with term := forAll params (.eq f.term value.term), size := f.size + value.size + 1 })

def readAsserted (naming : Nat → String → native_String) :
    Nat → (items asserted : List (String × Item)) → List Command → Option Asserted
  | _, _, _, [] => none
  | _, _, _, .checkSat :: _ => some {}
  | n, items, asserted, .declareConst x s :: rest => do
    let name ← symbolName x
    if (items.lookup name).isSome then none else
    let (c, item) ← declare naming n name (← sort s)
    let a ← readAsserted naming (n + 1) ((name, item) :: items) ((name, item) :: asserted) rest
    some { a with constants := c :: a.constants }
  | n, items, asserted, .declareFun x args s :: rest => do
    let name ← symbolName x
    if (items.lookup name).isSome then none else
    let Ts ← args.mapM sort
    let (c, item) ← declare naming n name (Ts.foldr .FunType (← sort s))
    let a ← readAsserted naming (n + 1) ((name, item) :: items) ((name, item) :: asserted) rest
    some { a with constants := c :: a.constants }
  | n, items, asserted, .defineFun f params s body :: rest => do
    let name ← symbolName f
    if (items.lookup name).isSome then none else
    let names ← SmtLib.paramNames params
    let Ts ← (params.map (·.2)).mapM sort
    let T ← sort s
    let item ← readFunction items names Ts T body
    let (c, _) ← declare naming n name (Ts.foldr .FunType T)
    let (d, r) ← readDefinition items asserted c names Ts T body
    let a ← readAsserted naming (n + 1) ((name, item) :: items)
      ((name, constantItem c Ts) :: asserted) rest
    some { a with
      definitions := d :: a.definitions
      assertions := r.term :: a.assertions
      size := r.size + a.size }
  | n, items, asserted, .declareDatatypes block :: rest => do
    let new ← datatypeItems block
    let names := new.map (·.1)
    if names.any (fun x => (items.lookup x).isSome) ∨ ¬ names.Nodup then none else
    let add := new.foldl (fun items i => i :: items)
    readAsserted naming n (add items) (add asserted) rest
  | n, items, asserted, .declareInstances block :: rest => do
    let new ← instanceItems block
    let names := new.map (·.1)
    if names.any (fun x => (items.lookup x).isSome) ∨ ¬ names.Nodup then none else
    let add := new.foldl (fun items i => i :: items)
    readAsserted naming n (add items) (add asserted) rest
  | n, items, asserted, .assertion F :: rest => do
    let r ← readAssertion { items := asserted } F
    if r.sort ≠ .Bool then none else
    let a ← readAsserted naming n items asserted rest
    some { a with assertions := r.term :: a.assertions, size := r.size + a.size }
  | n, items, asserted, .setLogic _ :: rest | n, items, asserted, .setInfo .. :: rest
  | n, items, asserted, .setOption .. :: rest => readAsserted naming n items asserted rest
  | _, _, _, .declareSort .. :: _ | _, _, _, .defineSort .. :: _ | _, _, _, .exit :: _ => none

/-! ## Terms that a richer model gives the same value -/

def isFunction : SmtType → Bool
  | .FunType .. => true
  | _ => false

/-- A constructor, applied to any number of arguments. -/
def isConstruction : SmtTerm → Bool
  | .DtCons .. => true
  | .Apply f _ => isConstruction f
  | _ => false

/-- The sort `r`, if a term is not a function. -/
def value (r : Option SmtType) : Option SmtType := if r = some .None then r else none

set_option linter.internalConstructors false in
set_option maxHeartbeats 2000000 in
/-- `t` uses functions only to apply them to all their arguments, and none of the symbols
`defined`. Then a model can be given more functions without changing the value of `t`. The
result is the sort of `t` if that is a sort of functions, and otherwise `None`. -/
def firstOrder (defined : native_String → Bool) : SmtTerm → Option SmtType
  | .UConst id T =>
    if defined id then none else
    if isFunction T then if __smtx_type_wf T then some T else none else some .None
  | .Var _ T => if isFunction T then none else some .None
  | .Apply (.DtSel s d i j) x =>
    let T := __smtx_ret_typeof_sel s d i j
    if isFunction T || !__smtx_type_wf (.FunType (.Datatype s d) T) then none
    else value (firstOrder defined x)
  | .Apply (.DtTester ..) x => value (firstOrder defined x)
  | .Apply f x => value (firstOrder defined x) *>
    match firstOrder defined f with
    | some (.FunType A B) =>
      if __smtx_typeof x = A then some (if isFunction B then B else .None) else none
    | some _ => if isConstruction f then some .None else none
    | none => none
  | .None | .Boolean _ | .Numeral _ | .Rational _ | .String _ | .Binary .. | .DtCons ..
  | .seq_empty _ | .set_empty _ | .re_allchar | .re_none | .re_all => some .None
  | .not a | ._at_purify a | .to_real a | .to_int a | .is_int a | .abs a | .uneg a
  | .int_pow2 a | .int_log2 a | .bvnot a | .bvneg a | .bvnego a | .str_len a | .str_rev a
  | .str_to_lower a | .str_to_upper a | .str_to_code a | .str_from_code a | .str_is_digit a
  | .str_to_int a | .str_from_int a | .str_to_re a | .re_mult a | .re_plus a | .re_opt a
  | .re_comp a | .seq_unit a | .set_singleton a | .ubv_to_int a | .sbv_to_int a =>
    value (firstOrder defined a)
  | .forall _ T a | .exists _ T a =>
    if isFunction T || !__smtx_type_wf T then none else value (firstOrder defined a)
  | .or a b | .and a b | .imp a b | .xor a b | .eq a b | .plus a b | .neg a b | .mult a b
  | .lt a b | .leq a b | .gt a b | .geq a b | .div a b | .mod a b | .divisible a b
  | .div_total a b | .mod_total a b | .select a b | .map_diff a b | .concat a b | .repeat a b
  | .bvand a b | .bvor a b | .bvnand a b | .bvnor a b | .bvxor a b | .bvxnor a b | .bvcomp a b
  | .bvadd a b | .bvmul a b | .bvudiv a b | .bvurem a b | .bvsub a b | .bvsdiv a b
  | .bvsrem a b | .bvsmod a b | .bvult a b | .bvule a b | .bvugt a b | .bvuge a b | .bvslt a b
  | .bvsle a b | .bvsgt a b | .bvsge a b | .bvshl a b | .bvlshr a b | .bvashr a b
  | .zero_extend a b | .sign_extend a b | .rotate_left a b | .rotate_right a b | .bvuaddo a b
  | .bvsaddo a b | .bvumulo a b | .bvsmulo a b | .bvusubo a b | .bvssubo a b | .bvsdivo a b
  | .str_concat a b | .str_contains a b | .str_at a b | .str_prefixof a b | .str_suffixof a b
  | .str_lt a b | .str_leq a b | .re_exp a b | .re_range a b | .re_concat a b | .re_inter a b
  | .re_union a b | .re_diff a b | .str_in_re a b | .seq_nth a b | .seq_diff a b
  | .set_union a b | .set_inter a b | .set_minus a b | .set_member a b | .set_subset a b
  | .qdiv a b | .qdiv_total a b | .int_to_bv a b =>
    value (firstOrder defined a) *> value (firstOrder defined b)
  | .ite a b c | .store a b c | .extract a b c | .str_substr a b c | .str_replace a b c
  | .str_indexof a b c | .str_update a b c | .str_replace_all a b c | .str_replace_re a b c
  | .str_replace_re_all a b c | .str_indexof_re a b c | .re_loop a b c
    => value (firstOrder defined a) *> value (firstOrder defined b) *> value (firstOrder defined c)
  | _ => none
termination_by structural t => t

/-! ## What is checked of a reading -/

/-- The sort of a function of the variables `xs`. -/
abbrev sortOf (xs : List Variable) (T : SmtType) : SmtType := (xs.map (·.2)).foldr .FunType T

def Definition.fits (d : Definition) : Bool :=
  d.constant.sort = sortOf d.params d.result && __smtx_type_wf d.constant.sort &&
    __smtx_typeof d.body = d.result && !reserved d.constant.id &&
    d.params.all (!isFunction ·.2) && d.params.Nodup

/-- The definition of the constant `id`, if it has one. -/
def Asserted.definition (a : Asserted) (id : native_String) : Option Definition :=
  a.definitions.find? (·.constant.id = id)

/-- What we need of a problem `p` and Kairos's way of reading it, `a`, for a model of `p` to give
one of `a`. -/
def Asserted.fits (a : Asserted) (p : Problem) : Bool :=
  let ok t := firstOrder (fun id => (a.definition id).isSome) t = some .None
  p.constants = a.constants &&
    ((a.constants ++ a.definitions.map (·.constant)).map (·.name)).Nodup &&
    (a.definitions.map (·.constant.id)).Nodup &&
    a.definitions.all (fun d => d.fits && ok d.body) && p.assertions.all fun t => ok t

/-- Read the first query of a file in Kairos's way. -/
def readAssertedProblem (naming : Nat → String → native_String) (text : String)
    (instances : List Instance := []) : Option Asserted := do
  let xs ← Lexer.readText .problem text
  let cs ← SmtLib.Syntax.problem xs
  readAsserted naming 0 [] [] (← SmtLib.Syntax.expandSorts cs instances)

/-- The names that `a` gives the constants. -/
def Asserted.naming (a : Asserted) (_ : Nat) (name : String) : native_String :=
  match (a.constants ++ a.definitions.map (·.constant)).find? (·.name = name) with
  | some c => c.id
  | none => []

end Noesis.LogosTheories
