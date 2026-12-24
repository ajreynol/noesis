import Theories
import Cpc.Proofs.TypePreservation.Full

/-!
# Building Logos terms

`builders` has the Logos term for each operator of `Theories.lean`: how CPC nests one
applied to many arguments, and where it casts an integer to a real. `Builds` says what we
prove of each. Here we prove it of each way to combine arguments, and in
`ReaderOperators.lean` of each operator.
-/

namespace Noesis.LogosTheories

set_option autoImplicit false
-- `Style` is an instance with no parameters, so it is given wherever it is needed.
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

open Smtm SmtEval
open SmtLib (Literal symbolName literalValue)

/-! ## Terms -/

/-- An operator's term, given the sorts and the terms of its arguments. -/
abbrev Builder := List SmtType → List SmtTerm → Option SmtTerm

def constantTerm (t : SmtTerm) : Builder := fun _ => fun | [] => some t | _ => none

def unaryTerm (f : SmtTerm → SmtTerm) : Builder := fun _ => fun | [a] => some (f a) | _ => none

/-- A unary operator whose term depends on the sort of its argument. -/
def sortedTerm (f : SmtType → SmtTerm → SmtTerm) : Builder := fun
  | [T], [a] => some (f T a)
  | _, _ => none

def binaryTerm (f : SmtTerm → SmtTerm → SmtTerm) : Builder := fun _ => fun
  | [a, b] => some (f a b)
  | _ => none

def ternaryTerm (f : SmtTerm → SmtTerm → SmtTerm → SmtTerm) : Builder := fun _ => fun
  | [a, b, c] => some (f a b c)
  | _ => none

def leftTerm (f : SmtTerm → SmtTerm → SmtTerm) : Builder := fun _ => leftAssoc f

def rightTerm (f : SmtTerm → SmtTerm → SmtTerm) : Builder := fun _ => rightAssoc f

def chainTerm (f : SmtTerm → SmtTerm → SmtTerm) : Builder :=
  fun _ => chainable f .and (.Boolean true)

def pairwiseTerm (f : SmtTerm → SmtTerm → SmtTerm) : Builder :=
  fun _ => pairwise f .and (.Boolean true)

/-- Where checkers differ in the terms they read, though not in what the terms mean. -/
class Style where
  /-- `(- 1)` for a real is the constant -1.0, not the opposite of 1.0. -/
  negativeConstants : Bool
  /-- `(and p)` is `p`, not `(and p true)`, and the same for `or`, `+` and `*`. -/
  dropsUnits : Bool
  /-- Where an integer term is used as a real, its numerals become reals: `(+ x 1)` is
  `(+ (to_real x) 1.0)`, not `(to_real (+ x 1))`. -/
  castsInside : Bool

variable [Style]

def naryTerm (f : SmtTerm → SmtTerm → SmtTerm) (unit : SmtType → SmtTerm) : Builder := fun
  | T :: _, ts => withUnit f (fun _ => unit T) ts
  | _, _ => none

/-- One argument of sort `T`. The term `one A a` applies the operator to `a` and its unit. -/
def orOneTerm (T : SmtType → Bool) (one : SmtType → SmtTerm → SmtTerm) (f : Builder) : Builder := fun
  | [A], [a] => if T A then some (if Style.dropsUnits then a else one A a) else none
  | Ts, ts => f Ts ts

/-- Whether a numeral is written in `t`, under arithmetic operators only. A sum or a product
ends with its unit, which is not written. -/
def hasNumeral : SmtTerm → Bool
  | .Numeral _ => true
  | .uneg a | .abs a => hasNumeral a
  | .neg a b | .ite _ a b => hasNumeral a || hasNumeral b
  | .plus a b | .mult a b => hasNumeral a || (if b matches .Numeral _ then false else hasNumeral b)
  | _ => false

/-- An integer term as a real. Its numerals become reals where they are, as Telos and cvc5
read them. -/
def realOf (t : SmtTerm) : SmtTerm :=
  match t with
  | .Numeral n => .Rational n
  | .uneg (.Numeral n) => if Style.negativeConstants then .Rational (-n : Int) else .uneg (.Rational n)
  | .uneg a => if hasNumeral a then .uneg (realOf a) else .to_real t
  | .abs a => if hasNumeral a then .abs (realOf a) else .to_real t
  | .neg a b => if hasNumeral a || hasNumeral b then .neg (realOf a) (realOf b) else .to_real t
  | .ite c a b => if hasNumeral a || hasNumeral b then .ite c (realOf a) (realOf b) else .to_real t
  | .plus a b => if hasNumeral t then .plus (realOf a) (rest b) else .to_real t
  | .mult a b => if hasNumeral t then .mult (realOf a) (rest b) else .to_real t
  | t => .to_real t
where
  /-- The rest of a sum or a product, some of whose terms have a numeral. -/
  rest (t : SmtTerm) : SmtTerm :=
    match t with
    | .plus a b => .plus (realOf a) (rest b)
    | .mult a b => .mult (realOf a) (rest b)
    | .Numeral n => .Rational n
    | t => .to_real t

/-- An integer term as a real. Only a term that is a numeral becomes another one. -/
def asReal : SmtTerm → SmtTerm
  | .Numeral n => .Rational n
  | t => .to_real t

def toRealTerm (T : SmtType) (t : SmtTerm) : SmtTerm :=
  if T = .Int then if Style.castsInside then realOf t else asReal t else t

/-- A term of sort `S` where one of sort `T` is needed. -/
def castTerm (T S : SmtType) (t : SmtTerm) : SmtTerm := if T = .Real then toRealTerm S t else t

/-- The sort of `castTerm T S t`. -/
def castSort (T S : SmtType) : SmtType := if T = .Real ∧ S = .Int then .Real else S

def selectTerm : Builder := fun
  | [.Map T _, I], [a, i] => some (.select a (castTerm T I i))
  | _, _ => none

def storeTerm : Builder := fun
  | [.Map T U, I, E], [a, i, e] => some (.store a (castTerm T I i) (castTerm U E e))
  | _, _ => none

def toReals : List SmtType → List SmtTerm → List SmtTerm := List.zipWith toRealTerm

def arithTerm (f : Builder) : Builder := fun Ts ts =>
  if Ts.any (· = .Real) then f (Ts.map fun T => if T = .Int then .Real else T) (toReals Ts ts)
  else f Ts ts

def iteTerm : Builder := fun
  | _ :: Ts, c :: ts => arithTerm (binaryTerm (.ite c)) Ts ts
  | _, _ => none

def minusTerm : Builder := fun _ => fun
  | [a] => some (.uneg a)
  | ts => leftAssoc .neg ts

def bitsTerm (n : Nat → Int) : SmtType → SmtTerm
  | .BitVec w => .Binary w (n w)
  | _ => .None

def numberTerm (n : Int) : SmtType → SmtTerm
  | .Int => .Numeral n
  | .Real => .Rational n
  | _ => .None

/-- The empty string is written as a string. -/
def emptySeqTerm : SmtType → SmtTerm
  | .Seq .Char => .String []
  | .Seq T => .seq_empty T
  | _ => .None

def emptySetTerm : SmtType → SmtTerm
  | .Set T => .set_empty T
  | _ => .None

def chooseTerm (T : SmtType) (s : SmtTerm) : SmtTerm := .map_diff s (emptySetTerm T)

/-- Read each field's term where its sort is needed. -/
def castAll : List SmtType → List SmtType → List SmtTerm → List SmtTerm
  | F :: Fs, T :: Ts, t :: ts => castTerm F T t :: castAll Fs Ts ts
  | _, _, _ => []

def ofSortTerm (T : SmtType) (f : SmtTerm → SmtTerm) : Builder := fun
  | [A], [a] => if A = T then some (f a) else none
  | _, _ => none

def updateFields (x : native_String) (block : SmtDatatypeDecl) (i j : Nat) (t u : SmtTerm) :
    List SmtTerm :=
  (List.range (fieldSorts x block i).length).map fun k =>
    if k = j then u else .Apply (.DtSel x block i k) t

def updateTerm (x : native_String) (block : SmtDatatypeDecl) (i j : Nat) : Builder := fun
  | [T, U], [t, u] =>
    if T = .Datatype x block ∧ (fieldSorts x block i)[j]? = some U then
      some (.ite (.Apply (.DtTester x block i) t)
        ((updateFields x block i j t u).foldl .Apply (.DtCons x block i)) t)
    else none
  | _, _ => none

def datatypeTerm : SmtType → SmtLib.DatatypeOp → Builder
  | .Datatype x block, .constructor i => fun Ts ts =>
    let sorts := fieldSorts x block i
    if ts.length = sorts.length then
      some ((castAll sorts Ts ts).foldl .Apply (.DtCons x block i))
    else none
  | .Datatype x block, .tester i => ofSortTerm (.Datatype x block) (.Apply (.DtTester x block i))
  | .Datatype x block, .selector i j =>
    ofSortTerm (.Datatype x block) (.Apply (.DtSel x block i j))
  | .Datatype x block, .updater i j => updateTerm x block i j
  | _, _ => fun _ _ => none

def instanceTerm (Ts : List SmtType) (op : SmtLib.DatatypeOp) : Builder := fun Us ts =>
  match Ts.filter (usable op Us) with
  | [T] => datatypeTerm T op Us ts
  | _ => none

/-- Logos adds a component to a tuple at a time. The new tuple selects the others from the old
one, so a tuple of `n` components has more than `(n - 1)!` terms. -/
def tupleTerm : List SmtType → List SmtTerm → SmtTerm
  | T :: Ts, t :: ts =>
    let rest := tupleTerm Ts ts
    ((List.range Ts.length).map fun k => .Apply (.DtSel tupleName (tupleBlock Ts) 0 k) rest).foldl
      .Apply (.Apply (.DtCons tupleName (tupleBlock (T :: Ts)) 0) t)
  | _, _ => .DtCons tupleName (tupleBlock []) 0

/-- The most components that `(tuple ...)` is read with. -/
def maxComponents : Nat := 9

def newTupleTerm : Builder := fun Ts ts =>
  if ts.isEmpty ∨ maxComponents < ts.length then none else some (tupleTerm Ts ts)

def ofTupleTerm (i : Nat) (op : SmtLib.DatatypeOp) : Builder := fun Us ts =>
  match Us.head? with
  | some (.Datatype x block) =>
    if x = tupleName ∧ i < (fieldSorts x block 0).length then
      datatypeTerm (.Datatype x block) op Us ts
    else none
  | _ => none

/-- The terms of `operators`, in the same order. -/
def builders : List (String × Builder) := [
  ("true", constantTerm (.Boolean true)),
  ("false", constantTerm (.Boolean false)),
  ("not", unaryTerm .not),
  ("and", orOneTerm isBool (fun _ a => .and a (.Boolean true)) (naryTerm .and fun _ => .Boolean true)),
  ("or", orOneTerm isBool (fun _ a => .or a (.Boolean false)) (naryTerm .or fun _ => .Boolean false)),
  ("=>", rightTerm .imp),
  ("xor", leftTerm .xor),
  ("=", arithTerm (chainTerm .eq)),
  ("distinct", arithTerm (pairwiseTerm fun a b => .not (.eq a b))),
  ("ite", iteTerm),
  ("+", orOneTerm isNumber (fun A a => .plus a (numberTerm 0 A)) (arithTerm (naryTerm .plus (numberTerm 0)))),
  ("*", orOneTerm isNumber (fun A a => .mult a (numberTerm 1 A)) (arithTerm (naryTerm .mult (numberTerm 1)))),
  ("-", arithTerm minusTerm),
  ("<", arithTerm (chainTerm .lt)),
  ("<=", arithTerm (chainTerm .leq)),
  (">", arithTerm (chainTerm .gt)),
  (">=", arithTerm (chainTerm .geq)),
  ("/", fun Ts ts => leftAssoc .qdiv (toReals Ts ts)),
  ("div", leftTerm .div),
  ("mod", binaryTerm .mod),
  ("div_total", binaryTerm .div_total),
  ("mod_total", binaryTerm .mod_total),
  ("/_total", binaryTerm .qdiv_total),
  ("abs", unaryTerm .abs),
  ("to_real", sortedTerm fun T a => if T = .Real then a else .to_real a),
  ("to_int", unaryTerm .to_int),
  ("is_int", unaryTerm .is_int),
  ("int.pow2", unaryTerm .int_pow2),
  ("int.log2", unaryTerm .int_log2),
  ("int.ispow2", unaryTerm fun a => .and (.geq a (.Numeral 0)) (.eq a (.int_pow2 (.int_log2 a)))),
  ("select", selectTerm),
  ("store", storeTerm),
  ("concat", naryTerm .concat fun _ => .Binary 0 0),
  ("bvnot", unaryTerm .bvnot),
  ("bvneg", unaryTerm .bvneg),
  ("bvand", naryTerm .bvand (bitsTerm fun w => 2 ^ w - 1)),
  ("bvor", naryTerm .bvor (bitsTerm fun _ => 0)),
  ("bvxor", naryTerm .bvxor (bitsTerm fun _ => 0)),
  ("bvadd", naryTerm .bvadd (bitsTerm fun _ => 0)),
  ("bvmul", naryTerm .bvmul (bitsTerm fun w => 1 % 2 ^ w)),
  ("bvnand", binaryTerm .bvnand),
  ("bvnor", binaryTerm .bvnor),
  ("bvxnor", binaryTerm .bvxnor),
  ("bvcomp", binaryTerm .bvcomp),
  ("bvsub", binaryTerm .bvsub),
  ("bvudiv", binaryTerm .bvudiv),
  ("bvurem", binaryTerm .bvurem),
  ("bvsdiv", binaryTerm .bvsdiv),
  ("bvsrem", binaryTerm .bvsrem),
  ("bvsmod", binaryTerm .bvsmod),
  ("bvshl", binaryTerm .bvshl),
  ("bvlshr", binaryTerm .bvlshr),
  ("bvashr", binaryTerm .bvashr),
  ("bvule", binaryTerm .bvule),
  ("bvugt", binaryTerm .bvugt),
  ("bvuge", binaryTerm .bvuge),
  ("bvslt", binaryTerm .bvslt),
  ("bvsle", binaryTerm .bvsle),
  ("bvsgt", binaryTerm .bvsgt),
  ("bvsge", binaryTerm .bvsge),
  ("bvuaddo", binaryTerm .bvuaddo),
  ("bvsaddo", binaryTerm .bvsaddo),
  ("bvumulo", binaryTerm .bvumulo),
  ("bvsmulo", binaryTerm .bvsmulo),
  ("bvusubo", binaryTerm .bvusubo),
  ("bvssubo", binaryTerm .bvssubo),
  ("bvsdivo", binaryTerm .bvsdivo),
  ("bvult", chainTerm .bvult),
  ("bvnego", unaryTerm .bvnego),
  ("bvultbv", binaryTerm fun a b => .ite (.bvult a b) (.Binary 1 1) (.Binary 1 0)),
  ("bvsltbv", binaryTerm fun a b => .ite (.bvslt a b) (.Binary 1 1) (.Binary 1 0)),
  ("bvite", ternaryTerm fun c => .ite (.eq c (.Binary 1 1))),
  ("bvredand", sortedTerm fun T a => .bvcomp a (.bvnot (bitsTerm (fun _ => 0) T))),
  ("bvredor", sortedTerm fun T a => .bvnot (.bvcomp a (bitsTerm (fun _ => 0) T))),
  ("ubv_to_int", unaryTerm .ubv_to_int),
  ("bv2nat", unaryTerm .ubv_to_int),
  ("sbv_to_int", unaryTerm .sbv_to_int),
  ("str.++", naryTerm .str_concat emptySeqTerm),
  ("str.len", unaryTerm .str_len),
  ("str.substr", ternaryTerm .str_substr),
  ("str.at", binaryTerm .str_at),
  ("str.contains", binaryTerm .str_contains),
  ("str.prefixof", binaryTerm .str_prefixof),
  ("str.suffixof", binaryTerm .str_suffixof),
  ("str.indexof", ternaryTerm .str_indexof),
  ("str.replace", ternaryTerm .str_replace),
  ("str.replace_all", ternaryTerm .str_replace_all),
  ("str.update", ternaryTerm .str_update),
  ("str.rev", unaryTerm .str_rev),
  ("str.to_lower", unaryTerm .str_to_lower),
  ("str.to_upper", unaryTerm .str_to_upper),
  ("str.is_digit", unaryTerm .str_is_digit),
  ("str.to_code", unaryTerm .str_to_code),
  ("str.from_code", unaryTerm .str_from_code),
  ("str.to_int", unaryTerm .str_to_int),
  ("str.from_int", unaryTerm .str_from_int),
  ("str.<", binaryTerm .str_lt),
  ("str.<=", binaryTerm .str_leq),
  ("str.to_re", unaryTerm .str_to_re),
  ("str.in_re", binaryTerm .str_in_re),
  ("str.replace_re", ternaryTerm .str_replace_re),
  ("str.replace_re_all", ternaryTerm .str_replace_re_all),
  ("str.indexof_re", ternaryTerm .str_indexof_re),
  ("re.none", constantTerm .re_none),
  ("re.all", constantTerm .re_all),
  ("re.allchar", constantTerm .re_allchar),
  ("re.++", naryTerm .re_concat fun _ => .str_to_re (.String [])),
  ("re.union", naryTerm .re_union fun _ => .re_none),
  ("re.inter", naryTerm .re_inter fun _ => .re_all),
  ("re.*", unaryTerm .re_mult),
  ("re.+", unaryTerm .re_plus),
  ("re.opt", unaryTerm .re_opt),
  ("re.comp", unaryTerm .re_comp),
  ("re.diff", leftTerm .re_diff),
  ("re.range", binaryTerm .re_range),
  ("seq.unit", unaryTerm .seq_unit),
  ("seq.nth", binaryTerm .seq_nth),
  ("seq.++", naryTerm .str_concat emptySeqTerm),
  ("seq.len", unaryTerm .str_len),
  ("seq.extract", ternaryTerm .str_substr),
  ("seq.at", binaryTerm .str_at),
  ("seq.contains", binaryTerm .str_contains),
  ("seq.prefixof", binaryTerm .str_prefixof),
  ("seq.suffixof", binaryTerm .str_suffixof),
  ("seq.indexof", ternaryTerm .str_indexof),
  ("seq.replace", ternaryTerm .str_replace),
  ("seq.replace_all", ternaryTerm .str_replace_all),
  ("seq.update", ternaryTerm .str_update),
  ("seq.rev", unaryTerm .str_rev),
  ("set.singleton", unaryTerm .set_singleton),
  ("set.union", binaryTerm .set_union),
  ("set.inter", binaryTerm .set_inter),
  ("set.minus", binaryTerm .set_minus),
  ("set.member", binaryTerm .set_member),
  ("set.subset", binaryTerm .set_subset),
  ("set.insert", rightTerm fun a => .set_union (.set_singleton a)),
  ("set.is_empty", sortedTerm fun T s => .eq s (emptySetTerm T)),
  ("set.choose", sortedTerm chooseTerm),
  ("set.is_singleton", sortedTerm fun T s => .eq s (.set_singleton (chooseTerm T s))),
  ("tuple", newTupleTerm),
  ("tuple.unit", constantTerm (.DtCons tupleName (tupleBlock []) 0))]

def indexedTerm (f : String) (indices : List String) : Option Builder := do
  match ← symbolName f, numerals indices with
  | "extract", some [i, j] => some (unaryTerm (.extract (.Numeral i) (.Numeral j)))
  | "repeat", some [i] => some (unaryTerm (.repeat (.Numeral i)))
  | "zero_extend", some [i] => some (unaryTerm (.zero_extend (.Numeral i)))
  | "sign_extend", some [i] => some (unaryTerm (.sign_extend (.Numeral i)))
  | "rotate_left", some [i] => some (unaryTerm (.rotate_left (.Numeral i)))
  | "rotate_right", some [i] => some (unaryTerm (.rotate_right (.Numeral i)))
  | "int_to_bv", some [i] => some (unaryTerm (.int_to_bv (.Numeral i)))
  | "int2bv", some [i] => some (unaryTerm (.int_to_bv (.Numeral i)))
  | "divisible", some [i] => if i = 0 then none else some (unaryTerm (.divisible (.Numeral i)))
  | "re.^", some [i] => some (unaryTerm (.re_exp (.Numeral i)))
  | "re.loop", some [i, j] => some (unaryTerm (.re_loop (.Numeral i) (.Numeral j)))
  | "tuple.select", some [i] => some (ofTupleTerm i.toNat (.selector 0 i.toNat))
  | "tuple.update", some [i] => some (ofTupleTerm i.toNat (.updater 0 i.toNat))
  | "char", _ => (charConstant indices).map fun n => constantTerm (.String [n])
  | x, _ => (bvConstant x indices).map fun (w, n) => constantTerm (.Binary w n)

def qualifiedTerm (f : String) (T : SmtType) : Option Builder := do
  match ← symbolName f, T with
  | "seq.empty", .Seq _ => some (constantTerm (emptySeqTerm T))
  | "set.empty", .Set _ => some (constantTerm (emptySetTerm T))
  | _, _ => none

def literalTerm : Literal → Option SmtTerm
  | .decimal digits places => some (.Rational (mkRat digits (10 ^ places)))
  | .bits w n => some (.Binary w n)
  | .string codes => if native_string_valid codes then some (.String codes) else none

/-! ## Models that differ only in what they give symbols -/

/-- Whether a model gives the name a meaning that is not a declared symbol's, such as what
division by 0 is. Logos's names for declared symbols start with `@u.`. -/
def reserved (s : native_String) : Bool :=
  s.head? == some '@'.toNat && s.take 3 != native_string_lit "@u."

/-- `W` is well formed, and is `M` but for the values of variables and of declared symbols. -/
structure Near (M W : SmtModel) : Prop where
  wf : model_wf W
  functions : W.nativeFuns = M.nativeFuns
  domain : W.usortDom = M.usortDom
  reserved : ∀ s T, reserved s →
    native_model_lookup W s T = native_model_lookup M s T

variable {M W : SmtModel}

/-- Whether Logos gives the term a sort. -/
def typed (t : SmtTerm) : Bool := __smtx_typeof t != .None

theorem Near.apply (h : Near M W) (f v : SmtValue) :
    __smtx_model_eval_apply W f v = __smtx_model_eval_apply M f v := by
  cases f <;> cases v <;>
    simp [__smtx_model_eval_apply, native_eval_fun_apply, model_fun_lookup, h.functions]

theorem eval_type (hW : model_wf W) {t : SmtTerm} (ht : typed t) :
    __smtx_typeof_value (__smtx_model_eval W t) = __smtx_typeof t :=
  smt_model_eval_preserves_type_of_non_none W hW t (by simpa [typed, term_has_non_none_type] using ht)

theorem eval_value (hW : model_wf W) {t : SmtTerm} (ht : typed t) :
    value? (__smtx_model_eval W t) = some (__smtx_model_eval W t) := by
  have h := eval_type hW ht
  rw [value?, h, ite_eq_right (by simpa [typed] using ht)]

/-- The sorts of a list of terms. -/
abbrev sortsOf (ts : List SmtTerm) : List SmtType := ts.map __smtx_typeof

/-- What we prove of each operator. The term `g` builds evaluates to what `f` means,
and its sort depends only on the sorts of the arguments. -/
structure Builds (M : SmtModel) (f : Meaning) (g : Builder) : Prop where
  eval : ∀ {W ts t}, Near M W → (∀ a ∈ ts, typed a) → g (sortsOf ts) ts = some t →
    f M (ts.map (__smtx_model_eval W)) = some (__smtx_model_eval W t)
  sort : ∀ {ts ts' t}, sortsOf ts = sortsOf ts' → g (sortsOf ts) ts = some t →
    ∃ t', g (sortsOf ts) ts' = some t' ∧ __smtx_typeof t' = __smtx_typeof t

/-- The sort of `g a` depends only on the sort of `a`. -/
def Sorts1 (g : SmtTerm → SmtTerm) : Prop :=
  ∀ a a', __smtx_typeof a = __smtx_typeof a' → __smtx_typeof (g a) = __smtx_typeof (g a')

def Sorts2 (g : SmtTerm → SmtTerm → SmtTerm) : Prop :=
  ∀ a a' b b', __smtx_typeof a = __smtx_typeof a' → __smtx_typeof b = __smtx_typeof b' →
    __smtx_typeof (g a b) = __smtx_typeof (g a' b')

def Sorts3 (g : SmtTerm → SmtTerm → SmtTerm → SmtTerm) : Prop :=
  ∀ a a' b b' c c', __smtx_typeof a = __smtx_typeof a' → __smtx_typeof b = __smtx_typeof b' →
    __smtx_typeof c = __smtx_typeof c' → __smtx_typeof (g a b c) = __smtx_typeof (g a' b' c')

/-- `g a b` evaluates to `f` of the values of `a` and `b`. -/
def Evals2 (M : SmtModel) (f : SmtModel → SmtValue → SmtValue → SmtValue)
    (g : SmtTerm → SmtTerm → SmtTerm) : Prop :=
  ∀ W a b, Near M W → __smtx_model_eval W (g a b) =
    f M (__smtx_model_eval W a) (__smtx_model_eval W b)

private theorem sorts_and : Sorts2 .and := by
  intro a a' b b' ha hb
  simp only [__smtx_typeof, ha, hb]

/-- Terms of the same sorts, one at a time. -/
theorem sortsOf_cons {a : SmtTerm} {ts ts' : List SmtTerm}
    (h : sortsOf (a :: ts) = sortsOf ts') :
    ∃ a' rest, ts' = a' :: rest ∧ __smtx_typeof a = __smtx_typeof a' ∧ sortsOf ts = sortsOf rest := by
  cases ts' with
  | nil => simp at h
  | cons a' rest => simpa using h

theorem sortsOf_nil {ts : List SmtTerm} (h : sortsOf [] = sortsOf ts) : ts = [] := by
  simpa using h.symm

namespace Builds

variable {f : SmtValue → SmtValue → SmtValue} {g : SmtTerm → SmtTerm → SmtTerm}

theorem constant {v : SmtValue} {t : SmtTerm} (h : ∀ W, __smtx_model_eval W t = v) :
    Builds M (constant v) (constantTerm t) where
  eval {W ts t'} _ _ hg := by
    cases ts <;> simp [constantTerm] at hg
    simp [LogosTheories.constant, ← hg, h]
  sort {ts ts' t'} hs hg := by
    cases ts <;> simp [constantTerm] at hg
    exact ⟨t, by simp [sortsOf_nil hs, constantTerm], by rw [hg]⟩

theorem unary {f : SmtValue → SmtValue} {g : SmtTerm → SmtTerm}
    (h : ∀ W a, __smtx_model_eval W (g a) = f (__smtx_model_eval W a)) (hg : Sorts1 g) :
    Builds M (unary f) (unaryTerm g) where
  eval {W ts t} _ _ ht := by
    rcases ts with _ | ⟨a, _ | _⟩ <;> simp [unaryTerm] at ht
    simp [LogosTheories.unary, LogosTheories.unaryIn, ← ht, h]
  sort {ts ts' t} hs ht := by
    rcases ts with _ | ⟨a, _ | _⟩ <;> simp [unaryTerm] at ht
    obtain ⟨a', rest, rfl, ha, hr⟩ := sortsOf_cons hs
    obtain rfl := sortsOf_nil hr
    exact ⟨g a', rfl, by rw [← ht, hg a a' ha]⟩

theorem sorted {f : SmtModel → SmtValue → SmtValue} {g : SmtType → SmtTerm → SmtTerm}
    (h : ∀ W a, Near M W → typed a →
      __smtx_model_eval W (g (__smtx_typeof a) a) = f M (__smtx_model_eval W a))
    (hg : ∀ T a a', __smtx_typeof a = T → __smtx_typeof a' = T →
      __smtx_typeof (g T a) = __smtx_typeof (g T a')) :
    Builds M (unaryIn f) (sortedTerm g) where
  eval {W ts t} hW hts ht := by
    rcases ts with _ | ⟨a, _ | _⟩ <;> simp [sortedTerm] at ht
    simp [LogosTheories.unaryIn, ← ht, h W a hW (hts a (by simp))]
  sort {ts ts' t} hs ht := by
    rcases ts with _ | ⟨a, _ | _⟩ <;> simp [sortedTerm] at ht
    obtain ⟨a', rest, rfl, ha, hr⟩ := sortsOf_cons hs
    obtain rfl := sortsOf_nil hr
    exact ⟨g (__smtx_typeof a) a', rfl, by rw [← ht]; exact hg _ _ _ ha.symm rfl⟩

theorem binaryIn {f : SmtModel → SmtValue → SmtValue → SmtValue} (h : Evals2 M f g)
    (hg : Sorts2 g) : Builds M (binaryIn f) (binaryTerm g) where
  eval {W ts t} hW _ ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [binaryTerm] at ht
    simp [LogosTheories.binaryIn, ← ht, h W a b hW]
  sort {ts ts' t} hs ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [binaryTerm] at ht
    obtain ⟨a', rest, rfl, ha, hr⟩ := sortsOf_cons hs
    obtain ⟨b', rest, rfl, hb, hr⟩ := sortsOf_cons hr
    obtain rfl := sortsOf_nil hr
    exact ⟨g a' b', rfl, by rw [← ht, hg a a' b b' ha hb]⟩

theorem binary (h : ∀ W a b, __smtx_model_eval W (g a b) =
      f (__smtx_model_eval W a) (__smtx_model_eval W b)) (hg : Sorts2 g) :
    Builds M (binary f) (binaryTerm g) := binaryIn (fun W a b _ => h W a b) hg

theorem ternary {f : SmtValue → SmtValue → SmtValue → SmtValue}
    {g : SmtTerm → SmtTerm → SmtTerm → SmtTerm}
    (h : ∀ W a b c, __smtx_model_eval W (g a b c) =
      f (__smtx_model_eval W a) (__smtx_model_eval W b) (__smtx_model_eval W c)) (hg : Sorts3 g) :
    Builds M (ternary f) (ternaryTerm g) where
  eval {W ts t} _ _ ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [ternaryTerm] at ht
    simp [LogosTheories.ternary, ← ht, h W a b c]
  sort {ts ts' t} hs ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [ternaryTerm] at ht
    obtain ⟨a', rest, rfl, ha, hr⟩ := sortsOf_cons hs
    obtain ⟨b', rest, rfl, hb, hr⟩ := sortsOf_cons hr
    obtain ⟨c', rest, rfl, hc, hr⟩ := sortsOf_cons hr
    obtain rfl := sortsOf_nil hr
    exact ⟨g a' b' c', rfl, by rw [← ht, hg _ _ _ _ _ _ ha hb hc]⟩

theorem leftAssoc_eval {f : SmtModel → SmtValue → SmtValue → SmtValue} (h : Evals2 M f g)
    (hW : Near M W) {ts : List SmtTerm} {t : SmtTerm} (ht : leftAssoc g ts = some t) :
    leftAssoc (f M) (ts.map (__smtx_model_eval W)) = some (__smtx_model_eval W t) := by
  have go : ∀ (rest : List SmtTerm) (a : SmtTerm), (rest.map (__smtx_model_eval W)).foldl (f M) (__smtx_model_eval W a) =
      __smtx_model_eval W (rest.foldl g a) := by
    intro rest
    induction rest with
    | nil => intro a; rfl
    | cons b rest ih => intro a; simp only [List.map_cons, List.foldl_cons, ← h W a b hW, ih]
  rcases ts with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp only [leftAssoc, reduceCtorEq] at ht
  obtain rfl := Option.some.inj ht
  simp only [leftAssoc, List.map_cons, ← h W a b hW, go]

theorem leftAssoc_sort (hg : Sorts2 g) {ts ts' : List SmtTerm} {t : SmtTerm}
    (hs : sortsOf ts = sortsOf ts') (ht : leftAssoc g ts = some t) :
    ∃ t', leftAssoc g ts' = some t' ∧ __smtx_typeof t' = __smtx_typeof t := by
  have go : ∀ (rest rest' : List SmtTerm) (a a' : SmtTerm), sortsOf rest = sortsOf rest' → __smtx_typeof a = __smtx_typeof a' →
      __smtx_typeof (rest'.foldl g a') = __smtx_typeof (rest.foldl g a) := by
    intro rest
    induction rest with
    | nil => intro rest' a a' hr ha; rw [sortsOf_nil hr]; exact ha.symm
    | cons b rest ih =>
      intro rest' a a' hr ha
      obtain ⟨b', rest', rfl, hb, hr⟩ := sortsOf_cons hr
      exact ih rest' (g a b) (g a' b') hr (hg _ _ _ _ ha hb)
  rcases ts with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp only [leftAssoc, reduceCtorEq] at ht
  obtain rfl := Option.some.inj ht
  obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
  obtain ⟨b', rest', rfl, hb, hr⟩ := sortsOf_cons hr
  exact ⟨_, rfl, go _ _ _ _ hr (hg _ _ _ _ ha hb)⟩

theorem leftIn {f : SmtModel → SmtValue → SmtValue → SmtValue} (h : Evals2 M f g)
    (hg : Sorts2 g) : Builds M (fun M => leftAssoc (f M)) (leftTerm g) where
  eval hW _ ht := leftAssoc_eval h hW ht
  sort hs ht := leftAssoc_sort hg hs ht

theorem left (h : ∀ W a b, __smtx_model_eval W (g a b) =
      f (__smtx_model_eval W a) (__smtx_model_eval W b)) (hg : Sorts2 g) :
    Builds M (left f) (leftTerm g) := leftIn (f := fun _ => f) (fun W a b _ => h W a b) hg

theorem right (h : ∀ W a b, __smtx_model_eval W (g a b) =
      f (__smtx_model_eval W a) (__smtx_model_eval W b)) (hg : Sorts2 g) :
    Builds M (right f) (rightTerm g) where
  eval {W ts t} _ hts ht := by
    clear hts
    change rightAssoc g ts = some t at ht
    change rightAssoc f _ = _
    induction ts generalizing t with
    | nil => simp [rightAssoc] at ht
    | cons a rest ih =>
      rcases rest with _ | ⟨b, _ | ⟨c, rest⟩⟩
      · simp [rightAssoc] at ht
      · simp only [rightAssoc, Option.some.injEq] at ht
        simp [rightAssoc, ← ht, h]
      · simp only [rightAssoc, Option.map_eq_some_iff] at ht
        obtain ⟨t', ht', rfl⟩ := ht
        have := ih ht'
        simp only [List.map_cons] at this
        simp [rightAssoc, this, h]
  sort {ts ts' t} hs ht := by
    change rightAssoc g ts = some t at ht
    change ∃ t', rightAssoc g ts' = some t' ∧ _
    induction ts generalizing t ts' with
    | nil => simp [rightAssoc] at ht
    | cons a rest ih =>
      rcases rest with _ | ⟨b, _ | ⟨c, rest⟩⟩
      · simp [rightAssoc] at ht
      · simp only [rightAssoc, Option.some.injEq] at ht
        obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
        obtain ⟨b', _, rfl, hb, hr⟩ := sortsOf_cons hr
        obtain rfl := sortsOf_nil hr
        exact ⟨_, rfl, by rw [← ht, hg _ _ _ _ ha hb]⟩
      · simp only [rightAssoc, Option.map_eq_some_iff] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
        obtain ⟨u', hu', hT⟩ := ih hr hu
        obtain ⟨b', _, rfl, _, hr⟩ := sortsOf_cons hr
        obtain ⟨c', _, rfl, _, _⟩ := sortsOf_cons hr
        exact ⟨_, by simp only [rightAssoc, hu', Option.map_some], hg _ _ _ _ ha.symm hT⟩

theorem chain (h : ∀ W a b, __smtx_model_eval W (g a b) =
      f (__smtx_model_eval W a) (__smtx_model_eval W b)) (hg : Sorts2 g) :
    Builds M (chain f) (chainTerm g) where
  eval {W ts t} _ _ ht := by
    have links : ∀ ts : List SmtTerm,
        chainable.links f __smtx_model_eval_and (.Boolean true) (ts.map (__smtx_model_eval W)) =
          __smtx_model_eval W (chainable.links g .and (.Boolean true) ts) := by
      intro ts
      induction ts with
      | nil => rfl
      | cons a rest ih =>
        cases rest with
        | nil => rfl
        | cons b rest =>
          simp only [List.map_cons] at ih
          simp only [List.map_cons, chainable.links, ih, ← h W a b]
          rfl
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
      simp only [chainTerm, chainable, reduceCtorEq, Option.some.injEq] at ht
    · simp [LogosTheories.chain, chainable, ← ht, h W a b]
    · rw [← ht]
      exact congrArg some (links (a :: b :: c :: rest))
  sort {ts ts' t} hs ht := by
    have links : ∀ ts ts' : List SmtTerm, sortsOf ts = sortsOf ts' →
        __smtx_typeof (chainable.links g .and (.Boolean true) ts') =
          __smtx_typeof (chainable.links g .and (.Boolean true) ts) := by
      intro ts
      induction ts with
      | nil => intro ts' hs; rw [sortsOf_nil hs]
      | cons a rest ih =>
        intro ts' hs
        obtain ⟨a', rest', rfl, ha, hr⟩ := sortsOf_cons hs
        cases rest with
        | nil => rw [sortsOf_nil hr]; rfl
        | cons b rest =>
          have := ih _ hr
          obtain ⟨b', rest', rfl, hb, hr⟩ := sortsOf_cons hr
          exact sorts_and _ _ _ _ (hg _ _ _ _ ha hb).symm this
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
      simp only [chainTerm, chainable, reduceCtorEq, Option.some.injEq] at ht
    · obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
      obtain ⟨b', _, rfl, hb, hr⟩ := sortsOf_cons hr
      obtain rfl := sortsOf_nil hr
      exact ⟨_, rfl, by rw [← ht, hg _ _ _ _ ha hb]⟩
    · have hl := links _ _ hs
      obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
      obtain ⟨b', _, rfl, hb, hr⟩ := sortsOf_cons hr
      obtain ⟨c', _, rfl, hc, hr⟩ := sortsOf_cons hr
      exact ⟨_, rfl, by rw [← ht]; exact hl⟩

theorem pairwise (h : ∀ W a b, __smtx_model_eval W (g a b) =
      f (__smtx_model_eval W a) (__smtx_model_eval W b)) (hg : Sorts2 g) :
    Builds M (fun _ => pairwise f __smtx_model_eval_and (.Boolean true)) (pairwiseTerm g) where
  eval {W ts t} _ _ ht := by
    have row : ∀ (a : SmtTerm) (rest : List SmtTerm),
        (rest.map (__smtx_model_eval W)).foldr
            (fun b acc => __smtx_model_eval_and (f (__smtx_model_eval W a) b) acc) (.Boolean true) =
          __smtx_model_eval W (rest.foldr (fun b acc => .and (g a b) acc) (.Boolean true)) := by
      intro a rest
      induction rest with
      | nil => rfl
      | cons b rest ih => simp only [List.map_cons, List.foldr_cons, ih, ← h]; rfl
    have all : ∀ ts : List SmtTerm,
        pairwise.all f __smtx_model_eval_and (.Boolean true) (ts.map (__smtx_model_eval W)) =
          __smtx_model_eval W (pairwise.all g .and (.Boolean true) ts) := by
      intro ts
      induction ts with
      | nil => rfl
      | cons a rest ih => simp only [List.map_cons, pairwise.all, ih, row]; rfl
    rcases ts with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
      simp only [pairwiseTerm, LogosTheories.pairwise, reduceCtorEq, Option.some.injEq] at ht
    rw [← ht]
    exact congrArg some (all (a :: b :: rest))
  sort {ts ts' t} hs ht := by
    have row : ∀ (a a' : SmtTerm) (rest rest' : List SmtTerm),
        __smtx_typeof a = __smtx_typeof a' → sortsOf rest = sortsOf rest' →
        __smtx_typeof (rest.foldr (fun b acc => .and (g a b) acc) (.Boolean true)) =
          __smtx_typeof (rest'.foldr (fun b acc => .and (g a' b) acc) (.Boolean true)) := by
      intro a a' rest
      induction rest with
      | nil => intro rest' _ hr; rw [sortsOf_nil hr]; rfl
      | cons b rest ih =>
        intro rest' ha hr
        obtain ⟨b', rest', rfl, hb, hr⟩ := sortsOf_cons hr
        exact sorts_and _ _ _ _ (hg _ _ _ _ ha hb) (ih _ ha hr)
    have all : ∀ ts ts' : List SmtTerm, sortsOf ts = sortsOf ts' →
        __smtx_typeof (pairwise.all g .and (.Boolean true) ts) =
          __smtx_typeof (pairwise.all g .and (.Boolean true) ts') := by
      intro ts
      induction ts with
      | nil => intro ts' hs; rw [sortsOf_nil hs]
      | cons a rest ih =>
        intro ts' hs
        obtain ⟨a', rest', rfl, ha, hr⟩ := sortsOf_cons hs
        exact sorts_and _ _ _ _ (row _ _ _ _ ha hr) (ih _ hr)
    rcases ts with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
      simp only [pairwiseTerm, LogosTheories.pairwise, reduceCtorEq, Option.some.injEq] at ht
    have hl := all _ _ hs
    obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
    obtain ⟨b', _, rfl, hb, hr⟩ := sortsOf_cons hr
    exact ⟨_, rfl, by rw [← ht]; exact hl.symm⟩

theorem nary {unit : SmtType → SmtValue} {unitTerm : SmtType → SmtTerm}
    (h : ∀ W a b, __smtx_model_eval W (g a b) =
      f (__smtx_model_eval W a) (__smtx_model_eval W b))
    (hu : ∀ W T, __smtx_model_eval W (unitTerm T) = unit T) (hg : Sorts2 g) :
    Builds M (nary f unit) (naryTerm g unitTerm) where
  eval {W ts t} hW hts ht := by
    have fold : ∀ (u : SmtTerm) (ts : List SmtTerm),
        (ts.map (__smtx_model_eval W)).foldr f (__smtx_model_eval W u) =
          __smtx_model_eval W (ts.foldr g u) := by
      intro u ts
      induction ts with
      | nil => rfl
      | cons a rest ih => simp only [List.map_cons, List.foldr_cons, ih, h]
    rcases ts with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
      simp only [naryTerm, withUnit, List.map_cons, List.map_nil, reduceCtorEq,
        Option.some.injEq] at ht
    rw [← ht, ← fold]
    simp only [LogosTheories.nary, withUnit, List.map_cons, eval_type hW.wf (hts a (by simp)), hu]
  sort {ts ts' t} hs ht := by
    have fold : ∀ (u : SmtTerm) (ts ts' : List SmtTerm), sortsOf ts = sortsOf ts' →
        __smtx_typeof (ts.foldr g u) = __smtx_typeof (ts'.foldr g u) := by
      intro u ts
      induction ts with
      | nil => intro ts' hs; rw [sortsOf_nil hs]
      | cons a rest ih =>
        intro ts' hs
        obtain ⟨a', rest', rfl, ha, hr⟩ := sortsOf_cons hs
        exact hg _ _ _ _ ha (ih _ hr)
    rcases ts with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
      simp only [naryTerm, withUnit, List.map_cons, List.map_nil, reduceCtorEq,
        Option.some.injEq] at ht
    have hl := fold (unitTerm (__smtx_typeof a)) _ _ hs
    obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
    obtain ⟨b', _, rfl, hb, hr⟩ := sortsOf_cons hr
    exact ⟨_, rfl, by rw [← ht]; exact hl.symm⟩

end Builds

/-! ## Mixed arithmetic -/

private theorem sort_arith {T U : SmtType} (h : __smtx_typeof_arith_overload_op_2 T U = .Int) :
    T = .Int ∧ U = .Int := by
  cases T <;> cases U <;> simp_all [__smtx_typeof_arith_overload_op_2]

private theorem sort_arith1 {T : SmtType} (h : __smtx_typeof_arith_overload_op_1 T = .Int) :
    T = .Int := by
  cases T <;> simp_all [__smtx_typeof_arith_overload_op_1]

private theorem sort_ite {T U V : SmtType} (h : __smtx_typeof_ite T U V = .Int) :
    T = .Bool ∧ U = .Int ∧ V = .Int := by
  cases T <;> simp [__smtx_typeof_ite, native_ite, native_Teq] at h
  split at h <;> simp_all

/-- `r` is the integer term `t` as a real. -/
private def RealOf (t r : SmtTerm) : Prop :=
  __smtx_typeof r = .Real ∧
    ∀ W, model_wf W → __smtx_model_eval W r = toReal (__smtx_model_eval W t)

private theorem eval_int {W : SmtModel} (hW : model_wf W) {t : SmtTerm}
    (ht : __smtx_typeof t = .Int) : ∃ n, __smtx_model_eval W t = .Numeral n :=
  int_value_canonical ((eval_type hW (by simp [typed, ht])).trans ht)

namespace RealOf

private theorem numeral (n : Int) : RealOf (.Numeral n) (.Rational n) :=
  ⟨rfl, fun W _ => by simp [__smtx_model_eval, toReal, native_rat_to_real, native_int_to_real]⟩

private theorem opposite (n : Int) : RealOf (.uneg (.Numeral n)) (.Rational (-n : Int)) :=
  ⟨rfl, fun W _ => by
    simp [__smtx_model_eval, toReal, native_rat_to_real, native_int_to_real,
      __smtx_model_eval_uneg, native_zneg]⟩

private theorem cast {t : SmtTerm} (ht : __smtx_typeof t = .Int) : RealOf t (.to_real t) := by
  refine ⟨by simp [__smtx_typeof, native_ite, native_Teq, ht], fun W hW => ?_⟩
  obtain ⟨n, hn⟩ := eval_int hW ht
  simp [__smtx_model_eval, hn, toReal, __smtx_model_eval_to_real]

private theorem uneg {a r : SmtTerm} (ha : __smtx_typeof a = .Int) (h : RealOf a r) :
    RealOf (.uneg a) (.uneg r) := by
  refine ⟨by simp [__smtx_typeof, h.1, __smtx_typeof_arith_overload_op_1], fun W hW => ?_⟩
  obtain ⟨n, hn⟩ := eval_int hW ha
  simp [__smtx_model_eval, h.2 W hW, hn, toReal, __smtx_model_eval_uneg, native_zneg, native_rneg,
    native_int_to_real]

private theorem abs {a r : SmtTerm} (ha : __smtx_typeof a = .Int) (h : RealOf a r) :
    RealOf (.abs a) (.abs r) := by
  refine ⟨by simp [__smtx_typeof, h.1, __smtx_typeof_arith_overload_op_1], fun W hW => ?_⟩
  obtain ⟨n, hn⟩ := eval_int hW ha
  simp only [__smtx_model_eval, h.2 W hW, hn, toReal, __smtx_model_eval_abs, native_zabs,
    native_rabs, native_int_to_real]
  split
  · rename_i hneg
    rw [abs_of_neg (by exact_mod_cast hneg)]
    simp
  · rename_i hneg
    rw [abs_of_nonneg (by exact_mod_cast not_lt.mp hneg)]

private theorem ite {c a b r s : SmtTerm} (hc : __smtx_typeof c = .Bool)
    (h : RealOf a r) (h' : RealOf b s) : RealOf (.ite c a b) (.ite c r s) := by
  refine ⟨by simp [__smtx_typeof, hc, h.1, h'.1, __smtx_typeof_ite, native_ite, native_Teq],
    fun W hW => ?_⟩
  obtain ⟨v, hv⟩ := smt_model_eval_bool_is_boolean W hW c hc
  cases v <;> simp [__smtx_model_eval, h.2 W hW, h'.2 W hW, hv, __smtx_model_eval_ite]

private theorem neg {a b r s : SmtTerm} (ha : __smtx_typeof a = .Int) (hb : __smtx_typeof b = .Int)
    (h : RealOf a r) (h' : RealOf b s) : RealOf (.neg a b) (.neg r s) := by
  refine ⟨by simp [__smtx_typeof, h.1, h'.1, __smtx_typeof_arith_overload_op_2], fun W hW => ?_⟩
  obtain ⟨m, hm⟩ := eval_int hW ha
  obtain ⟨n, hn⟩ := eval_int hW hb
  simp [__smtx_model_eval, h.2 W hW, h'.2 W hW, hm, hn, toReal, __smtx_model_eval__, native_zneg,
    native_zplus, native_rneg, native_rplus, native_int_to_real]

private theorem plus {a b r s : SmtTerm} (ha : __smtx_typeof a = .Int) (hb : __smtx_typeof b = .Int)
    (h : RealOf a r) (h' : RealOf b s) : RealOf (.plus a b) (.plus r s) := by
  refine ⟨by simp [__smtx_typeof, h.1, h'.1, __smtx_typeof_arith_overload_op_2], fun W hW => ?_⟩
  obtain ⟨m, hm⟩ := eval_int hW ha
  obtain ⟨n, hn⟩ := eval_int hW hb
  simp [__smtx_model_eval, h.2 W hW, h'.2 W hW, hm, hn, toReal, __smtx_model_eval_plus,
    native_zplus, native_rplus, native_int_to_real]

private theorem mult {a b r s : SmtTerm} (ha : __smtx_typeof a = .Int) (hb : __smtx_typeof b = .Int)
    (h : RealOf a r) (h' : RealOf b s) : RealOf (.mult a b) (.mult r s) := by
  refine ⟨by simp [__smtx_typeof, h.1, h'.1, __smtx_typeof_arith_overload_op_2], fun W hW => ?_⟩
  obtain ⟨m, hm⟩ := eval_int hW ha
  obtain ⟨n, hn⟩ := eval_int hW hb
  simp [__smtx_model_eval, h.2 W hW, h'.2 W hW, hm, hn, toReal, __smtx_model_eval_mult,
    native_zmult, native_rmult, native_int_to_real]

end RealOf

mutual

private theorem realOf_ok (t : SmtTerm) (ht : __smtx_typeof t = .Int) : RealOf t (realOf t) := by
  unfold realOf
  split
  · exact .numeral _
  · split
    · exact .opposite _
    · exact (RealOf.numeral _).uneg rfl
  · rename_i a _
    have ha := sort_arith1 ht
    split
    · exact (realOf_ok a ha).uneg ha
    · exact .cast ht
  · rename_i a
    have ha := sort_arith1 ht
    split
    · exact (realOf_ok a ha).abs ha
    · exact .cast ht
  · rename_i a b
    obtain ⟨ha, hb⟩ := sort_arith ht
    split
    · exact (realOf_ok a ha).neg ha hb (realOf_ok b hb)
    · exact .cast ht
  · rename_i c a b
    obtain ⟨hc, ha, hb⟩ := sort_ite ht
    split
    · exact (realOf_ok a ha).ite hc (realOf_ok b hb)
    · exact .cast ht
  · rename_i a b
    obtain ⟨ha, hb⟩ := sort_arith ht
    split
    · exact (realOf_ok a ha).plus ha hb (rest_ok b hb)
    · exact .cast ht
  · rename_i a b
    obtain ⟨ha, hb⟩ := sort_arith ht
    split
    · exact (realOf_ok a ha).mult ha hb (rest_ok b hb)
    · exact .cast ht
  · exact .cast ht
termination_by sizeOf t

private theorem rest_ok (t : SmtTerm) (ht : __smtx_typeof t = .Int) :
    RealOf t (realOf.rest t) := by
  unfold realOf.rest
  split
  · rename_i a b
    obtain ⟨ha, hb⟩ := sort_arith ht
    exact (realOf_ok a ha).plus ha hb (rest_ok b hb)
  · rename_i a b
    obtain ⟨ha, hb⟩ := sort_arith ht
    exact (realOf_ok a ha).mult ha hb (rest_ok b hb)
  · exact .numeral _
  · exact .cast ht
termination_by sizeOf t

end

private theorem asReal_ok (t : SmtTerm) (ht : __smtx_typeof t = .Int) : RealOf t (asReal t) := by
  unfold asReal
  split
  · exact .numeral _
  · exact .cast ht

theorem toReal_sort (t : SmtTerm) : __smtx_typeof (toRealTerm (__smtx_typeof t) t) =
    if __smtx_typeof t = .Int then .Real else __smtx_typeof t := by
  unfold toRealTerm
  split
  · rename_i h
    split
    · exact (realOf_ok t h).1
    · exact (asReal_ok t h).1
  · rfl

theorem toReal_eval (hW : model_wf W) {t : SmtTerm} (ht : typed t) :
    __smtx_model_eval W (toRealTerm (__smtx_typeof t) t) = toReal (__smtx_model_eval W t) := by
  unfold toRealTerm
  split
  · rename_i h
    split
    · exact (realOf_ok t h).2 W hW
    · exact (asReal_ok t h).2 W hW
  · rename_i h
    have hT := eval_type hW ht
    cases he : __smtx_model_eval W t <;> simp [toReal]
    rw [he] at hT
    exact absurd hT.symm h

theorem cast_sort (T : SmtType) (t : SmtTerm) :
    __smtx_typeof (castTerm T (__smtx_typeof t) t) = castSort T (__smtx_typeof t) := by
  unfold castTerm castSort
  by_cases hT : T = .Real <;> simp [hT, toReal_sort]

theorem cast_eval (hW : model_wf W) (T : SmtType) {t : SmtTerm} (ht : typed t) :
    __smtx_model_eval W (castTerm T (__smtx_typeof t) t) = cast T (__smtx_model_eval W t) := by
  unfold castTerm cast
  split
  · exact toReal_eval hW ht
  · rfl

theorem toReals_eq (ts : List SmtTerm) :
    toReals (sortsOf ts) ts = ts.map fun t => toRealTerm (__smtx_typeof t) t := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg _ ih

theorem toReals_sorts (ts : List SmtTerm) : sortsOf (toReals (sortsOf ts) ts) =
    (sortsOf ts).map fun T => if T = .Int then .Real else T := by
  rw [toReals_eq, sortsOf, List.map_map, List.map_map]
  exact List.map_congr_left fun t _ => toReal_sort t

theorem toReals_typed {ts : List SmtTerm} (h : ∀ a ∈ ts, typed a) :
    ∀ a ∈ toReals (sortsOf ts) ts, typed a := by
  rw [toReals_eq]
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have := h b hb
  simp only [typed, toReal_sort]
  split
  · rfl
  · exact this

theorem toReals_eval (hW : model_wf W) {ts : List SmtTerm} (h : ∀ a ∈ ts, typed a) :
    (toReals (sortsOf ts) ts).map (__smtx_model_eval W) =
      (ts.map (__smtx_model_eval W)).map toReal := by
  rw [toReals_eq, List.map_map, List.map_map]
  exact List.map_congr_left fun t ht => toReal_eval hW (h t ht)

theorem arith_eval {f : Meaning} {g : Builder} {ts : List SmtTerm} {t : SmtTerm}
    (hW : model_wf W) (h : ∀ {ts t}, (∀ a ∈ ts, typed a) → g (sortsOf ts) ts = some t →
      f M (ts.map (__smtx_model_eval W)) = some (__smtx_model_eval W t))
    (hts : ∀ a ∈ ts, typed a) (ht : arithTerm g (sortsOf ts) ts = some t) :
    arith f M (ts.map (__smtx_model_eval W)) = some (__smtx_model_eval W t) := by
  have hany : (ts.map (__smtx_model_eval W)).any isReal = (sortsOf ts).any (· = .Real) := by
    rw [sortsOf, List.any_map, List.any_map, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact exists_congr fun a => and_congr_right fun ha => by
      simp [isReal, eval_type hW (hts a ha)]
  simp only [LogosTheories.arith, hany]
  simp only [arithTerm] at ht
  split <;> rename_i hr
  · rw [ite_eq_left hr, ← toReals_sorts] at ht
    rw [← toReals_eval hW hts]
    exact h (toReals_typed hts) ht
  · rw [ite_eq_right hr] at ht
    exact h hts ht

theorem arith_sort {g g' : Builder} {ts ts' : List SmtTerm} {t : SmtTerm}
    (h : ∀ {ts ts' t}, sortsOf ts = sortsOf ts' → g (sortsOf ts) ts = some t →
      ∃ t', g' (sortsOf ts) ts' = some t' ∧ __smtx_typeof t' = __smtx_typeof t)
    (hs : sortsOf ts = sortsOf ts') (ht : arithTerm g (sortsOf ts) ts = some t) :
    ∃ t', arithTerm g' (sortsOf ts) ts' = some t' ∧ __smtx_typeof t' = __smtx_typeof t := by
  simp only [arithTerm] at ht ⊢
  split <;> rename_i hr
  · rw [ite_eq_left hr, ← toReals_sorts] at ht
    rw [← toReals_sorts]
    have hs' : sortsOf (toReals (sortsOf ts) ts) = sortsOf (toReals (sortsOf ts') ts') := by
      rw [toReals_sorts, hs, toReals_sorts]
    rw [← hs] at hs'
    exact h hs' ht
  · rw [ite_eq_right hr] at ht
    exact h hs ht

theorem Builds.arith {f : Meaning} {g : Builder} (h : Builds M f g) :
    Builds M (arith f) (arithTerm g) where
  eval hW hts ht := arith_eval hW.wf (h.eval hW) hts ht
  sort hs ht := arith_sort h.sort hs ht

/-- Applying an operator to `a` and its unit gives `a`. -/
def IsUnit (T : SmtType → Bool) (one : SmtType → SmtTerm → SmtTerm) : Prop :=
  ∀ a, T (__smtx_typeof a) = true → __smtx_typeof (one (__smtx_typeof a) a) = __smtx_typeof a ∧
    ∀ W, model_wf W → __smtx_model_eval W (one (__smtx_typeof a) a) = __smtx_model_eval W a

private theorem bool_eval {W : SmtModel} (hW : model_wf W) {a : SmtTerm}
    (ha : __smtx_typeof a = .Bool) : ∃ b, __smtx_model_eval W a = .Boolean b :=
  bool_value_canonical ((eval_type hW (by simp [typed, ha])).trans ha)

private theorem real_eval {W : SmtModel} (hW : model_wf W) {a : SmtTerm}
    (ha : __smtx_typeof a = .Real) : ∃ r, __smtx_model_eval W a = .Real r :=
  real_value_canonical ((eval_type hW (by simp [typed, ha])).trans ha)

theorem and_unit : IsUnit isBool fun _ a => .and a (.Boolean true) := by
  intro a ha
  have ht : __smtx_typeof a = .Bool := by unfold isBool at ha; split at ha <;> simp_all
  refine ⟨by simp [__smtx_typeof, ht, native_ite, native_Teq], fun W hW => ?_⟩
  obtain ⟨b, hb⟩ := bool_eval hW ht
  simp [__smtx_model_eval, hb, __smtx_model_eval_and, native_and]

theorem or_unit : IsUnit isBool fun _ a => .or a (.Boolean false) := by
  intro a ha
  have ht : __smtx_typeof a = .Bool := by unfold isBool at ha; split at ha <;> simp_all
  refine ⟨by simp [__smtx_typeof, ht, native_ite, native_Teq], fun W hW => ?_⟩
  obtain ⟨b, hb⟩ := bool_eval hW ht
  simp [__smtx_model_eval, hb, __smtx_model_eval_or, native_or]

theorem plus_unit : IsUnit isNumber fun A a => .plus a (numberTerm 0 A) := by
  intro a ha
  have ht : __smtx_typeof a = .Int ∨ __smtx_typeof a = .Real := by
    unfold isNumber at ha; split at ha <;> simp_all
  rcases ht with ht | ht
  · refine ⟨by simp [__smtx_typeof, ht, numberTerm, __smtx_typeof_arith_overload_op_2], fun W hW => ?_⟩
    obtain ⟨n, hn⟩ := eval_int hW ht
    simp [__smtx_model_eval, ht, hn, numberTerm, __smtx_model_eval_plus, native_zplus]
  · refine ⟨by simp [__smtx_typeof, ht, numberTerm, __smtx_typeof_arith_overload_op_2], fun W hW => ?_⟩
    obtain ⟨n, hn⟩ := real_eval hW ht
    simp [__smtx_model_eval, ht, hn, numberTerm, __smtx_model_eval_plus, native_rplus,
      native_rat_to_real]

theorem mult_unit : IsUnit isNumber fun A a => .mult a (numberTerm 1 A) := by
  intro a ha
  have ht : __smtx_typeof a = .Int ∨ __smtx_typeof a = .Real := by
    unfold isNumber at ha; split at ha <;> simp_all
  rcases ht with ht | ht
  · refine ⟨by simp [__smtx_typeof, ht, numberTerm, __smtx_typeof_arith_overload_op_2], fun W hW => ?_⟩
    obtain ⟨n, hn⟩ := eval_int hW ht
    simp [__smtx_model_eval, ht, hn, numberTerm, __smtx_model_eval_mult, native_zmult]
  · refine ⟨by simp [__smtx_typeof, ht, numberTerm, __smtx_typeof_arith_overload_op_2], fun W hW => ?_⟩
    obtain ⟨n, hn⟩ := real_eval hW ht
    simp [__smtx_model_eval, ht, hn, numberTerm, __smtx_model_eval_mult, native_rmult,
      native_rat_to_real]

theorem Builds.orOne {T : SmtType → Bool} {one : SmtType → SmtTerm → SmtTerm} {f : Meaning}
    {g : Builder} (h : Builds M f g) (hu : IsUnit T one) :
    Builds M (LogosTheories.orOne T f) (orOneTerm T one g) where
  eval {W ts t} hW hts ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩
    · exact h.eval hW hts ht
    · simp only [orOneTerm, sortsOf, List.map_cons, List.map_nil] at ht
      split at ht <;> try contradiction
      rename_i hT
      have := Option.some.inj ht
      subst this
      simp only [LogosTheories.orOne, List.map_cons, List.map_nil,
        eval_type hW.wf (hts a (by simp)), hT, ↓reduceIte]
      split
      · rfl
      · rw [(hu a hT).2 W hW.wf]
    · exact h.eval hW hts ht
  sort {ts ts' t} hs ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩
    · obtain rfl := sortsOf_nil hs
      exact h.sort rfl ht
    · obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
      obtain rfl := sortsOf_nil hr
      simp only [orOneTerm, sortsOf, List.map_cons, List.map_nil] at ht ⊢
      split at ht <;> try contradiction
      rename_i hT
      have := Option.some.inj ht
      subst this
      refine ⟨if Style.dropsUnits then a' else one (__smtx_typeof a) a', by rw [ite_eq_left hT], ?_⟩
      split
      · exact ha.symm
      · rw [(hu a hT).1, ha, (hu a' (ha ▸ hT)).1]
    · obtain ⟨a', _, rfl, _, hr⟩ := sortsOf_cons hs
      obtain ⟨b', _, rfl, _, _⟩ := sortsOf_cons hr
      exact h.sort hs ht

theorem Builds.divide {g : SmtTerm → SmtTerm → SmtTerm}
    {f : SmtModel → SmtValue → SmtValue → SmtValue} (h : Evals2 M f g) (hg : Sorts2 g) :
    Builds M (fun M vs => leftAssoc (f M) (vs.map toReal))
      (fun Ts ts => leftAssoc g (toReals Ts ts)) where
  eval hW hts ht := by
    rw [← toReals_eval hW.wf hts]
    exact (Builds.leftIn h hg).eval hW (toReals_typed hts) ht
  sort {ts ts' t} hs ht := by
    refine (Builds.leftIn (M := M) h hg).sort ?_ ht
    rw [toReals_sorts, hs, toReals_sorts]

/-! ## Datatypes -/

theorem Builds.ofSort {T : SmtType} {f : SmtModel → SmtValue → SmtValue} {g : SmtTerm → SmtTerm}
    (h : ∀ {W} a, Near M W → __smtx_model_eval W (g a) = f M (__smtx_model_eval W a))
    (hs : Sorts1 g) : Builds M (unaryIn fun M => LogosTheories.ofSort T (f M)) (ofSortTerm T g) where
  eval {W ts t} hW hts ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩ <;>
      simp only [ofSortTerm, sortsOf, List.map_cons, List.map_nil, reduceCtorEq] at ht
    split at ht <;> try contradiction
    rename_i hT
    obtain rfl := Option.some.inj ht
    simp only [unaryIn, LogosTheories.ofSort, List.map_cons, List.map_nil,
      eval_type hW.wf (hts a (by simp)), hT, ↓reduceIte, h a hW]
  sort {ts ts' t} hs' ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩ <;>
      simp only [ofSortTerm, sortsOf, List.map_cons, List.map_nil, reduceCtorEq] at ht
    split at ht <;> try contradiction
    rename_i hT
    obtain rfl := Option.some.inj ht
    obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs'
    obtain rfl := sortsOf_nil hr
    exact ⟨g a', by simp [ofSortTerm, sortsOf, hT], (hs a a' ha).symm⟩

theorem castAll_eval (hW : model_wf W) : ∀ (Fs : List SmtType) (ts : List SmtTerm),
    (∀ a ∈ ts, typed a) → (castAll Fs (sortsOf ts) ts).map (__smtx_model_eval W) =
      List.zipWith cast Fs (ts.map (__smtx_model_eval W))
  | [], _, _ => by simp [castAll]
  | _ :: _, [], _ => by simp [castAll]
  | F :: Fs, t :: ts, h => by
    have ih := castAll_eval hW Fs ts fun a ha => h a (by simp [ha])
    simp only [sortsOf, List.map_cons, castAll, List.zipWith_cons_cons] at ih ⊢
    rw [cast_eval hW F (h t (by simp)), ih]

theorem castAll_sorts : ∀ (Fs : List SmtType) (ts : List SmtTerm),
    sortsOf (castAll Fs (sortsOf ts) ts) = List.zipWith castSort Fs (sortsOf ts)
  | [], _ => by simp [castAll, sortsOf]
  | _ :: _, [] => by simp [castAll, sortsOf]
  | F :: Fs, t :: ts => by
    have ih := castAll_sorts Fs ts
    simp only [sortsOf, List.map_cons, castAll, List.zipWith_cons_cons] at ih ⊢
    rw [cast_sort, ih]

/-- A constructor that has been given some of its arguments. -/
private def Partial : SmtTerm → Prop
  | .DtCons .. | .Apply .. => True
  | _ => False

private theorem fields_eval (hW : Near M W) (ts : List SmtTerm) : ∀ {f : SmtTerm}, Partial f →
    __smtx_model_eval W (ts.foldl .Apply f) =
      (ts.map (__smtx_model_eval W)).foldl (__smtx_model_eval_apply M) (__smtx_model_eval W f) := by
  induction ts with
  | nil => intros; rfl
  | cons t ts ih =>
    intro f hf
    have h : __smtx_model_eval W (.Apply f t) =
        __smtx_model_eval_apply M (__smtx_model_eval W f) (__smtx_model_eval W t) := by
      rw [← hW.apply]
      cases f <;> first | rfl | exact hf.elim
    rw [List.foldl_cons, ih (f := .Apply f t) trivial, h]
    rfl

private theorem fields_sort (ts : List SmtTerm) : ∀ {f : SmtTerm}, Partial f →
    __smtx_typeof (ts.foldl .Apply f) = (sortsOf ts).foldl __smtx_typeof_apply (__smtx_typeof f) := by
  induction ts with
  | nil => intros; rfl
  | cons t ts ih =>
    intro f hf
    have h : __smtx_typeof (.Apply f t) = __smtx_typeof_apply (__smtx_typeof f) (__smtx_typeof t) := by
      cases f <;> first | rfl | exact hf.elim
    rw [List.foldl_cons, ih (f := .Apply f t) trivial, h]
    rfl

private theorem selector_eval (x : native_String) (block : SmtDatatypeDecl) (i j : Nat)
    (hW : Near M W) (a : SmtTerm) : __smtx_model_eval W (.Apply (.DtSel x block i j) a) =
      __smtx_model_eval_dt_sel M x block i j (__smtx_model_eval W a) := by
  simp only [__smtx_model_eval, __smtx_model_eval_dt_sel, hW.apply]
  rw [hW.reserved _ _ (by simp [LogosTheories.reserved, native_wrong_apply_sel_id, native_string_lit])]

theorem datatype_agrees (M : SmtModel) (T : SmtType) (op : SmtLib.DatatypeOp) :
    Builds M (datatypeOp T op) (datatypeTerm T op) := by
  have none : Builds M (fun _ _ => none) (fun _ _ => none) :=
    ⟨by intros; contradiction, by intros; contradiction⟩
  cases T with
  | Datatype x block =>
    cases op with
    | constructor i =>
      have hcons : Partial (.DtCons x block i) := trivial
      refine ⟨fun {W ts t} hW hts ht => ?_, fun {ts ts' t} hs ht => ?_⟩
      · simp only [datatypeTerm, datatypeOp] at ht ⊢
        split at ht <;> try contradiction
        rename_i hn
        obtain rfl := Option.some.inj ht
        rw [ite_eq_left (by simpa using hn), fields_eval hW _ hcons, castAll_eval hW.wf _ _ hts]
        rfl
      · simp only [datatypeTerm] at ht ⊢
        split at ht <;> try contradiction
        rename_i hn
        obtain rfl := Option.some.inj ht
        have hlen : ts'.length = ts.length := by
          simpa [sortsOf] using (congrArg List.length hs).symm
        refine ⟨_, ite_eq_left (hlen.trans hn), ?_⟩
        rw [fields_sort _ hcons, fields_sort _ hcons, castAll_sorts, hs, castAll_sorts]
    | tester i =>
      exact Builds.ofSort (f := fun _ => __smtx_model_eval_dt_tester x block i) (fun _ _ => rfl)
        (by intro a a' h; simp only [__smtx_typeof, h])
    | selector i j =>
      exact Builds.ofSort (fun a hW => selector_eval _ _ _ _ hW a)
        (by intro a a' h; simp only [__smtx_typeof, h])
    | updater i j =>
      have hcons : Partial (.DtCons x block i) := trivial
      refine ⟨fun {W ts t} hW hts ht => ?_, fun {ts ts' t} hs ht => ?_⟩
      · rcases ts with _ | ⟨a, _ | ⟨u, _ | ⟨_, _⟩⟩⟩ <;>
          simp only [datatypeTerm, updateTerm, sortsOf, List.map_cons, List.map_nil,
            reduceCtorEq] at ht
        split at ht <;> try contradiction
        rename_i hT
        obtain rfl := Option.some.inj ht
        have hfields : (updateFields x block i j a u).map (__smtx_model_eval W) =
            (List.range (fieldSorts x block i).length).map fun k =>
              if k = j then __smtx_model_eval W u
              else __smtx_model_eval_dt_sel M x block i k (__smtx_model_eval W a) := by
          simp only [updateFields, List.map_map]
          refine List.map_congr_left fun k _ => ?_
          simp only [Function.comp]
          split
          · rfl
          · exact selector_eval x block i k hW a
        simp only [datatypeOp, binaryIn, update, List.map_cons, List.map_nil,
          eval_type hW.wf (hts a (by simp)), eval_type hW.wf (hts u (by simp))]
        rw [ite_eq_left hT, ← hfields, ← show __smtx_model_eval W (.DtCons x block i) =
          .DtCons x block i from rfl, ← fields_eval hW _ hcons]
        rfl
      · rcases ts with _ | ⟨a, _ | ⟨u, _ | ⟨_, _⟩⟩⟩ <;>
          simp only [datatypeTerm, updateTerm, sortsOf, List.map_cons, List.map_nil,
            reduceCtorEq] at ht
        split at ht <;> try contradiction
        rename_i hT
        obtain rfl := Option.some.inj ht
        obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
        obtain ⟨u', _, rfl, hu, hr⟩ := sortsOf_cons hr
        obtain rfl := sortsOf_nil hr
        refine ⟨_, ite_eq_left hT, ?_⟩
        have hfields : sortsOf (updateFields x block i j a' u') =
            sortsOf (updateFields x block i j a u) := by
          simp only [updateFields, sortsOf, List.map_map]
          refine List.map_congr_left fun k _ => ?_
          simp only [Function.comp]
          split
          · exact hu.symm
          · simp only [__smtx_typeof, ha]
        simp only [__smtx_typeof, fields_sort _ hcons, hfields, ha]
  | _ => exact none

/-- The values that a constructor has been given. -/
private theorem spine_eval (M : SmtModel) (x : native_String) (block : SmtDatatypeDecl) (i : Nat) :
    ∀ vs : List SmtValue, (∀ v ∈ vs, v ≠ .NotValue) →
      let f := vs.foldl (__smtx_model_eval_apply M) (.DtCons x block i)
      (∀ v, v ≠ .NotValue → __smtx_model_eval_apply M f v = .Apply f v) ∧
        __smtx_apply_head_value f = .DtCons x block i ∧
        ∀ k < vs.length, __smtx_apply_arg_nth_value f k vs.length = vs[k]! := by
  intro vs
  induction vs using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨fun v hv => ?_, rfl, by simp⟩
    cases v <;> first | rfl | exact absurd rfl hv
  | append_singleton vs v ih =>
    intro h
    obtain ⟨happly, hhead, hnth⟩ := ih fun w hw => h w (by simp [hw])
    have hv := happly v (h v (by simp))
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hv]
    refine ⟨fun w hw => ?_, hhead, fun k hk => ?_⟩
    · cases w <;> first | rfl | exact absurd rfl hw
    · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hk ⊢
      by_cases hk' : k = vs.length
      · subst hk'
        simp [__smtx_apply_arg_nth_value, native_ite, native_nateq]
      · have hlt : k < vs.length := by omega
        have := hnth k hlt
        simp only [__smtx_apply_arg_nth_value, native_ite, native_nateq, hk', decide_false,
          Bool.false_eq_true, ↓reduceIte, this]
        simp [hlt, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hlt]

private theorem tuple_sels (Ts : List SmtType) :
    __smtx_dt_num_sels (__smtx_dd_lookup tupleName (tupleBlock Ts)) 0 = Ts.length := by
  have : __smtx_dd_lookup tupleName (tupleBlock Ts) = .sum (Ts.foldr .cons .unit) .null := by
    simp [tupleBlock, __smtx_dd_lookup, native_ite, native_streq]
  rw [this]
  show __smtx_dtc_num_sels _ = _
  induction Ts with
  | nil => rfl
  | cons T Ts ih => exact congrArg Nat.succ (ih (by
      simp [tupleBlock, __smtx_dd_lookup, native_ite, native_streq]))

private theorem not_notValue (hW : model_wf W) {t : SmtTerm} (ht : typed t) :
    __smtx_model_eval W t ≠ .NotValue := by
  intro h
  have := eval_type hW ht
  rw [h] at this
  simp [typed, ← this, __smtx_typeof_value] at ht

theorem tupleTerm_eval (hW : Near M W) : ∀ ts : List SmtTerm, (∀ a ∈ ts, typed a) →
    __smtx_model_eval W (tupleTerm (sortsOf ts) ts) =
      (ts.map (__smtx_model_eval W)).foldl (__smtx_model_eval_apply M)
        (.DtCons tupleName (tupleBlock (sortsOf ts)) 0)
  | [], _ => rfl
  | t :: ts, h => by
    have hts : ∀ a ∈ ts, typed a := fun a ha => h a (by simp [ha])
    have ih := tupleTerm_eval hW ts hts
    have hlen : (sortsOf ts).length = ts.length := by simp [sortsOf]
    obtain ⟨_, hhead, hnth⟩ := spine_eval M tupleName (tupleBlock (sortsOf ts)) 0
      (ts.map (__smtx_model_eval W)) (by
        intro v hv
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
        exact not_notValue hW.wf (hts a ha))
    have hsel : ((List.range (sortsOf ts).length).map fun k =>
        SmtTerm.Apply (.DtSel tupleName (tupleBlock (sortsOf ts)) 0 k)
          (tupleTerm (sortsOf ts) ts)).map (__smtx_model_eval W) =
        ts.map (__smtx_model_eval W) := by
      refine List.ext_getElem (by simp [hlen]) fun k h1 h2 => ?_
      have hk : k < ts.length := by simpa using h2
      simp only [List.getElem_map, List.getElem_range]
      rw [selector_eval _ _ _ _ hW, ih, __smtx_model_eval_dt_sel, hhead, tuple_sels, hlen]
      have := hnth k (by simpa using hk)
      rw [List.length_map] at this
      simp only [native_veq, decide_true, native_ite, ↓reduceIte, this]
      simp [hk]
    show __smtx_model_eval W (List.foldl .Apply (.Apply (.DtCons ..) t) _) = _
    rw [fields_eval hW _ (f := .Apply _ t) trivial, hsel, List.map_cons, List.foldl_cons]
    congr 1
    exact fields_eval hW [t] (f := .DtCons ..) trivial

theorem tupleTerm_sort : ∀ {ts ts' : List SmtTerm}, sortsOf ts = sortsOf ts' →
    __smtx_typeof (tupleTerm (sortsOf ts) ts) = __smtx_typeof (tupleTerm (sortsOf ts) ts')
  | [], _, h => by rw [sortsOf_nil h]
  | t :: ts, _, h => by
    obtain ⟨t', ts', rfl, ht, hts⟩ := sortsOf_cons h
    have ih := tupleTerm_sort hts
    show __smtx_typeof (List.foldl .Apply (.Apply (.DtCons ..) t) _) =
      __smtx_typeof (List.foldl .Apply (.Apply (.DtCons ..) t') _)
    rw [fields_sort _ (f := .Apply _ t) trivial, fields_sort _ (f := .Apply _ t') trivial]
    have hhead := (fields_sort [t] (f := .DtCons tupleName
        (tupleBlock (__smtx_typeof t :: sortsOf ts)) 0) trivial).trans
      ((congrArg (fun Ts => List.foldl __smtx_typeof_apply _ Ts)
        (show sortsOf [t] = sortsOf [t'] by simp [sortsOf, ht])).trans
        (fields_sort [t'] (f := .DtCons tupleName
          (tupleBlock (__smtx_typeof t :: sortsOf ts)) 0) trivial).symm)
    simp only [List.foldl_cons, List.foldl_nil] at hhead
    rw [show __smtx_typeof (.Apply (.DtCons tupleName (tupleBlock (__smtx_typeof t :: sortsOf ts)) 0)
      t) = _ from hhead]
    congr 1
    simp only [sortsOf, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [sortsOf] at ih
    simp only [Function.comp, __smtx_typeof, ih]

theorem tuple_agrees (M : SmtModel) : Builds M tuple newTupleTerm where
  eval {W ts t} hW hts ht := by
    unfold newTupleTerm at ht
    split at ht <;> try contradiction
    rename_i hn
    obtain rfl := Option.some.inj ht
    have hne : (ts.map (__smtx_model_eval W)).isEmpty = false := by
      cases ts <;> simp_all
    have hsorts : (ts.map (__smtx_model_eval W)).map __smtx_typeof_value = sortsOf ts := by
      rw [List.map_map, sortsOf]
      exact List.map_congr_left fun a ha => eval_type hW.wf (hts a ha)
    simp only [tuple, hne, Bool.false_eq_true, ↓reduceIte, hsorts, tupleTerm_eval hW ts hts]
  sort {ts ts' t} hs ht := by
    unfold newTupleTerm at ht ⊢
    split at ht <;> try contradiction
    rename_i hn
    obtain rfl := Option.some.inj ht
    have hlen : ts'.length = ts.length := by
      simpa [sortsOf] using (congrArg List.length hs).symm
    refine ⟨_, ite_eq_right ?_, (tupleTerm_sort hs).symm⟩
    simpa only [List.isEmpty_iff_length_eq_zero, hlen] using hn

/-- The sorts of the arguments' values are the sorts of the arguments. -/
private theorem value_sorts (hW : model_wf W) {ts : List SmtTerm} (hts : ∀ a ∈ ts, typed a) :
    (ts.map (__smtx_model_eval W)).map __smtx_typeof_value = sortsOf ts := by
  rw [List.map_map, sortsOf]
  exact List.map_congr_left fun a ha => eval_type hW (hts a ha)

theorem instance_agrees (M : SmtModel) (Ts : List SmtType) (op : SmtLib.DatatypeOp) :
    Builds M (instanceOp Ts op) (instanceTerm Ts op) where
  eval {W ts t} hW hts ht := by
    simp only [instanceOp, instanceTerm, value_sorts hW.wf hts] at ht ⊢
    split at ht <;> try contradiction
    rename_i h
    simp only [h]
    exact (datatype_agrees M _ op).eval hW hts ht
  sort {ts ts' t} hs ht := by
    simp only [instanceTerm] at ht ⊢
    split at ht <;> try contradiction
    exact (datatype_agrees M _ op).sort hs ht

theorem ofTuple_agrees (M : SmtModel) (i : Nat) (op : SmtLib.DatatypeOp) :
    Builds M (ofTuple i op) (ofTupleTerm i op) where
  eval {W ts t} hW hts ht := by
    have hhead : (ts.map (__smtx_model_eval W)).head?.map __smtx_typeof_value =
        (sortsOf ts).head? := by
      rw [← value_sorts hW.wf hts, List.head?_map, List.head?_map, List.head?_map]
    simp only [ofTuple, ofTupleTerm, hhead] at ht ⊢
    split at ht <;> try contradiction
    rename_i hT
    split at ht <;> try contradiction
    rename_i hc
    simp only [hT, ite_eq_left hc]
    exact (datatype_agrees M _ op).eval hW hts ht
  sort {ts ts' t} hs ht := by
    simp only [ofTupleTerm] at ht ⊢
    split at ht <;> try contradiction
    split at ht <;> try contradiction
    rename_i hc
    simp only [ite_eq_left hc]
    exact (datatype_agrees M _ op).sort hs ht

end Noesis.LogosTheories
