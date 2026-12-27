import EremosWords
import EremosTexts

/-!
# The terms that Eremos reads

Eremos has few operators, and its reader writes the others with them: `(< a b)` is
`(not (<= b a))`, for example. It nests `and` and `+` to the left, without the units that CPC adds.
`builders` has these terms for Booleans, integers and reals, `EremosWords.lean` for
bit-vectors, and `EremosTexts.lean` for strings. We prove that they mean what `Theories.lean` says. So `Reader.lean` can read a file as
Eremos should, and the two readings can be compared.
-/

namespace Noesis.EremosTerms

set_option autoImplicit false

open Smtm SmtEval LogosTheories
open SmtLib (symbolName)

attribute [local instance] EremosWords.style

/-! ## The terms -/

/-- `(and (and a b) c)` -/
def conjunction : List SmtTerm → Option SmtTerm
  | [] => none
  | a :: as => some (as.foldl .and a)

/-- `f a b`, `f b c`, ... -/
def links {α : Type} (f : α → α → α) (as : List α) : List α := List.zipWith f as as.tail

/-- `f a b`, `f a c`, ..., `f b c`, ... -/
def pairs {α : Type} (f : α → α → α) : List α → List α
  | [] => []
  | a :: as => as.map (f a) ++ pairs f as

def chainTerm (f : SmtTerm → SmtTerm → SmtTerm) : Builder := fun _ ts => conjunction (links f ts)

def differTerm (a b : SmtTerm) : SmtTerm := .not (.eq a b)

/-- What Eremos's node for terms that are distinct stands for. -/
def allDistinct : List SmtTerm → SmtTerm
  | [] => .Boolean true
  | a :: as => as.foldr (fun b t => .and (differTerm a b) t) (allDistinct as)

def isDeclared : SmtType → Bool | .USort _ => true | _ => false

def pairwiseTerm : Builder := fun _ ts => conjunction (pairs differTerm ts)

/-- Whether terms are equal. For regular expressions, Eremos has a term of its own. -/
def equalTerm : Builder := fun Ts ts =>
  if Ts.all (· = .RegLan) then arithTerm (chainTerm EremosTexts.sameTerm) Ts ts
  else arithTerm (chainTerm .eq) Ts ts

/-- Whether terms are distinct. Eremos reads this for two regular expressions, and not for more. -/
def differentTerm : Builder := fun Ts ts =>
  match Ts, ts with
  | [.RegLan, .RegLan], [a, b] => some (.not (EremosTexts.sameTerm a b))
  | Ts, ts => arithTerm pairwiseTerm Ts ts

def allDistinctTerm : Builder := fun _ ts => if ts.length < 2 then none else some (allDistinct ts)

/-- Outside of quantifiers, Eremos has one node for `least` or more terms of a declared sort, or ten
or more numbers. -/
def distinctTerm (least : Nat) : Builder := fun Ts ts =>
  if least ≤ Ts.length ∧ Ts.all isDeclared ∨ 10 ≤ Ts.length ∧ Ts.all isNumber then
    arithTerm allDistinctTerm Ts ts
  else differentTerm Ts ts

/-- `(and a)` is `(and a a)`. -/
def orTwice (f : SmtTerm → SmtTerm → SmtTerm) : Builder := fun
  | [T], [a] => if T = .Bool then some (f a a) else none
  | Ts, ts => leftTerm f Ts ts

/-- The opposite of a term of sort `T`. That of a literal is a literal. -/
def negTerm (T : SmtType) : SmtTerm → SmtTerm
  | .Numeral n => .Numeral (-n)
  | .Rational q => .Rational (-q)
  | t => .mult (if T = .Real then .Rational (-1) else .Numeral (-1)) t

/-- `(- a b)` is `(+ a (- b))`. -/
def minusTerm : Builder := fun
  | [T], [a] => some (negTerm T a)
  | _ :: Ts, a :: b :: rest => some ((List.zipWith negTerm Ts (b :: rest)).foldl .plus a)
  | _, _ => none

def absTerm (T : SmtType) (a : SmtTerm) : SmtTerm :=
  .ite (.leq (if T = .Real then .Rational 0 else .Numeral 0) a) a (negTerm T a)

def toRealTerm (T : SmtType) (a : SmtTerm) : SmtTerm := if T = .Real then a else asReal a

/-- Division by a literal is a product, and that of two literals is a literal. -/
def ratioTerm (a b : SmtTerm) : SmtTerm :=
  match b with
  | .Rational y =>
    if y = 0 then .qdiv a b else
    match a with
    | .Rational x => .Rational (x / y)
    | a => .mult (.Rational y⁻¹) a
  | b => .qdiv a b

def divideTerm : Builder := fun Ts ts =>
  if Ts.all isNumber then leftAssoc ratioTerm (toReals Ts ts) else none

def builders : List (String × Builder) := [
  ("true", constantTerm (.Boolean true)),
  ("false", constantTerm (.Boolean false)),
  ("not", unaryTerm .not),
  ("and", orTwice .and),
  ("or", orTwice .or),
  ("=>", rightTerm fun a b => .or (.not a) b),
  ("xor", leftTerm differTerm),
  ("=", equalTerm),
  ("distinct", differentTerm),
  ("ite", iteTerm),
  ("+", arithTerm (leftTerm .plus)),
  ("*", arithTerm (leftTerm .mult)),
  ("-", arithTerm minusTerm),
  ("<", arithTerm (chainTerm fun a b => .not (.leq b a))),
  ("<=", arithTerm (chainTerm .leq)),
  (">", arithTerm (chainTerm fun a b => .not (.leq a b))),
  (">=", arithTerm (chainTerm fun a b => .leq b a)),
  ("div", leftTerm .div),
  ("mod", binaryTerm .mod),
  ("abs", sortedTerm absTerm),
  ("/", divideTerm),
  ("to_real", sortedTerm toRealTerm),
  ("to_int", unaryTerm .to_int),
  ("is_int", unaryTerm fun a => .eq (.to_real (.to_int a)) a),
  ("select", selectTerm),
  ("store", storeTerm)]

def builder (x : String) : Option Builder :=
  (EremosTexts.builder x).or ((builders ++ EremosWords.builders).lookup x)

def outerBuilder (x : String) : Option Builder :=
  if x = "distinct" then some (distinctTerm 10) else builder x

def assertedBuilder (x : String) : Option Builder :=
  if x = "distinct" then some (distinctTerm 3) else builder x

def indexedBuilder (f : String) (indices : List String) : Option Builder := do
  match ← symbolName f, numerals indices with
  | "divisible", some [n] =>
    if n = 0 then none
    else some (unaryTerm fun a => .eq (.mod a (.Numeral n)) (.Numeral 0))
  | "re.^", some [n] => some (unaryTerm (.re_exp (.Numeral n)))
  | "re.loop", some [i, j] => some (unaryTerm (.re_loop (.Numeral i) (.Numeral j)))
  | "char", _ => (charConstant indices).map fun n => constantTerm (.String [n])
  | x, _ => EremosWords.indexedBuilder x indices

/-- How often a term repeats its arguments. -/
def copies (x : String) (indices : List String) (arguments : Nat) : Nat :=
  if ["and", "or"].contains x then if arguments = 1 then 2 else 1
  else if ["=", "<", "<=", ">", ">="].contains x then if arguments = 2 then 1 else 2
  else if x = "distinct" then arguments - 1
  else if x = "abs" then 3
  else if x = "is_int" then 2
  else EremosWords.copies x indices * EremosTexts.copies x

/-! ## Nesting to the left -/

/-- Nested to the left without a unit, or to the right with one. -/
private theorem foldr_eq_foldl {α : Type} {f : α → α → α}
    (assoc : ∀ a b c, f (f a b) c = f a (f b c)) {a u : α} (hu : ∀ b, f (f a b) u = f a b) (b : α)
    (as : List α) : (a :: b :: as).foldr f u = (b :: as).foldl f a :=
  EremosWords.foldr_eq_foldl (P := fun _ => True) (fun _ _ _ _ => trivial)
    (fun a b c _ _ _ => assoc a b c) trivial trivial (fun b _ => hu b) trivial as fun _ _ => trivial

private theorem and_assoc' (a b c : SmtValue) :
    __smtx_model_eval_and (__smtx_model_eval_and a b) c =
      __smtx_model_eval_and a (__smtx_model_eval_and b c) := by
  cases a <;> try rfl
  cases b <;> try rfl
  cases c <;> try rfl
  simp [__smtx_model_eval_and, native_and, Bool.and_assoc]

private theorem or_assoc' (a b c : SmtValue) :
    __smtx_model_eval_or (__smtx_model_eval_or a b) c =
      __smtx_model_eval_or a (__smtx_model_eval_or b c) := by
  cases a <;> try rfl
  cases b <;> try rfl
  cases c <;> try rfl
  simp [__smtx_model_eval_or, native_or, Bool.or_assoc]

private theorem plus_assoc (a b c : SmtValue) :
    __smtx_model_eval_plus (__smtx_model_eval_plus a b) c =
      __smtx_model_eval_plus a (__smtx_model_eval_plus b c) := by
  cases a <;> try rfl
  all_goals
    cases b <;> try rfl
    all_goals cases c <;> first
      | rfl
      | simp [__smtx_model_eval_plus, native_zplus, native_rplus, add_assoc]

private theorem mult_assoc (a b c : SmtValue) :
    __smtx_model_eval_mult (__smtx_model_eval_mult a b) c =
      __smtx_model_eval_mult a (__smtx_model_eval_mult b c) := by
  cases a <;> try rfl
  all_goals
    cases b <;> try rfl
    all_goals cases c <;> first
      | rfl
      | simp [__smtx_model_eval_mult, native_zmult, native_rmult, mul_assoc]

private theorem and_unit (a b : SmtValue) :
    __smtx_model_eval_and (__smtx_model_eval_and a b) (.Boolean true) =
      __smtx_model_eval_and a b := by
  cases a <;> try rfl
  cases b <;> try rfl
  simp [__smtx_model_eval_and, native_and]

private theorem or_unit (a b : SmtValue) :
    __smtx_model_eval_or (__smtx_model_eval_or a b) (.Boolean false) =
      __smtx_model_eval_or a b := by
  cases a <;> try rfl
  cases b <;> try rfl
  simp [__smtx_model_eval_or, native_or]

private theorem plus_unit (a b : SmtValue) :
    __smtx_model_eval_plus (__smtx_model_eval_plus a b) (number 0 (__smtx_typeof_value a)) =
      __smtx_model_eval_plus a b := by
  cases a <;> try rfl
  all_goals
    cases b <;> try rfl
    simp [__smtx_model_eval_plus, number, __smtx_typeof_value, native_zplus, native_rplus,
      native_rat_to_real]

private theorem mult_unit (a b : SmtValue) :
    __smtx_model_eval_mult (__smtx_model_eval_mult a b) (number 1 (__smtx_typeof_value a)) =
      __smtx_model_eval_mult a b := by
  cases a <;> try rfl
  all_goals
    cases b <;> try rfl
    simp [__smtx_model_eval_mult, number, __smtx_typeof_value, native_zmult, native_rmult,
      native_rat_to_real]

variable {M : SmtModel}

private theorem sorts_and : Sorts2 .and := by sorts

/-- `(f (f a b) c)`, where CPC writes `(f a (f b (f c unit)))`. -/
private theorem joined {f : SmtValue → SmtValue → SmtValue} {g : SmtTerm → SmtTerm → SmtTerm}
    {unit : SmtType → SmtValue} (assoc : ∀ a b c, f (f a b) c = f a (f b c))
    (hu : ∀ a b, f (f a b) (unit (__smtx_typeof_value a)) = f a b)
    (h : ∀ W a b, __smtx_model_eval W (g a b) = f (__smtx_model_eval W a) (__smtx_model_eval W b))
    (hg : Sorts2 g) : Builds M (nary f unit) (leftTerm g) where
  eval {W ts t} hW hts ht := by
    have := (Builds.left (M := M) h hg).eval hW hts ht
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩ <;> simp only [leftTerm, leftAssoc, reduceCtorEq] at ht
    refine Eq.trans ?_ this
    exact congrArg some (foldr_eq_foldl assoc (hu _) _ _)
  sort hs ht := (Builds.left (M := M) h hg).sort hs ht

/-- An operator that CPC, but not Eremos, applies to one argument. -/
private theorem skipOne {T : SmtType → Bool} {f : Meaning} {g : Builder} (h : Builds M f g)
    (h1 : ∀ T a, g [T] [a] = none) : Builds M (orOne T f) g where
  eval {W ts t} hW hts ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩
    · exact h.eval hW hts ht
    · rw [sortsOf, List.map_cons, List.map_nil, h1] at ht
      contradiction
    · exact h.eval hW hts ht
  sort := h.sort

private theorem arith_one {f : SmtTerm → SmtTerm → SmtTerm} (T : SmtType) (a : SmtTerm) :
    arithTerm (leftTerm f) [T] [a] = none := by
  unfold arithTerm
  split <;> rfl

private theorem twice {f : SmtValue → SmtValue → SmtValue} {g : SmtTerm → SmtTerm → SmtTerm}
    {F : Meaning} (h : Builds M F (leftTerm g))
    (hf : ∀ W a b, __smtx_model_eval W (g a b) = f (__smtx_model_eval W a) (__smtx_model_eval W b))
    (hg : Sorts2 g) (same : ∀ b, f (.Boolean b) (.Boolean b) = .Boolean b) :
    Builds M (orOne isBool F) (orTwice g) where
  eval {W ts t} hW hts ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩
    · exact h.eval hW hts ht
    · simp only [orTwice, sortsOf, List.map_cons, List.map_nil] at ht
      split at ht <;> try contradiction
      rename_i hT
      obtain rfl := Option.some.inj ht
      obtain ⟨b, hb⟩ := smt_model_eval_bool_is_boolean W hW.wf a hT
      simp only [orOne, List.map_cons, List.map_nil, hf, hb, same]
      rfl
    · exact h.eval hW hts ht
  sort {ts ts' t} hs ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩
    · obtain rfl := sortsOf_nil hs
      exact h.sort rfl ht
    · obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
      obtain rfl := sortsOf_nil hr
      simp only [orTwice, sortsOf, List.map_cons, List.map_nil] at ht ⊢
      split at ht <;> try contradiction
      rename_i hT
      obtain rfl := Option.some.inj ht
      exact ⟨_, ite_eq_left hT, (hg _ _ _ _ ha ha).symm⟩
    · obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
      obtain ⟨b', _, rfl, hb, hr⟩ := sortsOf_cons hr
      exact h.sort hs ht

/-! ## Conjunctions -/

private theorem conjunction_eval (W : SmtModel) {ts : List SmtTerm} {t : SmtTerm}
    (h : conjunction ts = some t) (hb : ∀ t, ts = [t] → ∃ b, __smtx_model_eval W t = .Boolean b) :
    __smtx_model_eval W t =
      (ts.map (__smtx_model_eval W)).foldr __smtx_model_eval_and (.Boolean true) := by
  have go : ∀ (as : List SmtTerm) (a : SmtTerm), __smtx_model_eval W (as.foldl .and a) =
      (as.map (__smtx_model_eval W)).foldl __smtx_model_eval_and (__smtx_model_eval W a) := by
    intro as
    induction as with
    | nil => intro a; rfl
    | cons b as ih => intro a; rw [List.foldl_cons, ih]; rfl
  rcases ts with _ | ⟨a, _ | ⟨b, as⟩⟩ <;>
    simp only [conjunction, reduceCtorEq, Option.some.injEq] at h
  · subst h
    obtain ⟨b, hb⟩ := hb _ rfl
    simp [hb, __smtx_model_eval_and, native_and]
  · subst h
    exact (go _ _).trans (foldr_eq_foldl and_assoc' (and_unit _) _ _).symm

private theorem conjunction_sort {ts ts' : List SmtTerm} {t : SmtTerm}
    (hs : sortsOf ts = sortsOf ts') (h : conjunction ts = some t) :
    ∃ t', conjunction ts' = some t' ∧ __smtx_typeof t' = __smtx_typeof t := by
  have go : ∀ (as as' : List SmtTerm) (a a' : SmtTerm), sortsOf as = sortsOf as' →
      __smtx_typeof a = __smtx_typeof a' →
      __smtx_typeof (as'.foldl .and a') = __smtx_typeof (as.foldl .and a) := by
    intro as
    induction as with
    | nil => intro as' a a' hs ha; rw [sortsOf_nil hs]; exact ha.symm
    | cons b as ih =>
      intro as' a a' hs ha
      obtain ⟨b', as', rfl, hb, hs⟩ := sortsOf_cons hs
      exact ih as' (.and a b) (.and a' b') hs (sorts_and _ _ _ _ ha hb)
  cases ts with
  | nil => contradiction
  | cons a as =>
    obtain rfl := Option.some.inj h
    obtain ⟨a', as', rfl, ha, hs⟩ := sortsOf_cons hs
    exact ⟨_, rfl, go _ _ _ _ hs ha⟩

private theorem links_sorts {g : SmtTerm → SmtTerm → SmtTerm} (hg : Sorts2 g) :
    ∀ {ts ts' : List SmtTerm}, sortsOf ts = sortsOf ts' →
      sortsOf (links g ts) = sortsOf (links g ts') := by
  intro ts
  induction ts with
  | nil => intro ts' hs; rw [sortsOf_nil hs]
  | cons a ts ih =>
    intro ts' hs
    obtain ⟨a', ts', rfl, ha, hr⟩ := sortsOf_cons hs
    have := ih hr
    cases ts with
    | nil => rw [sortsOf_nil hr]; rfl
    | cons b ts =>
      obtain ⟨b', ts', rfl, hb, _⟩ := sortsOf_cons hr
      exact List.cons_eq_cons.mpr ⟨hg _ _ _ _ ha hb, this⟩

private theorem chain_ok {f : SmtValue → SmtValue → SmtValue} {g : SmtTerm → SmtTerm → SmtTerm}
    (h : ∀ W a b, __smtx_model_eval W (g a b) = f (__smtx_model_eval W a) (__smtx_model_eval W b))
    (hg : Sorts2 g) : Builds M (chain f) (chainTerm g) where
  eval {W ts t} _ _ ht := by
    have hlinks : ∀ ts : List SmtTerm, (links g ts).map (__smtx_model_eval W) =
        links f (ts.map (__smtx_model_eval W)) := by
      intro ts
      induction ts with
      | nil => rfl
      | cons a ts ih =>
        cases ts with
        | nil => rfl
        | cons b ts => exact List.cons_eq_cons.mpr ⟨h _ _ _, ih⟩
    have hfold : ∀ vs : List SmtValue, chainable.links f __smtx_model_eval_and (.Boolean true) vs =
        (links f vs).foldr __smtx_model_eval_and (.Boolean true) := by
      intro vs
      induction vs with
      | nil => rfl
      | cons a vs ih =>
        cases vs with
        | nil => rfl
        | cons b vs => exact congrArg (__smtx_model_eval_and (f a b)) ih
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, ts⟩⟩⟩
    · contradiction
    · contradiction
    · obtain rfl := Option.some.inj ht
      exact congrArg some (h _ _ _).symm
    · refine congrArg some ((hfold _).trans ?_)
      rw [← List.map_cons, ← List.map_cons, ← List.map_cons, ← hlinks]
      exact (conjunction_eval W ht (by simp [links])).symm
  sort hs ht := conjunction_sort (links_sorts hg hs) ht

/-! ## Distinct terms -/

private theorem pairs_fold (f : SmtValue → SmtValue → SmtValue) (vs : List SmtValue) :
    LogosTheories.pairwise.all f __smtx_model_eval_and (.Boolean true) vs =
      (pairs f vs).foldr __smtx_model_eval_and (.Boolean true) := by
  have one : ∀ vs : List SmtValue, __smtx_model_eval_and (.Boolean true)
      (vs.foldr __smtx_model_eval_and (.Boolean true)) =
      vs.foldr __smtx_model_eval_and (.Boolean true) := by
    intro vs
    cases vs with
    | nil => rfl
    | cons a vs =>
      rw [List.foldr_cons]
      generalize vs.foldr _ _ = b
      cases a <;> try rfl
      cases b <;> rfl
  have join : ∀ us vs : List SmtValue, __smtx_model_eval_and
      (us.foldr __smtx_model_eval_and (.Boolean true))
      (vs.foldr __smtx_model_eval_and (.Boolean true)) =
      (us ++ vs).foldr __smtx_model_eval_and (.Boolean true) := by
    intro us vs
    induction us with
    | nil => exact one vs
    | cons a us ih => rw [List.foldr_cons, and_assoc', ih]; rfl
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    rw [pairs, ← join, ← ih, List.foldr_map]
    rfl

private theorem differ_boolean (a b : SmtValue) : ∃ c, differ a b = .Boolean c := by
  unfold differ __smtx_model_eval_eq
  split <;> exact ⟨_, rfl⟩

private theorem pairs_map (W : SmtModel) (ts : List SmtTerm) :
    (pairs differTerm ts).map (__smtx_model_eval W) =
      pairs differ (ts.map (__smtx_model_eval W)) := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    simp only [pairs, List.map_append, ih, List.map_cons, List.map_map]
    rfl

private theorem pairs_mem {ts : List SmtTerm} {t : SmtTerm} (h : t ∈ pairs differTerm ts) :
    ∃ a b, t = differTerm a b := by
  induction ts with
  | nil => simp [pairs] at h
  | cons a ts ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      exact ⟨a, b, rfl⟩
    · exact ih h

private theorem sorts_differ : Sorts2 differTerm := by
  unfold differTerm
  sorts

private theorem pairs_sorts : ∀ {ts ts' : List SmtTerm}, sortsOf ts = sortsOf ts' →
    sortsOf (pairs differTerm ts) = sortsOf (pairs differTerm ts') := by
  have row : ∀ {ts ts' : List SmtTerm} {a a' : SmtTerm}, sortsOf ts = sortsOf ts' →
      __smtx_typeof a = __smtx_typeof a' →
      sortsOf (ts.map (differTerm a)) = sortsOf (ts'.map (differTerm a')) := by
    intro ts
    induction ts with
    | nil => intro ts' a a' hs _; rw [sortsOf_nil hs]; rfl
    | cons b ts ih =>
      intro ts' a a' hs ha
      obtain ⟨b', ts', rfl, hb, hs⟩ := sortsOf_cons hs
      exact List.cons_eq_cons.mpr ⟨sorts_differ _ _ _ _ ha hb, ih hs ha⟩
  intro ts
  induction ts with
  | nil => intro ts' hs; rw [sortsOf_nil hs]
  | cons a ts ih =>
    intro ts' hs
    obtain ⟨a', ts', rfl, ha, hs⟩ := sortsOf_cons hs
    simp only [pairs, sortsOf, List.map_append]
    exact congrArg₂ _ (row hs ha) (ih hs)

private theorem pairwise_ok :
    Builds M (fun _ => pairwise differ __smtx_model_eval_and (.Boolean true)) pairwiseTerm where
  eval {W ts t} _ _ ht := by
    have hb : ∀ t, pairs differTerm ts = [t] → ∃ b, __smtx_model_eval W t = .Boolean b := by
      intro t ht
      obtain ⟨a, b, rfl⟩ := pairs_mem (ht ▸ List.mem_singleton_self t)
      exact differ_boolean _ _
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩
    · contradiction
    · contradiction
    · refine congrArg some ((pairs_fold _ _).trans ?_)
      rw [conjunction_eval W ht hb, pairs_map]
      rfl
  sort hs ht := conjunction_sort (pairs_sorts hs) ht

private theorem allDistinct_eval (W : SmtModel) (ts : List SmtTerm) :
    __smtx_model_eval W (allDistinct ts) =
      (pairs differ (ts.map (__smtx_model_eval W))).foldr __smtx_model_eval_and (.Boolean true) := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    rw [List.map_cons, pairs, List.foldr_append, ← ih, List.foldr_map, List.foldr_map]
    clear ih
    simp only [allDistinct]
    generalize allDistinct ts = u
    induction ts with
    | nil => rfl
    | cons b ts ih => rw [List.foldr_cons, List.foldr_cons, ← ih]; rfl

private theorem allDistinct_sort : ∀ {ts ts' : List SmtTerm}, sortsOf ts = sortsOf ts' →
    __smtx_typeof (allDistinct ts) = __smtx_typeof (allDistinct ts') := by
  have row : ∀ {ts ts' : List SmtTerm} {a a' u u' : SmtTerm}, sortsOf ts = sortsOf ts' →
      __smtx_typeof a = __smtx_typeof a' → __smtx_typeof u = __smtx_typeof u' →
      __smtx_typeof (ts.foldr (fun b t => .and (differTerm a b) t) u) =
        __smtx_typeof (ts'.foldr (fun b t => .and (differTerm a' b) t) u') := by
    intro ts
    induction ts with
    | nil => intro ts' a a' u u' hs _ hu; rw [sortsOf_nil hs]; exact hu
    | cons b ts ih =>
      intro ts' a a' u u' hs ha hu
      obtain ⟨b', ts', rfl, hb, hs⟩ := sortsOf_cons hs
      exact sorts_and _ _ _ _ (sorts_differ _ _ _ _ ha hb) (ih hs ha hu)
  intro ts
  induction ts with
  | nil => intro ts' hs; rw [sortsOf_nil hs]
  | cons a ts ih =>
    intro ts' hs
    obtain ⟨a', ts', rfl, ha, hs⟩ := sortsOf_cons hs
    exact row hs ha (ih hs)

private theorem allDistinct_ok :
    Builds M (fun _ => pairwise differ __smtx_model_eval_and (.Boolean true)) allDistinctTerm where
  eval {W ts t} _ _ ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩
    · contradiction
    · contradiction
    · obtain rfl := Option.some.inj ht
      exact congrArg some ((pairs_fold _ _).trans (allDistinct_eval W (a :: b :: ts)).symm)
  sort {ts ts' t} hs ht := by
    have hl : ts.length = ts'.length := by simpa [sortsOf] using congrArg List.length hs
    unfold allDistinctTerm at ht ⊢
    rw [← hl]
    split at ht
    · contradiction
    · rename_i h
      obtain rfl := Option.some.inj ht
      exact ⟨_, ite_eq_right h, (allDistinct_sort hs).symm⟩

private theorem equal_ok : Builds M (arith (chain __smtx_model_eval_eq)) equalTerm where
  eval {W ts t} hW hts ht := by
    unfold equalTerm at ht
    split at ht
    · exact (Builds.arith (chain_ok (fun W a b => EremosTexts.sameTerm_eval W a b)
        EremosTexts.sameTerm_sort)).eval hW hts ht
    · exact (Builds.arith (chain_ok (fun _ _ _ => rfl) (by sorts))).eval hW hts ht
  sort {ts ts' t} hs ht := by
    unfold equalTerm at ht ⊢
    split at ht
    · rename_i h
      obtain ⟨t', ht', hT⟩ := (Builds.arith (M := M) (chain_ok
        (fun W a b => EremosTexts.sameTerm_eval W a b) EremosTexts.sameTerm_sort)).sort hs ht
      exact ⟨t', (ite_eq_left h).trans ht', hT⟩
    · rename_i h
      obtain ⟨t', ht', hT⟩ := (Builds.arith (M := M) (chain_ok (g := .eq) (fun _ _ _ => rfl)
        (by sorts))).sort hs ht
      exact ⟨t', (ite_eq_right h).trans ht', hT⟩

private theorem different_ok :
    Builds M (arith fun _ => pairwise differ __smtx_model_eval_and (.Boolean true)) differentTerm where
  eval {W ts t} hW hts ht := by
    unfold differentTerm at ht
    split at ht
    · rename_i a b hs
      obtain rfl := Option.some.inj ht
      have h := (Builds.arith (M := M) pairwise_ok).eval (t := .not (.eq a b)) hW hts (by rw [hs]; rfl)
      rw [h]
      simp only [__smtx_model_eval, EremosTexts.sameTerm_eval]
    · exact (Builds.arith pairwise_ok).eval hW hts ht
  sort {ts ts' t} hs ht := by
    unfold differentTerm at ht
    split at ht
    · rename_i a b h
      obtain rfl := Option.some.inj ht
      obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
      obtain ⟨b', _, rfl, hb, hr⟩ := sortsOf_cons hr
      obtain rfl := sortsOf_nil hr
      rw [h]
      refine ⟨_, rfl, ?_⟩
      simp only [__smtx_typeof.eq_def (.not _), EremosTexts.sameTerm_sort _ _ _ _ ha hb]
    · rename_i hne
      obtain ⟨t', ht', hT⟩ := (Builds.arith (M := M) pairwise_ok).sort hs ht
      refine ⟨t', ?_, hT⟩
      unfold differentTerm
      split
      · rename_i a' b' h
        obtain ⟨a, _, rfl, _, hr⟩ := sortsOf_cons hs.symm
        obtain ⟨b, _, rfl, _, hr⟩ := sortsOf_cons hr
        obtain rfl := sortsOf_nil hr
        exact absurd rfl (hne a b h)
      · exact ht'

private theorem distinct_ok (least : Nat) :
    Builds M (arith fun _ => pairwise differ __smtx_model_eval_and (.Boolean true))
      (distinctTerm least) where
  eval {W ts t} hW hts ht := by
    unfold distinctTerm at ht
    split at ht
    · exact (Builds.arith allDistinct_ok).eval hW hts ht
    · exact different_ok.eval hW hts ht
  sort {ts ts' t} hs ht := by
    unfold distinctTerm at ht ⊢
    split at ht
    · rename_i h
      obtain ⟨t', ht', hT⟩ := (Builds.arith (M := M) allDistinct_ok).sort hs ht
      exact ⟨t', (ite_eq_left h).trans ht', hT⟩
    · rename_i h
      obtain ⟨t', ht', hT⟩ := (different_ok (M := M)).sort hs ht
      exact ⟨t', (ite_eq_right h).trans ht', hT⟩

/-! ## Arithmetic -/

/-- The sort of `negTerm T a`, where `a` has the sort `T`. -/
private def negSort (T : SmtType) : SmtType :=
  if T = .Real then .Real else __smtx_typeof_arith_overload_op_2 .Int T

private theorem negTerm_sort (a : SmtTerm) :
    __smtx_typeof (negTerm (__smtx_typeof a) a) = negSort (__smtx_typeof a) := by
  unfold negTerm negSort
  split
  · rfl
  · rfl
  · split <;> rename_i h <;> simp [__smtx_typeof, h, __smtx_typeof_arith_overload_op_2]

private theorem negTerm_eval {W : SmtModel} (hW : model_wf W) {a : SmtTerm} (ha : typed a) :
    __smtx_model_eval W (negTerm (__smtx_typeof a) a) =
      __smtx_model_eval_uneg (__smtx_model_eval W a) := by
  have hT := eval_type hW ha
  unfold negTerm
  split
  · rfl
  · simp [__smtx_model_eval, __smtx_model_eval_uneg, native_rat_to_real, native_rneg]
  · simp only [__smtx_model_eval]
    cases hv : __smtx_model_eval W a <;> rw [hv] at hT <;> split <;> rename_i h <;>
      first
      | (rw [h] at hT; contradiction)
      | exact absurd hT.symm h
      | rfl
      | simp [__smtx_model_eval, __smtx_model_eval_mult, __smtx_model_eval_uneg, native_zmult,
          native_zneg, native_rmult, native_rneg, native_rat_to_real]

private theorem minus_eval (a b : SmtValue) :
    __smtx_model_eval_plus a (__smtx_model_eval_uneg b) = __smtx_model_eval__ a b := by
  cases a <;> cases b <;> rfl

private theorem negTerms_sorts : ∀ {ts ts' : List SmtTerm}, sortsOf ts = sortsOf ts' →
    sortsOf (List.zipWith negTerm (sortsOf ts) ts) =
      sortsOf (List.zipWith negTerm (sortsOf ts') ts') := by
  intro ts
  induction ts with
  | nil => intro ts' hs; rw [sortsOf_nil hs]
  | cons a ts ih =>
    intro ts' hs
    obtain ⟨a', ts', rfl, ha, hs⟩ := sortsOf_cons hs
    exact List.cons_eq_cons.mpr
      ⟨(negTerm_sort a).trans ((congrArg negSort ha).trans (negTerm_sort a').symm), ih hs⟩

private theorem minus_ok : Builds M LogosTheories.minus minusTerm where
  eval {W ts t} hW hts ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩
    · contradiction
    · obtain rfl := Option.some.inj ht
      exact congrArg some (negTerm_eval hW.wf (hts a (by simp))).symm
    · obtain rfl := Option.some.inj ht
      have go : ∀ (ts : List SmtTerm) (a : SmtTerm), (∀ b ∈ ts, typed b) →
          (ts.map (__smtx_model_eval W)).foldl __smtx_model_eval__ (__smtx_model_eval W a) =
            __smtx_model_eval W ((List.zipWith negTerm (sortsOf ts) ts).foldl .plus a) := by
        intro ts
        induction ts with
        | nil => intro a _; rfl
        | cons b ts ih =>
          intro a h
          refine Eq.trans ?_ (ih (.plus a (negTerm (__smtx_typeof b) b))
            fun c hc => h c (by simp [hc]))
          rw [List.map_cons, List.foldl_cons, ← minus_eval, ← negTerm_eval hW.wf (h b (by simp))]
          rfl
      exact congrArg some (go (b :: ts) a fun c hc => hts c (List.mem_cons_of_mem _ hc))
  sort {ts ts' t} hs ht := by
    rcases ts with _ | ⟨a, _ | ⟨b, ts⟩⟩
    · contradiction
    · obtain rfl := Option.some.inj ht
      obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
      obtain rfl := sortsOf_nil hr
      refine ⟨negTerm (__smtx_typeof a) a', rfl, ?_⟩
      have := negTerm_sort a'
      rw [← ha] at this
      exact this.trans (negTerm_sort a).symm
    · obtain rfl := Option.some.inj ht
      obtain ⟨a', _, rfl, ha, hr⟩ := sortsOf_cons hs
      have hn := negTerms_sorts hr
      rw [← hr] at hn
      obtain ⟨b', ts', rfl, hb, hr⟩ := sortsOf_cons hr
      have go : ∀ (as as' : List SmtTerm) (a a' : SmtTerm), sortsOf as = sortsOf as' →
          __smtx_typeof a = __smtx_typeof a' →
          __smtx_typeof (as'.foldl .plus a') = __smtx_typeof (as.foldl .plus a) := by
        intro as
        induction as with
        | nil => intro as' a a' hs ha; rw [sortsOf_nil hs]; exact ha.symm
        | cons b as ih =>
          intro as' a a' hs ha
          obtain ⟨b', as', rfl, hb, hs⟩ := sortsOf_cons hs
          exact ih as' (.plus a b) (.plus a' b') hs (by simp only [__smtx_typeof, ha, hb])
      exact ⟨_, rfl, go _ _ _ _ hn ha⟩

private theorem abs_ok : Builds M (unary __smtx_model_eval_abs) (sortedTerm absTerm) :=
  Builds.sorted (fun W a hW ha => by
      have hT := eval_type hW.wf ha
      simp only [absTerm, __smtx_model_eval, negTerm_eval hW.wf ha]
      cases hv : __smtx_model_eval W a <;> rw [hv] at hT <;> split <;> rename_i h <;>
        try first
        | (rw [h] at hT; contradiction)
        | exact absurd hT.symm h
        | rfl
      · rename_i n
        by_cases hn : 0 ≤ n
        · simp [__smtx_model_eval, __smtx_model_eval_leq, __smtx_model_eval_ite,
            __smtx_model_eval_abs, native_zleq, native_zabs, hn, not_lt.mpr hn]
        · simp [__smtx_model_eval, __smtx_model_eval_leq, __smtx_model_eval_ite,
            __smtx_model_eval_uneg, __smtx_model_eval_abs, native_zleq, native_zabs, native_zneg,
            hn, not_le.mp hn]
      · rename_i q
        by_cases hq : 0 ≤ q
        · simp [__smtx_model_eval, __smtx_model_eval_leq, __smtx_model_eval_ite,
            __smtx_model_eval_abs, native_rleq, native_rabs, native_rat_to_real, hq,
            abs_of_nonneg hq]
        · simp [__smtx_model_eval, __smtx_model_eval_leq, __smtx_model_eval_ite,
            __smtx_model_eval_uneg, __smtx_model_eval_abs, native_rleq, native_rabs, native_rneg,
            native_rat_to_real, hq, abs_of_neg (not_le.mp hq)])
    (fun T a a' ha ha' => by
      have h := negTerm_sort a
      have h' := negTerm_sort a'
      rw [ha] at h
      rw [ha'] at h'
      simp only [absTerm, __smtx_typeof, ha, ha', h, h'])

private theorem ratio_sort {a b : SmtTerm} (ha : __smtx_typeof a = .Real)
    (hb : __smtx_typeof b = .Real) : __smtx_typeof (ratioTerm a b) = .Real := by
  have h : __smtx_typeof (.qdiv a b) = .Real := by
    simp [__smtx_typeof, ha, hb, __smtx_typeof_arith_overload_op_2_ret]
  unfold ratioTerm
  split
  · split
    · exact h
    · split
      · rfl
      · simp [__smtx_typeof, ha, __smtx_typeof_arith_overload_op_2]
  · exact h

private theorem ratio_eval {W : SmtModel} (hW : Near M W) {a b : SmtTerm}
    (ha : __smtx_typeof a = .Real) : __smtx_model_eval W (ratioTerm a b) =
      divide M (__smtx_model_eval W a) (__smtx_model_eval W b) := by
  obtain ⟨r, hr⟩ := real_value_canonical
    ((eval_type hW.wf (by simp [typed, ha])).trans ha)
  unfold ratioTerm
  split
  · rename_i y
    split
    · exact divide_eval W a _ hW
    · rename_i hy
      have hy' : ((y : Rat) : Real) ≠ 0 := by exact_mod_cast hy
      have hv : divide M (__smtx_model_eval W a) (__smtx_model_eval W (.Rational y)) =
          .Real (r / y) := by
        simp [divide, hr, __smtx_model_eval, native_rat_to_real, __smtx_to_real_coerce,
          __smtx_model_eval_eq, native_veq, native_mk_real, hy', __smtx_model_eval_ite,
          __smtx_model_eval_qdiv_total, native_rdiv_total]
      rw [hv]
      split
      · simp only [__smtx_model_eval, native_rat_to_real, SmtValue.Real.injEq] at hr ⊢
        rw [← hr]
        push_cast
        rfl
      · simp [__smtx_model_eval, hr, __smtx_model_eval_mult, native_rmult, native_rat_to_real,
          div_eq_inv_mul]
  · exact divide_eval W a _ hW

private theorem number_real {T : SmtType} (h : isNumber T) : (if T = .Int then .Real else T) =
    .Real := by
  cases T <;> simp_all [isNumber]

private theorem reals {ts : List SmtTerm} (h : (sortsOf ts).all isNumber) :
    ∀ a ∈ toReals (sortsOf ts) ts, __smtx_typeof a = .Real := by
  intro a ha
  have := List.mem_map_of_mem (f := __smtx_typeof) ha
  rw [← sortsOf, toReals_sorts] at this
  obtain ⟨T, hT, h'⟩ := List.mem_map.mp this
  rw [← h', number_real (List.all_eq_true.mp h T hT)]

private theorem divide_ok : Builds M (fun M vs => leftAssoc (divide M) (vs.map toReal))
    divideTerm where
  eval {W ts t} hW hts ht := by
    unfold divideTerm at ht
    split at ht <;> try contradiction
    rename_i hn
    have go : ∀ (as : List SmtTerm) (a : SmtTerm), __smtx_typeof a = .Real →
        (∀ b ∈ as, __smtx_typeof b = .Real) →
        (as.map (__smtx_model_eval W)).foldl (divide M) (__smtx_model_eval W a) =
          __smtx_model_eval W (as.foldl ratioTerm a) := by
      intro as
      induction as with
      | nil => intro a _ _; rfl
      | cons b as ih =>
        intro a ha h
        rw [List.map_cons, List.foldl_cons, ← ratio_eval hW ha]
        exact ih _ (ratio_sort ha (h b (by simp))) fun c hc => h c (by simp [hc])
    have hr := reals hn
    rw [← toReals_eval hW.wf hts]
    generalize toReals (sortsOf ts) ts = us at ht hr
    rcases us with _ | ⟨a, _ | ⟨b, us⟩⟩
    · contradiction
    · contradiction
    · obtain rfl := Option.some.inj ht
      exact congrArg some (go (b :: us) a (hr a (by simp)) fun c hc => hr c (by simp [hc]))
  sort {ts ts' t} hs ht := by
    unfold divideTerm at ht ⊢
    split at ht <;> try contradiction
    rename_i hn
    have go : ∀ (as : List SmtTerm) (a : SmtTerm), __smtx_typeof a = .Real →
        (∀ b ∈ as, __smtx_typeof b = .Real) → __smtx_typeof (as.foldl ratioTerm a) = .Real := by
      intro as
      induction as with
      | nil => intro a ha _; exact ha
      | cons b as ih =>
        intro a ha h
        exact ih _ (ratio_sort ha (h b (by simp))) fun c hc => h c (by simp [hc])
    have hr := reals hn
    have hr' := reals (hs ▸ hn)
    have hl : (toReals (sortsOf ts) ts).length = (toReals (sortsOf ts') ts').length := by
      have := congrArg List.length hs
      simp only [sortsOf, List.length_map] at this
      simp [toReals, this]
    rw [ite_eq_left hn, hs]
    generalize toReals (sortsOf ts) ts = us at ht hr hl
    generalize toReals (sortsOf ts') ts' = us' at hr' hl
    rcases us with _ | ⟨a, _ | ⟨b, us⟩⟩
    · contradiction
    · contradiction
    · obtain rfl := Option.some.inj ht
      rcases us' with _ | ⟨a', _ | ⟨b', us'⟩⟩
      · simp at hl
      · simp at hl
      · exact ⟨_, rfl, (go (b' :: us') a' (hr' a' (by simp)) fun c hc => hr' c (by simp [hc])).trans
          (go (b :: us) a (hr a (by simp)) fun c hc => hr c (by simp [hc])).symm⟩

private theorem asReal_eval (W : SmtModel) (a : SmtTerm) :
    __smtx_model_eval W (asReal a) = __smtx_model_eval W (.to_real a) := by
  unfold asReal
  split
  · simp [__smtx_model_eval, __smtx_model_eval_to_real, native_rat_to_real, native_int_to_real]
  · rfl

private theorem asReal_sort (a : SmtTerm) :
    __smtx_typeof (asReal a) = __smtx_typeof (.to_real a) := by
  unfold asReal
  split <;> rfl

private theorem toReal_ok : Builds M (unary __smtx_to_real_coerce) (sortedTerm toRealTerm) :=
  Builds.sorted (fun W a hW ha => by
      rw [← toRealOp_eval W a hW.wf ha, toRealTerm]
      split
      · rfl
      · exact asReal_eval W a)
    (fun T a a' ha ha' => by
      unfold toRealTerm
      split
      · rw [ha, ha']
      · rw [asReal_sort, asReal_sort]
        simp only [__smtx_typeof, ha, ha'])

private theorem divisible_eval (W : SmtModel) {n : Int} (hn : n ≠ 0) (a : SmtTerm) :
    __smtx_model_eval W (.eq (.mod a (.Numeral n)) (.Numeral 0)) =
      __smtx_model_eval_divisible (.Numeral n) (__smtx_model_eval W a) := by
  simp [__smtx_model_eval, __smtx_model_eval_divisible, __smtx_model_eval_eq, native_veq, hn,
    __smtx_model_eval_ite]

/-! ## The tables -/

private theorem lt_eval (a b : SmtValue) : __smtx_model_eval_not (__smtx_model_eval_leq b a) =
    __smtx_model_eval_lt a b := by
  cases a <;> cases b <;> try rfl
  all_goals
    refine congrArg SmtValue.Boolean ?_
    rw [Bool.eq_iff_iff]
    simp [native_not, native_zleq, native_zlt, native_rleq, native_rlt]

private theorem builders_ok (M : SmtModel) : ∀ x ∈ builders,
    ∃ f, LogosTheories.operators.lookup x.1 = some f ∧ Builds M f x.2 := by
  simp only [builders, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨_, rfl, Builds.constant fun _ => rfl⟩, ⟨_, rfl, Builds.constant fun _ => rfl⟩,
    ⟨_, rfl, Builds.unary (fun _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, twice (joined and_assoc' and_unit (fun _ _ _ => rfl) sorts_and) (fun _ _ _ => rfl)
      sorts_and (by simp [__smtx_model_eval_and, native_and])⟩,
    ⟨_, rfl, twice (joined or_assoc' or_unit (fun _ _ _ => rfl) (by sorts)) (fun _ _ _ => rfl)
      (by sorts) (by simp [__smtx_model_eval_or, native_or])⟩,
    ⟨_, rfl, Builds.right (fun _ _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, Builds.left (fun _ _ _ => rfl) sorts_differ⟩,
    ⟨_, rfl, equal_ok⟩, ⟨_, rfl, different_ok⟩,
    ⟨_, rfl, Builds.ite⟩,
    ⟨_, rfl, skipOne (Builds.arith (joined plus_assoc plus_unit (fun _ _ _ => rfl) (by sorts)))
      arith_one⟩,
    ⟨_, rfl, skipOne (Builds.arith (joined mult_assoc mult_unit (fun _ _ _ => rfl) (by sorts)))
      arith_one⟩,
    ⟨_, rfl, Builds.arith minus_ok⟩,
    ⟨_, rfl, Builds.arith (chain_ok (fun _ _ _ => lt_eval _ _) (by sorts))⟩,
    ⟨_, rfl, Builds.arith (chain_ok (fun _ _ _ => rfl) (by sorts))⟩,
    ⟨_, rfl, Builds.arith (chain_ok (fun _ _ _ => lt_eval _ _) (by sorts))⟩,
    ⟨_, rfl, Builds.arith (chain_ok (fun _ _ _ => rfl) (by sorts))⟩,
    ⟨_, rfl, Builds.leftIn div_eval (by sorts)⟩,
    ⟨_, rfl, Builds.binaryIn mod_eval (by sorts)⟩,
    ⟨_, rfl, abs_ok⟩,
    ⟨_, rfl, divide_ok⟩,
    ⟨_, rfl, toReal_ok⟩,
    ⟨_, rfl, Builds.unary (fun _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, Builds.unary (fun _ _ => rfl) (by sorts)⟩,
    ⟨_, rfl, Builds.select⟩, ⟨_, rfl, Builds.store⟩⟩

private theorem indexed_ok {f : String} {is : List String} {g : Builder}
    (h : indexedBuilder f is = some g) (M : SmtModel) :
    ∃ m, indexed f is = some m ∧ Builds M m g := by
  simp only [indexedBuilder, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, h⟩ := h
  split at h
  · rename_i hn
    split at h <;> try contradiction
    rename_i h0
    obtain rfl := Option.some.inj h
    simp only [indexed, hx, hn, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, ite_eq_right h0, Builds.unary (fun W a => divisible_eval W h0 a) (by sorts)⟩
  · rename_i hn
    obtain rfl := Option.some.inj h
    simp only [indexed, hx, hn, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl, Builds.unary (fun _ _ => rfl) (by sorts)⟩
  · rename_i hn
    obtain rfl := Option.some.inj h
    simp only [indexed, hx, hn, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl, Builds.unary (fun _ _ => rfl) (by sorts)⟩
  · obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [indexed, hx, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, by rw [hn]; rfl, Builds.constant fun _ => rfl⟩
  · exact EremosWords.indexed_ok M hx h

private theorem builder_ok {x : String} {g : Builder} (h : builder x = some g)
    (M : SmtModel) : ∃ f, operators.lookup x = some f ∧ Builds M f g := by
  unfold builder at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · exact EremosTexts.builder_ok h
  obtain ⟨l, r, hl, _⟩ := List.lookup_eq_some_iff.mp h
  rcases List.mem_append.mp (show (x, g) ∈ builders ++ EremosWords.builders by simp [hl]) with h | h
  · exact builders_ok M _ h
  · exact EremosWords.builders_ok M _ h

/-- Put datatypes that are ready before those in `placed` one at a time, and repeat. So one may
need the one just before it. -/
def oneByOne : (fuel : Nat) → (placed rest : List (native_String × SmtDatatype)) →
    List (native_String × SmtDatatype)
  | 0, placed, rest => rest ++ placed
  | n + 1, placed, rest =>
    let (placed, later) := rest.foldl step (placed, [])
    oneByOne n placed later.reverse
where
  step | (placed, later), d => if ready placed d.2 then (d :: placed, later) else (placed, d :: later)

private theorem step_perm : ∀ (rest : List (native_String × SmtDatatype))
    (s : List (native_String × SmtDatatype) × List (native_String × SmtDatatype)), ((rest.foldl oneByOne.step s).2 ++
    (rest.foldl oneByOne.step s).1).Perm (rest ++ (s.2 ++ s.1))
  | [], _ => .refl _
  | d :: rest, (placed, later) => by
    refine (step_perm rest _).trans (.trans ?_ List.perm_middle)
    refine .append_left rest ?_
    by_cases h : ready placed d.2 <;> simp [oneByOne.step, h, List.perm_middle]

private theorem oneByOne_perm : ∀ n placed rest, (oneByOne n placed rest).Perm (rest ++ placed)
  | 0, _, _ => .refl _
  | n + 1, placed, rest =>
    (oneByOne_perm n _ _).trans
      (((List.reverse_perm _).append_right _).trans (step_perm rest (placed, [])))

/-- Eremos has `forall`, and it numbers the variables. -/
instance : Dialect where
  toStyle := EremosWords.style
  order block := oneByOne block.length [] block
  perm block := by simpa using oneByOne_perm block.length [] block
  builder := builder
  outerBuilder := outerBuilder
  assertedBuilder := assertedBuilder
  indexedBuilder := indexedBuilder
  -- It has no symbol that needs its sort.
  qualifiedBuilder _ _ := none
  copies := copies
  primitiveForall := true
  numbersVariables := true
  builder_agrees := builder_ok
  outerBuilder_agrees {x g} h M := by
    unfold outerBuilder at h
    split at h
    · rename_i hx
      obtain rfl := Option.some.inj h
      exact ⟨_, hx ▸ rfl, distinct_ok 10⟩
    · exact builder_ok h M
  assertedBuilder_agrees {x g} h M := by
    unfold assertedBuilder at h
    split at h
    · rename_i hx
      obtain rfl := Option.some.inj h
      exact ⟨_, hx ▸ rfl, distinct_ok 3⟩
    · exact builder_ok h M
  indexedBuilder_agrees := indexed_ok
  qualifiedBuilder_agrees h := by contradiction

end Noesis.EremosTerms
