import EremosSteps

/-!
# The operators that Eremos reads

An operator of the core, of arithmetic or of arrays builds the term that Noesis has for it.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM)
open LogosTheories (asReal arithTerm Builder)

attribute [local instance] EremosWords.style

/-! ## The operators -/

/-- Where the operator `x` succeeds on nodes, `g` builds its term. -/
def Agrees (x : String) (g : LogosTheories.Builder) (arity : Nat → Prop) : Prop :=
  ∀ ⦃b b' : Eremos.Builder⦄ ⦃is : List Nat⦄ ⦃xs : List Val⦄ ⦃k : Nat⦄, Good b → Are b is xs →
    arity is.length → Eremos.Reader.applyOperator x is b = .ok (k, b') →
      ∃ s t, g (sorts xs) (terms xs) = some t ∧ Gives b b' k (s, t)

theorem isReal_iff (s : Srt) : s.toSmt = .Real ↔ s = .real := by cases s <;> simp [Srt.toSmt]
theorem isInt_iff (s : Srt) : s.toSmt = .Int ↔ s = .int := by cases s <;> simp [Srt.toSmt]
theorem isBool_iff (s : Srt) : s.toSmt = .Bool ↔ s = .bool := by cases s <;> simp [Srt.toSmt]

theorem toReal_sorts (xs : List Val) : sorts (xs.map toReal) =
    (sorts xs).map fun T => if T = .Int then .Real else T := by
  simp only [sorts, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  by_cases h : x.1 = .int
  · simp [toReal, h, Srt.toSmt]
  · simp [toReal, h, isInt_iff]

theorem toReal_terms : ∀ (xs : List Val), terms (xs.map toReal) = LogosTheories.toReals (sorts xs)
    (terms xs)
  | [] => rfl
  | x :: xs => by
    have ih := toReal_terms xs
    simp only [terms, LogosTheories.toReals, sorts, List.map_cons, List.zipWith_cons_cons] at ih ⊢
    rw [ih]
    congr 1
    by_cases h : x.1 = .int
    · simp [toReal, h, LogosTheories.toRealTerm, Srt.toSmt]
    · simp [toReal, h, LogosTheories.toRealTerm, isInt_iff]

/-- `arithTerm` casts where `mixed` does. -/
theorem arith_eq (g : LogosTheories.Builder) (xs : List Val) :
    arithTerm g (sorts xs) (terms xs) = g (sorts (reals xs)) (terms (reals xs)) := by
  have : (sorts xs).any (· = .Real) = xs.any (·.1 = .real) := by
    simp only [sorts, List.any_map, Function.comp_def, isReal_iff]
  rw [arithTerm, this, reals]
  by_cases h : xs.any (·.1 = .real) = true
  · simp only [h, ite_true, toReal_sorts, toReal_terms]
  · simp only [h, Bool.false_eq_true, ite_false]

theorem reals_length (xs : List Val) : (reals xs).length = xs.length := by
  unfold reals; split <;> simp

theorem mem_reals {xs : List Val} (h : ∀ x ∈ reals xs, x.1 ≠ .real) : reals xs = xs := by
  unfold reals at h ⊢
  split
  · rename_i hr
    rw [ite_eq_left hr] at h
    obtain ⟨x, hx, hs⟩ := List.any_eq_true.mp hr
    have hs := of_decide_eq_true hs
    refine absurd ?_ (h _ (List.mem_map_of_mem hx))
    rw [toReal_real (by simp [hs]), hs]
  · rfl

/-- Operators whose arguments have one sort, which is also the sort of the result. -/
def Same (f : Nat → Nat → ReadM Nat) (C : Srt → Prop) (g : SmtTerm → Val → SmtTerm) : Prop :=
  Step f (fun x y => C x.1 ∧ y.1 = x.1) fun x y => (x.1, g x.2 y)

theorem same_foldlM {f : Nat → Nat → ReadM Nat} {C : Srt → Prop} {g : SmtTerm → Val → SmtTerm}
    (hf : Same f C g) {is : List Nat} {xs : List Val} {b b' : Eremos.Builder} {i k : Nat} {x : Val}
    (hb : Good b) (hx : Is b i x) (hxs : Are b is xs) (h : is.foldlM f i b = .ok (k, b')) :
    (xs ≠ [] → C x.1) ∧ (∀ y ∈ xs, y.1 = x.1) ∧ Gives b b' k (x.1, xs.foldl g x.2) := by
  obtain ⟨h1, h2⟩ := foldlM_ok hf hb hx hxs h
  have hfold : ∀ (xs : List Val) (x : Val),
      xs.foldl (fun x y => ((x.1, g x.2 y) : Val)) x = (x.1, xs.foldl g x.2) := by
    intro xs
    induction xs with
    | nil => intro x; rfl
    | cons y xs ih => intro x; exact ih _
  have halong : ∀ (xs : List Val) (x : Val),
      Along (fun x y => C x.1 ∧ y.1 = x.1) (fun x y => (x.1, g x.2 y)) x xs →
        (xs ≠ [] → C x.1) ∧ ∀ y ∈ xs, y.1 = x.1 := by
    intro xs
    induction xs with
    | nil => intro x _; exact ⟨fun h => absurd rfl h, by simp⟩
    | cons y xs ih =>
      intro x h
      refine ⟨fun _ => h.1.1, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h.1.2
      · exact (ih _ h.2).2 z hz
  exact ⟨(halong _ _ h1).1, (halong _ _ h1).2, hfold xs x ▸ h2⟩

/-- `f (f a b) c` for at least two arguments. -/
theorem same_left {f : Nat → Nat → ReadM Nat} {C : Srt → Prop} {g : SmtTerm → Val → SmtTerm}
    (hf : Same f C g) {is : List Nat} {xs : List Val} {b b' : Eremos.Builder} {k : Nat}
       (hb : Good b)
    (hx : Are b is xs) (h2 : 2 ≤ is.length) (h : Eremos.Reader.leftAssoc f is b = .ok (k, b')) :
    ∃ x y ys, xs = x :: y :: ys ∧ C x.1 ∧ (∀ z ∈ xs, z.1 = x.1) ∧
      Gives b b' k (x.1, ys.foldl g (g x.2 y)) := by
  cases hx with
  | nil => simp at h2
  | cons hx hxs =>
    obtain ⟨h1, h3, h4⟩ := same_foldlM hf hb hx hxs h
    cases hxs with
    | nil => simp at h2
    | cons hy hys => exact ⟨_, _, _, rfl, h1 (by simp), by simpa using h3, h4⟩

theorem same_and {name : String} :
    Same (fun i j => Eremos.Reader.mk .and [i, j] name) (· = .bool) fun x y => .and x y.2 := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨s, hs, h⟩ := mk2 hb hx hy h
  obtain ⟨sx, x⟩ := x
  obtain ⟨sy, y⟩ := y
  cases sx <;> cases sy <;> simp [Op.sort] at hs
  subst hs
  exact ⟨⟨rfl, rfl⟩, h⟩

theorem same_or {name : String} :
    Same (fun i j => Eremos.Reader.mk .or [i, j] name) (· = .bool) fun x y => .or x y.2 := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨s, hs, h⟩ := mk2 hb hx hy h
  obtain ⟨sx, x⟩ := x
  obtain ⟨sy, y⟩ := y
  cases sx <;> cases sy <;> simp [Op.sort] at hs
  subst hs
  exact ⟨⟨rfl, rfl⟩, h⟩

theorem mkEq_ok {name : String} {b b' : Eremos.Builder} {i j k : Nat} {x y : Val} (hb : Good b)
    (hx : Is b i x) (hy : Is b j y) (h : Eremos.Reader.mk .eq [i, j] name b = .ok (k, b')) :
    x.1 = y.1 ∧ Gives b b' k (.bool, .eq x.2 y.2) := by
  obtain ⟨s, hs, h⟩ := mk2 hb hx hy h
  simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq] at hs
  obtain ⟨hs, rfl⟩ := hs
  exact ⟨hs, h⟩

theorem same_xor {name : String} : Same (fun a b => do
      let _ ← Eremos.Reader.mk .and [a, b] name
      Eremos.Reader.mkNot (← Eremos.Reader.mk .eq [a, b] name) name) (· = .bool)
    fun x y => EremosTerms.differTerm x y.2 := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨l, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨hs, ha, -⟩ := same_and hb hx hy h1
  later hb ha
  obtain ⟨l, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha', hl⟩ := mkEq_ok hb hx hy h1
  later hb ha'
  obtain ⟨-, ha2, hk⟩ := mkNot_ok hb hl h
  obtain ⟨sx, x⟩ := x
  obtain rfl : sx = .bool := hs.1
  exact ⟨hs, (ha.trans ha').trans ha2, hk⟩

/-- `div` and `mod`. -/
theorem divMod_step {byLiteral : Int → Op} {byTerm : Op} {g : SmtTerm → SmtTerm → SmtTerm}
    {name : String}
    (hl : ∀ k s, k ≠ 0 → (byLiteral k).sort [s] = if s = .int then some .int else none)
    (ht : ∀ s t, byTerm.sort [s, t] = if s = .int ∧ t = .int then some .int else none)
    (hl' : ∀ k a, (byLiteral k).toSmt [a] = g a (.Numeral k)) (ht' : ∀ a b, byTerm.toSmt [a, b] = g
       a b) :
    Same (Eremos.Reader.mkDivMod byLiteral byTerm name) (· = .int) fun x y => g x y.2 := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨o, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, ho⟩ := literal_ok hb hy h1
  have plain (h : Eremos.Reader.mk byTerm [i, j] name b = .ok (k, b')) :
      (x.1 = .int ∧ y.1 = x.1) ∧ Gives b b' k (x.1, g x.2 y.2) := by
    obtain ⟨s, hs, h⟩ := mk2 hb hx hy h
    simp only [ht, Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hs
    rw [ht'] at h
    exact ⟨⟨h1, h2.trans h1.symm⟩, h1 ▸ h⟩
  cases o with
  | none => exact plain h
  | some n =>
    by_cases hn : n = 0
    · simp only [hn, ite_true] at h
      exact plain h
    · simp only [hn, ite_false] at h
      subst ho
      obtain ⟨s, hs, h⟩ := mk1 hb hx h
      simp only [hl _ _ hn, Option.ite_none_right_eq_some, Option.some.injEq] at hs
      obtain ⟨h1, rfl⟩ := hs
      rw [hl'] at h
      exact ⟨⟨h1, h1.symm⟩, h1 ▸ h⟩

theorem not_real {xs : List Val} {s : Srt} (hs : s ≠ .real) (h : ∀ x ∈ reals xs, x.1 = s) :
    reals xs = xs :=
  mem_reals fun x hx => by rw [h x hx]; exact hs

/-- The first step of an operator, which casts integers to reals. -/
theorem cast_ok {x : String} {f : List Nat → ReadM Nat} {arity : Nat → Prop}
    (hf : ∀ is, Eremos.Reader.applyOperator x is = Eremos.Reader.mixed is x >>= f)
    {b b' : Eremos.Builder} {is : List Nat} {xs : List Val} {k : Nat} (hb : Good b)
      (hx : Are b is xs)
    (hl : arity is.length) (h : Eremos.Reader.applyOperator x is b = .ok (k, b')) :
    ∃ js b1, Good b1 ∧ Are b1 js (reals xs) ∧ arity js.length ∧ f js b1 = .ok (k, b') ∧
      ∀ {k y}, Gives b1 b' k y → Gives b b' k y := by
  rw [hf] at h
  obtain ⟨js, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha, hjs⟩ := mixed_ok hb hx h1
  refine ⟨js, b1, ha.good, hjs, ?_, h, fun h => ⟨ha.trans h.1, h.2⟩⟩
  rwa [hjs.length_eq, reals_length, ← hx.length_eq]

theorem bool_ne_real : Srt.bool ≠ .real := by simp
theorem int_ne_real : Srt.int ≠ .real := by simp

theorem foldl_terms (g : SmtTerm → SmtTerm → SmtTerm) (xs : List Val) (a : SmtTerm) :
    xs.foldl (fun x y => g x y.2) a = (terms xs).foldl g a := (List.foldl_map ..).symm

theorem agrees_twice {x : String} {g : SmtTerm → SmtTerm → SmtTerm} {op : Op} {f : List Nat →
    ReadM Nat}
    (hop : Same (fun i j => Eremos.Reader.mk op [i, j] x) (· = .bool) fun x y => g x y.2)
    (h0 : ∀ is, Eremos.Reader.applyOperator x is = Eremos.Reader.mixed is x >>= f)
    (h1 : ∀ i, f [i] = Eremos.Reader.mk op [i, i] x)
    (h2 : ∀ i j is, f (i :: j :: is) = Eremos.Reader.leftAssoc (fun a b =>
       Eremos.Reader.mk op [a, b] x) (i :: j :: is)) :
    Agrees x (EremosTerms.orTwice g) (1 ≤ ·) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok h0 hb hx hl h
  rcases js with _ | ⟨i, _ | ⟨j, js⟩⟩
  · simp at hl
  · rw [h1] at h
    generalize hr : reals xs = ys at hx
    cases hx with | cons hx hn =>
    cases hn
    obtain ⟨⟨hs, -⟩, hk⟩ := hop hb hx hx h
    rw [not_real bool_ne_real (by simpa [hr] using hs)] at hr
    subst hr
    exact ⟨_, _, by simp [EremosTerms.orTwice, hs, Srt.toSmt], last hk⟩
  · rw [h2] at h
    obtain ⟨x, y, ys, hr, hs, hall, hk⟩ := same_left (C := (· = .bool)) (g := fun x y => g x y.2)
      hop hb hx (by simp) h
    rw [not_real bool_ne_real (by rwa [hs] at hall)] at hr
    subst hr
    exact ⟨_, _, rfl, last (foldl_terms g _ _ ▸ hk)⟩

theorem agrees_and : Agrees "and" (EremosTerms.orTwice .and) (1 ≤ ·) := by
  refine agrees_twice same_and (fun _ => rfl) ?_ ?_ <;> intros <;> rfl

theorem agrees_or : Agrees "or" (EremosTerms.orTwice .or) (1 ≤ ·) := by
  refine agrees_twice same_or (fun _ => rfl) ?_ ?_ <;> intros <;> rfl

/-- An operator that nests its arguments to the left, and does not have integers next to reals. -/
theorem agrees_left {x : String} {g : SmtTerm → SmtTerm → SmtTerm} {f : List Nat → ReadM Nat}
    {f2 : Nat → Nat → ReadM Nat} {s : Srt} (hs : s ≠ .real) (hop : Same f2 (· = s) fun x y =>
      g x y.2)
    (h0 : ∀ is, Eremos.Reader.applyOperator x is = Eremos.Reader.mixed is x >>= f)
    (h2 : ∀ i j is, f (i :: j :: is) = Eremos.Reader.leftAssoc f2 (i :: j :: is)) :
    Agrees x (LogosTheories.leftTerm g) (2 ≤ ·) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok h0 hb hx hl h
  rcases js with _ | ⟨i, _ | ⟨j, js⟩⟩
  · simp at hl
  · simp at hl
  · rw [h2] at h
    obtain ⟨x, y, ys, hr, h1, hall, hk⟩ :=
      same_left (C := (· = s)) (g := fun x y => g x y.2) hop hb hx (by simp) h
    rw [not_real hs (by rwa [h1] at hall)] at hr
    subst hr
    exact ⟨_, _, rfl, last (foldl_terms g _ _ ▸ hk)⟩

theorem agrees_xor : Agrees "xor" (LogosTheories.leftTerm EremosTerms.differTerm) (2 ≤ ·) :=
  agrees_left bool_ne_real same_xor (fun _ => rfl) fun _ _ _ => rfl

theorem agrees_div : Agrees "div" (LogosTheories.leftTerm .div) (2 ≤ ·) :=
  agrees_left int_ne_real (divMod_step (byLiteral := .div) (byTerm := .quotient)
    (by intro k s hk; cases s <;> simp [Op.sort, hk])
       (by intro s t; cases s <;> cases t <;> simp [Op.sort])
    (fun _ _ => rfl) fun _ _ => rfl) (fun _ => rfl) fun _ _ _ => rfl

/-- The same for numbers, which are cast. -/
theorem agrees_arith {x : String} {g : SmtTerm → SmtTerm → SmtTerm} {f : List Nat → ReadM Nat}
    {f2 : Nat → Nat → ReadM Nat} {C : Srt → Prop} (hop : Same f2 C fun x y => g x y.2)
    (h0 : ∀ is, Eremos.Reader.applyOperator x is = Eremos.Reader.mixed is x >>= f)
    (h2 : ∀ i j is, f (i :: j :: is) = Eremos.Reader.leftAssoc f2 (i :: j :: is)) :
    Agrees x (arithTerm (LogosTheories.leftTerm g)) (2 ≤ ·) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok h0 hb hx hl h
  rcases js with _ | ⟨i, _ | ⟨j, js⟩⟩
  · simp at hl
  · simp at hl
  · rw [h2] at h
    obtain ⟨x, y, ys, hr, h1, hall, hk⟩ :=
      same_left (C := C) (g := fun x y => g x y.2) hop hb hx (by simp) h
    rw [arith_eq, hr]
    exact ⟨_, _, rfl, last (foldl_terms g _ _ ▸ hk)⟩

def isNumber (s : Srt) : Prop := s = .int ∨ s = .real

theorem agrees_add : Agrees "+" (arithTerm (LogosTheories.leftTerm .plus)) (2 ≤ ·) :=
  agrees_arith (C := isNumber) add_step (fun _ => rfl) fun _ _ _ => rfl

theorem agrees_mul : Agrees "*" (arithTerm (LogosTheories.leftTerm .mult)) (2 ≤ ·) :=
  agrees_arith (C := isNumber) mul_step (fun _ => rfl) fun _ _ _ => rfl

/-- `f a b ∧ f b c ∧ …` -/
theorem agrees_chain {x : String} {g : SmtTerm → SmtTerm → SmtTerm} {f : List Nat → ReadM Nat}
    {f2 : Nat → Nat → ReadM Nat} {P : Val → Val → Prop} (hop : Step f2 P fun x y =>
      (.bool, g x.2 y.2))
    (h0 : ∀ is, Eremos.Reader.applyOperator x is = Eremos.Reader.mixed is x >>= f)
    (h2 : ∀ is, f is = Eremos.Reader.chain f2 is) :
    Agrees x (arithTerm (EremosTerms.chainTerm g)) (2 ≤ ·) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok h0 hb hx hl h
  rw [h2] at h
  obtain ⟨-, t, ht, hk⟩ := chain_ok hop hb hx hl h
  exact ⟨_, t, (arith_eq _ _).trans ht, last hk⟩

theorem Step.swap {f : Nat → Nat → ReadM Nat} {P : Val → Val → Prop} {F : Val → Val → Val}
    (h : Step f P F) : Step (fun i j => f j i) (fun x y => P y x) fun x y => F y x :=
  fun hb hx hy h' => h hb hy hx h'

theorem not_regex (s : Srt) : s.toSmt ≠ .RegLan := by cases s <;> simp [Srt.toSmt]

/-- No node is a regular expression, so an equation of nodes is one of any terms. -/
theorem equal_eq {xs : List Val} (h : xs ≠ []) : EremosTerms.equalTerm (sorts xs) (terms xs) =
    arithTerm (EremosTerms.chainTerm .eq) (sorts xs) (terms xs) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h
  exact ite_eq_right (by simp [sorts, not_regex])

theorem different_eq (xs : List Val) : EremosTerms.differentTerm (sorts xs) (terms xs) =
    arithTerm EremosTerms.pairwiseTerm (sorts xs) (terms xs) := by
  unfold EremosTerms.differentTerm
  split
  · rename_i h _
    rcases xs with _ | ⟨x, xs⟩
    · simp [sorts] at h
    · exact absurd (List.cons.inj h).1 (not_regex _)
  · rfl

theorem agrees_eq : Agrees "=" EremosTerms.equalTerm (2 ≤ ·) := by
  intro b b' is xs k hb hx hl h
  rw [equal_eq (by rintro rfl; cases hx; simp at hl)]
  exact agrees_chain (x := "=") (f := Eremos.Reader.chain fun a b => Eremos.Reader.mk .eq [a, b] "=")
    (P := fun x y => x.1 = y.1) (fun hb hx hy h => mkEq_ok hb hx hy h) (fun _ => rfl) (fun _ => rfl) hb hx hl h

theorem agrees_le : Agrees "<=" (arithTerm (EremosTerms.chainTerm .leq)) (2 ≤ ·) :=
  agrees_chain le_step (fun _ => rfl) fun _ => rfl

theorem agrees_ge : Agrees ">=" (arithTerm (EremosTerms.chainTerm fun a b => .leq b a)) (2 ≤ ·) :=
  agrees_chain le_step.swap (fun _ => rfl) fun _ => rfl

theorem agrees_lt : Agrees "<" (arithTerm (EremosTerms.chainTerm fun a b => .not (.leq b a)))
    (2 ≤ ·) :=
  agrees_chain lt_step (fun _ => rfl) fun _ => rfl

theorem agrees_gt : Agrees ">" (arithTerm (EremosTerms.chainTerm fun a b => .not (.leq a b)))
    (2 ≤ ·) :=
  agrees_chain lt_step.swap (fun _ => rfl) fun _ => rfl

/-- One argument is not cast. -/
theorem reals_one (x : Val) : reals [x] = [x] := by
  by_cases h : x.1 = .real
  · simp [reals, h, toReal]
  · simp [reals, h]

theorem Are.one {b : Eremos.Builder} {is : List Nat} {xs : List Val} (h : Are b is xs)
    (hl : is.length = 1) : ∃ i x, is = [i] ∧ xs = [x] ∧ Is b i x := by
  rcases h with _ | ⟨h, _ | _⟩ <;> simp at hl
  exact ⟨_, _, rfl, rfl, h⟩

theorem Are.two {b : Eremos.Builder} {is : List Nat} {xs : List Val} (h : Are b is xs)
    (hl : is.length = 2) : ∃ i j x y, is = [i, j] ∧ xs = [x, y] ∧ Is b i x ∧ Is b j y := by
  rcases h with _ | ⟨h, _ | ⟨h', _ | _⟩⟩ <;> simp at hl
  exact ⟨_, _, _, _, rfl, rfl, h, h'⟩

theorem Are.three {b : Eremos.Builder} {is : List Nat} {xs : List Val} (h : Are b is xs)
    (hl : is.length = 3) : ∃ i j k x y z, is = [i, j, k] ∧ xs = [x, y, z] ∧ Is b i x ∧ Is b j y ∧
       Is b k z := by
  rcases h with _ | ⟨h, _ | ⟨h', _ | ⟨h2, _ | _⟩⟩⟩ <;> simp at hl
  exact ⟨_, _, _, _, _, _, rfl, rfl, h, h', h2⟩

/-- An operator with one argument. -/
theorem agrees_one {x : String} {g : LogosTheories.Builder} {f : List Nat → ReadM Nat}
    (h0 : ∀ is, Eremos.Reader.applyOperator x is = Eremos.Reader.mixed is x >>= f)
    (h1 : ∀ {b b' : Eremos.Builder} {i k : Nat} {y : Val}, Good b → Is b i y →
       f [i] b = .ok (k, b') →
      ∃ s t, g [y.1.toSmt] [y.2] = some t ∧ Gives b b' k (s, t)) : Agrees x g (· = 1) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨y, rfl⟩ : ∃ y, xs = [y] := by obtain ⟨_, y, _, h, _⟩ := hx.one hl; exact ⟨y, h⟩
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok (arity := (· = 1)) h0 hb hx hl h
  obtain ⟨i, _, rfl, h2, hy⟩ := hx.one hl
  obtain rfl := List.singleton_inj.mp ((reals_one y).symm.trans h2)
  obtain ⟨s, t, h3, hk⟩ := h1 hb hy h
  exact ⟨s, t, h3, last hk⟩

theorem agrees_not : Agrees "not" (LogosTheories.unaryTerm .not) (· = 1) :=
  agrees_one (fun _ => rfl) fun hb hy h => ⟨_, _, rfl, (mkNot_ok hb hy h).2⟩

theorem agrees_to_real : Agrees "to_real" (LogosTheories.sortedTerm EremosTerms.toRealTerm) (· = 1)
    :=
  agrees_one (fun _ => rfl) fun {_ _ _ _ y} hb hy h => by
    obtain ⟨hn, hk⟩ := mkToReal_ok hb hy h
    refine ⟨.real, _, rfl, ?_⟩
    obtain ⟨s, y⟩ := y
    rcases hn with rfl | rfl <;> simpa [toReal, EremosTerms.toRealTerm, Srt.toSmt] using hk

theorem mkFloor_ok {name : String} {b b' : Eremos.Builder} {i k : Nat} {x : Val} (hb : Good b)
    (hx : Is b i x) (h : Eremos.Reader.mk .floor [i] name b = .ok (k, b')) :
    Gives b b' k (.int, .to_int x.2) := by
  obtain ⟨s, hs, h⟩ := mk1 hb hx h
  obtain ⟨sx, x⟩ := x
  cases sx <;> simp [Op.sort] at hs
  subst hs
  exact h

theorem agrees_to_int : Agrees "to_int" (LogosTheories.unaryTerm .to_int) (· = 1) :=
  agrees_one (fun _ => rfl) fun hb hy h => ⟨_, _, rfl, mkFloor_ok hb hy h⟩

theorem agrees_is_int :
    Agrees "is_int" (LogosTheories.unaryTerm fun a => .eq (.to_real (.to_int a)) a) (· = 1) :=
  agrees_one (fun _ => rfl) fun hb hy h => by
    obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨ha, hm⟩ := mkFloor_ok hb hy h1
    later hb ha
    obtain ⟨n, b2, h1, h⟩ := bind_ok.mp h
    obtain ⟨s, hs, ha2, hn⟩ := mk1 hb hm h1
    obtain rfl := Option.some.inj hs
    later hb ha2
    obtain ⟨-, ha3, hk⟩ := mkEq_ok hb hn hy h
    exact ⟨_, _, rfl, (ha.trans ha2).trans ha3, hk⟩

theorem mkIte_ok {name : String} {b b' : Eremos.Builder} {i j l k : Nat} {c x y : Val} (hb : Good b)
    (hc : Is b i c) (hx : Is b j x) (hy : Is b l y)
    (h : Eremos.Reader.mk .ite [i, j, l] name b = .ok (k, b')) :
    c.1 = .bool ∧ x.1 = y.1 ∧ Gives b b' k (x.1, .ite c.2 x.2 y.2) := by
  obtain ⟨s, hs, h⟩ := mk3 hb hc hx hy h
  obtain ⟨sc, c⟩ := c
  cases sc <;> simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq]
    at hs
  obtain ⟨hs, rfl⟩ := hs
  exact ⟨rfl, hs, h⟩

theorem agrees_abs : Agrees "abs" (LogosTheories.sortedTerm EremosTerms.absTerm) (· = 1) :=
  agrees_one (fun _ => rfl) fun {b b' i k y} hb hy h => by
    obtain ⟨r, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := isReal_ok hy h1
    have ⟨m, b1, ⟨ha, hm⟩, h⟩ : ∃ m b1, Gives b b1 m
        (if y.1 = .real then (.real, .Rational 0) else (.int, .Numeral 0)) ∧
        (do let positive ← Eremos.Reader.mkLe "abs" m i
            Eremos.Reader.mk .ite [positive, i, ← Eremos.Reader.mkNeg i] "abs") b1 = .ok
              (k, b') := by
      by_cases hr : y.1 = .real
      · simp only [hr, decide_true, ite_true] at h ⊢
        obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
        exact ⟨m, b1, mkReal_ok hb h1, h⟩
      · simp only [hr, decide_false, Bool.false_eq_true, ite_false] at h ⊢
        obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
        exact ⟨m, b1, mkInt_ok hb h1, h⟩
    later hb ha
    obtain ⟨p, b2, h1, h⟩ := bind_ok.mp h
    obtain ⟨-, ha2, hp⟩ := le_step hb hm hy h1
    later hb ha2
    obtain ⟨n, b3, h1, h⟩ := bind_ok.mp h
    obtain ⟨hn, ha3, hn'⟩ := mkNeg_ok hb hy h1
    later hb ha3
    obtain ⟨-, -, ha4, hk⟩ := mkIte_ok hb hp hy hn' h
    refine ⟨y.1, _, rfl, ((ha.trans ha2).trans ha3).trans ha4, ?_⟩
    obtain ⟨s, y⟩ := y
    rcases hn with rfl | rfl <;> simpa [EremosTerms.absTerm, Srt.toSmt] using hk

theorem agrees_mod : Agrees "mod" (LogosTheories.binaryTerm .mod) (· = 2) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok (arity := (· = 2)) (fun _ => rfl) hb hx hl h
  obtain ⟨i, j, x, y, rfl, hr, hx, hy⟩ := hx.two hl
  obtain ⟨⟨h1, h2⟩, hk⟩ := divMod_step (byLiteral := .mod) (byTerm := .remainder) (g := .mod)
    (by intro k s hk; cases s <;> simp [Op.sort, hk])
    (by intro s t; cases s <;> cases t <;> simp [Op.sort]) (fun _ _ => rfl) (fun _ _ => rfl) hb hx
       hy h
  rw [not_real int_ne_real (by simp [hr, h1, h2])] at hr
  subst hr
  exact ⟨_, _, rfl, last hk⟩

theorem agrees_ite : Agrees "ite" LogosTheories.iteTerm (· = 3) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨_, _, _, c, x, y, rfl, rfl, -⟩ := hx.three hl
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok (arity := (· = 3)) (fun _ => rfl) hb hx hl h
  obtain ⟨i, j, l, c', x', y', rfl, hr, hc, hx, hy⟩ := hx.three hl
  obtain ⟨hs, -, hk⟩ := mkIte_ok hb hc hx hy h
  refine ⟨_, _, ?_, last hk⟩
  have hc : c.1 = .bool ∧ c' = c := by
    have : c' = c ∨ c' = toReal c := by
      unfold reals at hr
      split at hr
      · exact .inr (List.cons.inj hr).1.symm
      · exact .inl (List.cons.inj hr).1.symm
    rcases this with rfl | rfl
    · exact ⟨hs, rfl⟩
    · by_cases hi : c.1 = .int
      · simp [toReal, hi] at hs
      · rw [toReal_real hi] at hs ⊢
        exact ⟨hs, rfl⟩
  obtain ⟨hc, rfl⟩ := hc
  have hr : reals [x, y] = [x', y'] := by
    have h1 : toReal c' = c' := toReal_real (by simp [hc])
    unfold reals at hr ⊢
    simp only [List.any_cons, hc, reduceCtorEq, decide_false, Bool.false_or, List.map_cons, h1]
      at hr ⊢
    split <;> rename_i h <;> simp only [h, ite_true, ite_false, Bool.false_eq_true] at hr <;>
      exact (List.cons.inj hr).2
  exact (arith_eq (LogosTheories.binaryTerm (.ite c'.2)) [x, y]).trans (by rw [hr]; rfl)

theorem agrees_minus : Agrees "-" (arithTerm EremosTerms.minusTerm) (1 ≤ ·) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok (fun _ => rfl) hb hx hl h
  rw [arith_eq]
  generalize reals xs = ys at hx
  rcases hx with _ | @⟨i, x, _, _, hx, _ | @⟨j, y, js, ys, hy, hys⟩⟩
  · simp at hl
  · exact ⟨_, _, rfl, last (mkNeg_ok hb hx h).2⟩
  · have h : Eremos.Reader.leftAssoc Eremos.Reader.mkSub (i :: j :: js) b1 = .ok (k, b') := h
    obtain ⟨_, _, _, he, -, -, hk⟩ := same_left (C := isNumber)
      (g := fun x y => .plus x (EremosTerms.negTerm y.1.toSmt y.2)) sub_step hb
         (.cons hx (.cons hy hys)) (by simp) h
    obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa using he
    refine ⟨x.1, _, rfl, last ?_⟩
    simp only [List.map_cons, List.zipWith_cons_cons, List.foldl_cons]
    have : ∀ (ys : List Val) (a : SmtTerm),
      (List.zipWith EremosTerms.negTerm (sorts ys) (terms ys)).foldl .plus a =
        ys.foldl (fun x y => .plus x (EremosTerms.negTerm y.1.toSmt y.2)) a := by
      intro ys
      induction ys with
      | nil => intro a; rfl
      | cons y ys ih => intro a; exact ih _
    exact this _ _ ▸ hk

theorem same_ratio {name : String} : Same (Eremos.Reader.mkRatio name) (· = .real) fun x y =>
    EremosTerms.ratioTerm x y.2 := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨⟨h1, h2⟩, h⟩ := ratio_step hb hx hy h
  refine ⟨⟨h1, h2.trans h1.symm⟩, ?_⟩
  simp only [h1]
  exact h

theorem agrees_divide : Agrees "/" EremosTerms.divideTerm (2 ≤ ·) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok (fun _ => rfl) hb hx hl h
  obtain ⟨ks, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨hn, ha, hks⟩ := mapM_ok (R := Is) (P := Number) (F := toReal) (fun h hb ha =>
    h.after hb ha)
    (fun hb hy h => mkToReal_ok hb hy h) hb hx h1
  have hx2 := hks
  later hb ha
  obtain ⟨x, y, ys, hr, -, -, hk⟩ :=
    same_left (C := (· = .real)) (g := fun x y => EremosTerms.ratioTerm x y.2) same_ratio hb hks
      (by rw [hks.length_eq, List.length_map, ← hx.length_eq]; exact hl) h
  have hcast : (reals xs).map toReal = xs.map toReal := by
    unfold reals
    split
    · rw [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      by_cases h : x.1 = .int <;> simp [toReal, h]
    · rfl
  have hnum : (sorts xs).all LogosTheories.isNumber = true := by
    refine List.all_eq_true.mpr fun T hT => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hT
    have : Number x ∨ Number (toReal x) := by
      unfold reals at hn
      split at hn
      · exact .inr (hn _ (List.mem_map_of_mem hx))
      · exact .inl (hn _ hx)
    obtain ⟨s, x⟩ := x
    cases s <;> simp [Number, toReal, LogosTheories.isNumber, Srt.toSmt] at this ⊢
  rw [hcast] at hr
  refine ⟨_, _, ?_, last ⟨ha.trans hk.1, hk.2⟩⟩
  rw [EremosTerms.divideTerm, ite_eq_left hnum, ← toReal_terms, hr]
  exact congrArg some (foldl_terms _ _ _).symm

theorem same_implies {name : String} :
    Same (fun r a => do Eremos.Reader.mk .or [← Eremos.Reader.mkNot a name, r] name) (· = .bool)
      fun x y => .or (.not y.2) x := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨h2, ha, hm⟩ := mkNot_ok hb hy h1
  later hb ha
  obtain ⟨⟨-, h1⟩, ha2, hk⟩ := same_or hb hm hx h
  have h1 : x.1 = .bool := h1
  refine ⟨⟨h1, h2.trans h1.symm⟩, ha.trans ha2, ?_⟩
  simp only [h1]
  exact hk

theorem rightAssoc_append {f : SmtTerm → SmtTerm → SmtTerm} {t : SmtTerm} : ∀ {ts : List SmtTerm},
    ts ≠ [] →
    LogosTheories.rightAssoc f (ts ++ [t]) = some (ts.foldr f t)
  | [], h => absurd rfl h
  | [a], _ => rfl
  | a :: b :: ts, _ => by
    have ih := rightAssoc_append (f := f) (t := t) (ts := b :: ts) (by simp)
    rw [List.cons_append, List.foldr_cons]
    cases ts with
    | nil => rfl
    | cons c ts =>
      simp only [List.cons_append, LogosTheories.rightAssoc] at ih ⊢
      simp [ih]

theorem agrees_implies : Agrees "=>" (LogosTheories.rightTerm fun a b => .or (.not a) b)
    (2 ≤ ·) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok (fun _ => rfl) hb hx hl h
  have hx' : Are b1 js.reverse (reals xs).reverse := List.forall₂_reverse_iff.mpr hx
  have hl' : 2 ≤ js.reverse.length := by rwa [List.length_reverse]
  cases hj : js.reverse with
  | nil => simp [hj] at hl'
  | cons i is =>
    generalize hr : (reals xs).reverse = zs at hx'
    rw [hj] at hx' hl'
    cases hx' with
    | @cons _ z _ zs hz hzs =>
      have h : (match js.reverse with
        | [] => Eremos.Reader.malformed "=> has no arguments"
        | last :: init =>
            init.foldlM (fun r a => do Eremos.Reader.mk .or [← Eremos.Reader.mkNot a "=>", r] "=>")
              last)
          b1 = .ok (k, b') := h
      simp only [hj] at h
      obtain ⟨h1, h2, hk⟩ := same_foldlM (C := (· = .bool)) (g := fun x y => .or (.not y.2) x)
        same_implies hb hz hzs h
      have hzs0 : zs ≠ [] := by rintro rfl; cases hzs; simp at hl'
      have h1 : z.1 = .bool := h1 hzs0
      have hrr := congrArg List.reverse hr
      rw [List.reverse_reverse] at hrr
      rw [not_real bool_ne_real (by
        rw [hrr]
        intro x hx
        rcases List.mem_cons.mp (List.mem_reverse.mp hx) with rfl | hx
        · exact h1
        · exact (h2 x hx).trans h1)] at hrr
      subst hrr
      refine ⟨_, _, ?_, last hk⟩
      rw [LogosTheories.rightTerm, List.reverse_cons, terms, List.map_append]
      refine (rightAssoc_append (by simpa using hzs0)).trans (congrArg some ?_)
      rw [List.map_reverse, List.foldr_reverse, List.foldl_map]

theorem differ_step {name : String} :
    Step (fun i j => do Eremos.Reader.mkNot (← Eremos.Reader.mk .eq [i, j] name) name)
      (fun x y => x.1 = y.1) fun x y => (.bool, EremosTerms.differTerm x.2 y.2) := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨hs, ha, hm⟩ := mkEq_ok hb hx hy h1
  later hb ha
  obtain ⟨-, ha2, hk⟩ := mkNot_ok hb hm h
  exact ⟨hs, ha.trans ha2, hk⟩

theorem pairs_ok : ∀ {is : List Nat} {xs : List Val} {b b' : Eremos.Builder} {ks : List Nat},
    Good b →
    Are b is xs → Eremos.Reader.mkDistinct.go is b = .ok (ks, b') →
      (xs.Pairwise fun x y => x.1 = y.1) ∧ After b b' ∧
        Are b' ks (EremosTerms.pairs (fun x y => (.bool, EremosTerms.differTerm x.2 y.2)) xs)
  | [], _, b, b', ks, hb, .nil, h => by
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨.nil, .refl hb, .nil⟩
  | i :: is, x :: xs, b, b', ks, hb, .cons hx hxs, h => by
    obtain ⟨js, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨ks', b2, h2, h⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    obtain ⟨hs, ha, hjs⟩ := mapM_ok (R := fun b j y => Is b i x ∧ Is b j y) (P := fun y =>
      x.1 = y.1)
      (F := fun y => (.bool, EremosTerms.differTerm x.2 y.2)) (fun h hb ha =>
         ⟨h.1.after hb ha, h.2.after hb ha⟩)
      (fun hb h h' => differ_step hb h.1 h.2 h') hb (hxs.imp fun _ _ h => ⟨hx, h⟩) h1
    later hb ha
    obtain ⟨hp, ha2, hks⟩ := pairs_ok hb hxs h2
    later hb ha2
    exact ⟨.cons hs hp, ha.trans ha2, List.rel_append hjs hks⟩

theorem pairs_map {α β : Type} (f : α → β) {g : α → α → α} {g' : β → β → β}
    (h : ∀ a b, f (g a b) = g' (f a) (f b)) : ∀ as : List α,
    (EremosTerms.pairs g as).map f = EremosTerms.pairs g' (as.map f)
  | [] => rfl
  | a :: as => by
    simp only [EremosTerms.pairs, List.map_append, List.map_cons, pairs_map f h as, List.map_map]
    congr 1
    exact List.map_congr_left fun b _ => h a b

theorem mkDistinct_ok {b b' : Eremos.Builder} {is : List Nat} {xs : List Val} {k : Nat}
    (hb : Good b)
    (hx : Are b is xs) (hl : 2 ≤ is.length) (h : Eremos.Reader.mkDistinct is b = .ok (k, b')) :
    (xs.Pairwise fun x y => x.1 = y.1) ∧ ∃ t, EremosTerms.pairwiseTerm (sorts xs) (terms xs) = some
       t ∧
      Gives b b' k (.bool, t) := by
  obtain ⟨ks, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨hs, ha, hks⟩ := pairs_ok hb hx h1
  later hb ha
  have hall : ∀ xs : List Val, ∀ y ∈ EremosTerms.pairs (fun x y =>
    ((.bool, EremosTerms.differTerm x.2 y.2) : Val)) xs, y.1 = .bool := by
    intro xs
    induction xs with
    | nil => intro y hy; cases hy
    | cons x xs ih =>
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; rfl
      · exact ih y hy
  obtain ⟨t, ht, ha2, hk⟩ := conjunction_ok hb hks (hall xs) (by
    rcases hx with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [EremosTerms.pairs] at hl ⊢) h
  refine ⟨hs, t, ?_, ha.trans ha2, hk⟩
  rw [EremosTerms.pairwiseTerm, ← ht]
  exact congrArg _ (pairs_map _ (fun _ _ => rfl) xs).symm

theorem agrees_distinct : Agrees "distinct" EremosTerms.differentTerm (2 ≤ ·) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok (fun _ => rfl) hb hx hl h
  obtain ⟨-, t, ht, hk⟩ := mkDistinct_ok hb hx hl h
  exact ⟨_, t, ((different_eq _).trans (arith_eq _ _)).trans ht, last hk⟩

theorem castTerm_same (T : SmtType) (t : SmtTerm) : LogosTheories.castTerm T T t = t := by
  unfold LogosTheories.castTerm LogosTheories.toRealTerm
  split
  · rename_i h; simp [h]
  · rfl

theorem agrees_select : Agrees "select" LogosTheories.selectTerm (· = 2) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨i, j, x, y, rfl, rfl, hx, hy⟩ := hx.two hl
  have h : Eremos.Reader.mk .read [i, j] "select" b = .ok (k, b') := h
  obtain ⟨s, hs, h⟩ := mk2 hb hx hy h
  obtain ⟨sx, x⟩ := x
  obtain ⟨sy, y⟩ := y
  cases sx <;> simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq]
    at hs
  obtain ⟨rfl, rfl⟩ := hs
  exact ⟨_, _, by simp only [LogosTheories.selectTerm, Srt.toSmt, castTerm_same, List.map_cons,
    List.map_nil]; rfl, h⟩

theorem agrees_store : Agrees "store" LogosTheories.storeTerm (· = 3) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨i, j, l, x, y, z, rfl, rfl, hx, hy, hz⟩ := hx.three hl
  have h : Eremos.Reader.mk .write [i, j, l] "store" b = .ok (k, b') := h
  obtain ⟨s, hs, h⟩ := mk3 hb hx hy hz h
  obtain ⟨sx, x⟩ := x
  obtain ⟨sy, y⟩ := y
  obtain ⟨sz, z⟩ := z
  cases sx <;> simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq]
    at hs
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
  exact ⟨_, _, by simp only [LogosTheories.storeTerm, Srt.toSmt, castTerm_same, List.map_cons,
    List.map_nil]; rfl, h⟩

/-! ## Distinct terms in an assertion -/

theorem allDistinct_eq : ∀ ts, Eremos.distinctTerm ts = EremosTerms.allDistinct ts
  | [] => rfl
  | a :: as => by rw [Eremos.distinctTerm, EremosTerms.allDistinct, allDistinct_eq as]; rfl

theorem isNumber_iff (s : Srt) : LogosTheories.isNumber s.toSmt = true ↔ s = .int ∨ s = .real := by
  cases s <;> simp [Srt.toSmt, LogosTheories.isNumber]

theorem isDeclared_iff (s : Srt) : EremosTerms.isDeclared s.toSmt = true ↔ ∃ d, s = .declared d := by
  cases s <;> simp [Srt.toSmt, EremosTerms.isDeclared]

/-- Casts change neither whether a term is a number nor whether its sort is a declared one. -/
theorem toReal_kind (x : Val) : ((toReal x).1 = .int ∨ (toReal x).1 = .real ↔ x.1 = .int ∨ x.1 = .real) ∧
    ((∃ d, (toReal x).1 = .declared d) ↔ ∃ d, x.1 = .declared d) := by
  by_cases h : x.1 = .int
  · simp [toReal, h]
  · simp [toReal, h]

theorem reals_forall {P : Srt → Prop} (hP : ∀ x : Val, P (toReal x).1 ↔ P x.1) (xs : List Val) :
    (∀ x ∈ reals xs, P x.1) ↔ ∀ x ∈ xs, P x.1 := by
  unfold reals
  split
  · simp only [List.forall_mem_map, hP]
  · rfl

/-- Outside of quantifiers, and for a whole assertion with a smaller `least`. -/
theorem mkAllDistinct_ok {b b' : Eremos.Builder} {is : List Nat} {xs : List Val} {k least : Nat}
    (hb : Good b) (hx : Are b is xs) (hl : least ≤ is.length) (h2 : 2 ≤ least)
    (h : (Eremos.Reader.mixed is "distinct" >>= Eremos.Reader.mkAllDistinct) b = .ok (k, b')) :
    ∃ s t, EremosTerms.distinctTerm least (sorts xs) (terms xs) = some t ∧ Gives b b' k (s, t) := by
  obtain ⟨js, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha, hjs⟩ := mixed_ok hb hx h1
  have hlj : js.length = xs.length := hjs.length_eq.trans (reals_length xs)
  rw [hx.length_eq] at hl
  replace hb := ha.good
  obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := get_ok.mp h3
  have hdecl := reals_forall (P := fun s => ∃ d, s = .declared d) (fun x => (toReal_kind x).2) xs
  have hnum := reals_forall (P := fun s => s = .int ∨ s = .real) (fun x => (toReal_kind x).1) xs
  -- What `distinctTerm` asks of the sorts holds after the casts if it does before them.
  have hcond : (least ≤ (sorts xs).length ∧ (sorts xs).all EremosTerms.isDeclared = true ∨
      10 ≤ (sorts xs).length ∧ (sorts xs).all LogosTheories.isNumber = true) ↔
      (∀ x ∈ reals xs, ∃ d, x.1 = .declared d) ∨
        10 ≤ js.length ∧ ∀ x ∈ reals xs, x.1 = .int ∨ x.1 = .real := by
    rw [hdecl, hnum, hlj]
    simp only [sorts, List.length_map, List.all_map, List.all_eq_true, Function.comp, isNumber_iff,
      isDeclared_iff, hl, true_and]
  have hrl := reals_length xs
  generalize hr : reals xs = ys at hjs hcond hrl
  cases hjs with
  | nil => simp at hrl; omega
  | @cons j y js ys hy hys =>
    rw [List.headD_cons, hy.sort] at h
    have same {s : Srt} (hs : ∀ z ∈ ys, z.1 = y.1) (hy : y.1 = s) : ∀ z ∈ y :: ys, z.1 = s := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact (hs z hz).trans hy
    by_cases hw : (∃ d, y.1 = .declared d) ∨ 10 ≤ (j :: js).length ∧ (y.1 = .int ∨ y.1 = .real)
    · have h : Eremos.Reader.mk .distinct (j :: js) "distinct" b1 = .ok (k, b') := by
        rcases hw with ⟨d, hd⟩ | ⟨hn, hd | hd⟩
        · simpa only [hd, ite_true] using h
        all_goals
          have hn : (j :: js).length ≥ Eremos.Reader.manyTerms := hn
          simpa only [hd, hn, decide_true, ite_true] using h
      obtain ⟨s, hs, hk⟩ := mk_are hb (.cons hy hys) h
      simp only [Op.sort, List.map_cons, Option.ite_none_right_eq_some, Option.some.injEq] at hs
      obtain ⟨hs, rfl⟩ := hs
      have hs : ∀ z ∈ ys, z.1 = y.1 := fun z hz => hs _ (List.mem_map_of_mem hz)
      refine ⟨_, _, ?_, ha.trans hk.1, hk.2⟩
      rw [EremosTerms.distinctTerm, ite_eq_left (hcond.mpr ?_), arith_eq, hr,
        EremosTerms.allDistinctTerm, ite_eq_right]
      · exact congrArg some (allDistinct_eq _).symm
      · simp only [terms, List.length_map]; omega
      · rcases hw with ⟨d, hd⟩ | ⟨hn, hd⟩
        · exact .inl fun z hz => ⟨d, same hs hd z hz⟩
        · exact .inr ⟨hn, fun z hz => by rw [same hs rfl z hz]; exact hd⟩
    · have h : Eremos.Reader.mkDistinct (j :: js) b1 = .ok (k, b') := by
        rw [not_or, not_and] at hw
        obtain ⟨hw1, hw2⟩ := hw
        by_cases hn : 10 ≤ (j :: js).length
        · have hw2 := hw2 hn
          generalize y.1 = s at h hw1 hw2
          cases s <;> first | exact h | exact absurd ⟨_, rfl⟩ hw1 | simp at hw2
        · have hn : ¬(j :: js).length ≥ Eremos.Reader.manyTerms := hn
          generalize y.1 = s at h hw1
          cases s <;> try (first | exact absurd ⟨_, rfl⟩ hw1 | exact h)
          all_goals
            simp only [hn, decide_false, Bool.false_eq_true, ite_false] at h
            exact h
      obtain ⟨-, t, ht, hk⟩ := mkDistinct_ok hb (.cons hy hys) (by omega) h
      refine ⟨_, t, ?_, ha.trans hk.1, hk.2⟩
      rw [EremosTerms.distinctTerm, ite_eq_right, different_eq, arith_eq, hr, ht]
      rw [hcond]
      rintro (h | ⟨hn, h⟩)
      · exact hw (.inl (h y (by simp)))
      · exact hw (.inr ⟨hn, h y (by simp)⟩)

end Noesis.EremosNodes
