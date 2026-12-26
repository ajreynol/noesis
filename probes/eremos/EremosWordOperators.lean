import EremosOperators

/-!
# The bit-vector operators that Eremos reads

An operator on bit-vectors builds the term that Noesis has for it. At the end is the theorem for
all operators, and the one for those with indices.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM WordUnary WordBinary)
open LogosTheories (asReal arithTerm Builder)

attribute [local instance] EremosWords.style

/-! ## Bit-vectors -/

section

variable {b b' : Eremos.Builder} {i j k w : Nat} {x y z : Val} {name : String}

theorem widthOf_ok (hx : Is b i x) (h : Eremos.Reader.widthOf i name b = .ok (w, b')) :
    b = b' ∧ x.1 = .word w := by
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := get_ok.mp h1
  rw [hx.sort] at h
  obtain ⟨s, x⟩ := x
  cases s
  case word v =>
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨rfl, rfl⟩
  all_goals exact (malformed_ok.mp h).elim

def IsWord (s : Srt) : Prop := ∃ w, s = .word w

theorem binary_step {f : WordBinary} (hb : Good b) (hx : Is b i x) (hy : Is b j y)
    (h : Eremos.Reader.mkBinary f name i j b = .ok (k, b')) :
    ∃ w, x.1 = .word w ∧ y.1 = .word w ∧ Gives b b' k (.word w, f.toSmt x.2 y.2) := by
  obtain ⟨w, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hw⟩ := widthOf_ok hx h1
  obtain ⟨s, hs, h⟩ := mk2 hb hx hy h
  obtain ⟨sy, y⟩ := y
  rw [hw] at hs
  cases sy <;> simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq]
    at hs
  obtain ⟨⟨-, rfl⟩, rfl⟩ := hs
  exact ⟨_, hw, rfl, h⟩

theorem unary_step {f : WordUnary} (hb : Good b) (hx : Is b i x)
    (h : Eremos.Reader.mkUnary f name i b = .ok (k, b')) :
    ∃ w, x.1 = .word w ∧ Gives b b' k (.word w, f.toSmt w x.2) := by
  obtain ⟨w, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hw⟩ := widthOf_ok hx h1
  obtain ⟨s, hs, h⟩ := mk1 hb hx h
  rw [hw] at hs
  simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq, true_and] at hs
  subst hs
  exact ⟨_, hw, h⟩

theorem checkWidth_ok {u : Unit} (h : Eremos.Reader.checkWidth w b = .ok (u, b')) : b = b' ∧
    w ≠ 0 := by
  simp only [Eremos.Reader.checkWidth] at h
  by_cases hw : w = 0
  · simp [hw, malformed_ok] at h
  · simp only [hw, ite_false] at h
    split at h
    · exact (unsupported_ok.mp h).elim
    · exact ⟨(pure_ok.mp h).2, hw⟩

theorem mkWord_ok {n : Nat} (hb : Good b) (h : Eremos.Reader.mkWord w n b = .ok (k, b')) :
    w ≠ 0 ∧ n < 2 ^ w ∧ Gives b b' k (.word w, .Binary w n) := by
  obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hw⟩ := checkWidth_ok h1
  obtain ⟨s, hs, h⟩ := mk0 hb h
  simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq] at hs
  obtain ⟨hn, rfl⟩ := hs
  exact ⟨hw, hn, h⟩

theorem lt_word_step (hb : Good b) (hx : Is b i x) (hy : Is b j y)
    (h : Eremos.Reader.mk .wordLt [i, j] name b = .ok (k, b')) :
    ∃ w, x.1 = .word w ∧ y.1 = .word w ∧ Gives b b' k (.bool, .bvult x.2 y.2) := by
  obtain ⟨s, hs, h⟩ := mk2 hb hx hy h
  obtain ⟨sx, x⟩ := x
  obtain ⟨sy, y⟩ := y
  cases sx <;> cases sy <;> simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  exact ⟨_, rfl, rfl, h⟩

/-! ### Operators with a sign -/

theorem sign_ok {t : SmtTerm} (hb : Good b) (hx : Is b i (.word w, t))
    (h : Eremos.Reader.mkSign name i b = .ok (k, b')) :
    Gives b b' k (.word 1, EremosWords.signTerm w t) := by
  obtain ⟨v, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hv⟩ := widthOf_ok hx h1
  obtain rfl : w = v := by simpa using hv
  obtain ⟨s, hs, h⟩ := mk1 hb hx h
  simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq] at hs
  obtain ⟨-, rfl⟩ := hs
  rwa [show w - 1 + 1 - (w - 1) = 1 by omega] at h

theorem negative_ok {t : SmtTerm} (hb : Good b) (hx : Is b i (.word w, t))
    (h : Eremos.Reader.mkNegative name i b = .ok (k, b')) :
    Gives b b' k (.bool, EremosWords.negativeTerm w t) := by
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha, hm⟩ := sign_ok hb hx h1
  later hb ha
  obtain ⟨n, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, -, ha2, hn⟩ := mkWord_ok hb h1
  later hb ha2
  obtain ⟨-, ha3, hk⟩ := mkEq_ok hb hm hn h
  exact ⟨(ha.trans ha2).trans ha3, hk⟩

theorem signedLt_ok {s t : SmtTerm} (hb : Good b) (hx : Is b i (.word w, s))
    (hy : Is b j (.word w, t))
    (h : Eremos.Reader.mkSignedLt name i j b = .ok (k, b')) :
    Gives b b' k (.bool, EremosWords.signedLtTerm w s t) := by
  obtain ⟨low, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, -, -, ha1, hlow⟩ := lt_word_step hb hx hy h1
  later hb ha1
  obtain ⟨m, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha2, hm⟩ := sign_ok hb hx h1
  later hb ha2
  obtain ⟨n, b3, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha3, hn⟩ := sign_ok hb hy h1
  later hb ha3
  obtain ⟨o, b4, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha4, ho⟩ := negative_ok hb hx h1
  later hb ha4
  obtain ⟨p, b5, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, -, ha5, hp⟩ := mkWord_ok hb h1
  later hb ha5
  obtain ⟨q, b6, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha6, hq⟩ := mkEq_ok hb hn hp h1
  later hb ha6
  obtain ⟨r, b7, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha7, hr⟩ := same_and hb ho hq h1
  later hb ha7
  obtain ⟨u, b8, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha8, hu⟩ := mkEq_ok hb hm hn h1
  later hb ha8
  obtain ⟨v, b9, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha9, hv⟩ := same_and hb hu hlow h1
  later hb ha9
  obtain ⟨-, ha0, hk⟩ := same_or hb hr hv h
  exact ⟨((((((((ha1.trans ha2).trans ha3).trans ha4).trans ha5).trans ha6).trans ha7).trans
    ha8).trans
    ha9).trans ha0, hk⟩

end

section

variable {b b' : Eremos.Builder} {i j k w : Nat} {x y z : Val} {name : String} {s t : SmtTerm}

theorem word_unary {f : WordUnary} (hb : Good b) (hx : Is b i (.word w, t))
    (h : Eremos.Reader.mkUnary f name i b = .ok (k, b')) : Gives b b' k (.word w, f.toSmt w t) := by
  obtain ⟨v, hv, h⟩ := unary_step hb hx h
  obtain rfl : w = v := by simpa using hv
  exact h

theorem word_binary {f : WordBinary} (hb : Good b) (hx : Is b i (.word w, s))
    (hy : Is b j (.word w, t))
    (h : Eremos.Reader.mkBinary f name i j b = .ok (k, b')) :
       Gives b b' k (.word w, f.toSmt s t) := by
  obtain ⟨v, hv, -, h⟩ := binary_step hb hx hy h
  obtain rfl : w = v := by simpa using hv
  exact h

theorem magnitude_ok (hb : Good b) (hx : Is b i (.word w, t))
    (h : Eremos.Reader.mkMagnitude name i b = .ok (k, b')) :
    Gives b b' k (.word w, EremosWords.magnitudeTerm w t) := by
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha1, hm⟩ := negative_ok hb hx h1
  later hb ha1
  obtain ⟨n, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha2, hn⟩ := word_unary hb hx h1
  later hb ha2
  obtain ⟨-, -, ha3, hk⟩ := mkIte_ok hb hm hn hx h
  exact ⟨(ha1.trans ha2).trans ha3, hk⟩

theorem shift_ok (hb : Good b) (hx : Is b i (.word w, s)) (hy : Is b j (.word w, t))
    (h : Eremos.Reader.mkArithmeticShift name i j b = .ok (k, b')) :
    Gives b b' k (.word w, EremosWords.shiftTerm w s t) := by
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha1, hm⟩ := negative_ok hb hx h1
  later hb ha1
  obtain ⟨n, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha2, hn⟩ := word_unary hb hx h1
  later hb ha2
  obtain ⟨o, b3, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha3, ho⟩ := word_binary hb hn hy h1
  later hb ha3
  obtain ⟨p, b4, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha4, hp⟩ := word_unary hb ho h1
  later hb ha4
  obtain ⟨q, b5, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha5, hq⟩ := word_binary hb hx hy h1
  later hb ha5
  obtain ⟨-, -, ha6, hk⟩ := mkIte_ok hb hm hp hq h
  exact ⟨((((ha1.trans ha2).trans ha3).trans ha4).trans ha5).trans ha6, hk⟩

theorem signedDiv_ok (hb : Good b) (hx : Is b i (.word w, s)) (hy : Is b j (.word w, t))
    (h : Eremos.Reader.mkSignedDiv name i j b = .ok (k, b')) :
    Gives b b' k (.word w, EremosWords.divTerm w s t) := by
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha1, hm⟩ := magnitude_ok hb hx h1
  later hb ha1
  obtain ⟨n, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha2, hn⟩ := magnitude_ok hb hy h1
  later hb ha2
  obtain ⟨q, b3, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha3, hq⟩ := word_binary hb hm hn h1
  later hb ha3
  obtain ⟨o, b4, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha4, ho⟩ := negative_ok hb hx h1
  later hb ha4
  obtain ⟨p, b5, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha5, hp⟩ := negative_ok hb hy h1
  later hb ha5
  obtain ⟨r, b6, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha6, hr⟩ := mkEq_ok hb ho hp h1
  later hb ha6
  obtain ⟨u, b7, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha7, hu⟩ := word_unary hb hq h1
  later hb ha7
  obtain ⟨-, -, ha8, hk⟩ := mkIte_ok hb hr hq hu h
  exact ⟨((((((ha1.trans ha2).trans ha3).trans ha4).trans ha5).trans ha6).trans ha7).trans ha8, hk⟩

theorem signedRem_ok (hb : Good b) (hx : Is b i (.word w, s)) (hy : Is b j (.word w, t))
    (h : Eremos.Reader.mkSignedRem name i j b = .ok (k, b')) :
    Gives b b' k (.word w, EremosWords.remTerm w s t) := by
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha1, hm⟩ := magnitude_ok hb hx h1
  later hb ha1
  obtain ⟨n, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha2, hn⟩ := magnitude_ok hb hy h1
  later hb ha2
  obtain ⟨q, b3, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha3, hq⟩ := word_binary hb hm hn h1
  later hb ha3
  obtain ⟨o, b4, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha4, ho⟩ := negative_ok hb hx h1
  later hb ha4
  obtain ⟨u, b5, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha5, hu⟩ := word_unary hb hq h1
  later hb ha5
  obtain ⟨-, -, ha6, hk⟩ := mkIte_ok hb ho hu hq h
  exact ⟨((((ha1.trans ha2).trans ha3).trans ha4).trans ha5).trans ha6, hk⟩

theorem signedMod_ok (hb : Good b) (hx : Is b i (.word w, s)) (hy : Is b j (.word w, t))
    (h : Eremos.Reader.mkSignedMod name i j b = .ok (k, b')) :
    Gives b b' k (.word w, EremosWords.modTerm w s t) := by
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha1, hm⟩ := magnitude_ok hb hx h1
  later hb ha1
  obtain ⟨n, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha2, hn⟩ := magnitude_ok hb hy h1
  later hb ha2
  obtain ⟨q, b3, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha3, hq⟩ := word_binary hb hm hn h1
  later hb ha3
  obtain ⟨u, b4, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha4, hu⟩ := word_unary hb hq h1
  later hb ha4
  obtain ⟨o, b5, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha5, ho⟩ := negative_ok hb hx h1
  later hb ha5
  obtain ⟨p, b6, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha6, hp⟩ := negative_ok hb hy h1
  later hb ha6
  obtain ⟨v, b7, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hv⟩ := widthOf_ok hx h1
  obtain rfl : w = v := by simpa using hv
  obtain ⟨c, b7, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, -, ha7, hc⟩ := mkWord_ok hb h1
  later hb ha7
  obtain ⟨d, b8, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha8, hd⟩ := mkEq_ok hb hq hc h1
  later hb ha8
  obtain ⟨e, b9, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha9, he⟩ := word_binary hb hu hy h1
  later hb ha9
  obtain ⟨f, b10, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha10, hf⟩ := word_binary hb hq hy h1
  later hb ha10
  obtain ⟨g, b11, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, -, ha11, hg⟩ := mkIte_ok hb ho he hf h1
  later hb ha11
  obtain ⟨l, b12, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, -, ha12, hl⟩ := mkIte_ok hb ho hu hq h1
  later hb ha12
  obtain ⟨r, b13, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha13, hr⟩ := mkEq_ok hb ho hp h1
  later hb ha13
  obtain ⟨z, b14, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, -, ha14, hz⟩ := mkIte_ok hb hr hl hg h1
  later hb ha14
  obtain ⟨-, -, ha15, hk⟩ := mkIte_ok hb hd hq hz h
  exact ⟨(((((((((((((ha1.trans ha2).trans ha3).trans ha4).trans ha5).trans ha6).trans ha7).trans
    ha8).trans ha9).trans ha10).trans ha11).trans ha12).trans ha13).trans ha14).trans ha15, hk⟩

theorem toInt_ok (hb : Good b) (hx : Is b i x) (h : Eremos.Reader.mk .wordToInt [i] name b = .ok
    (k, b')) :
    ∃ w, x.1 = .word w ∧ Gives b b' k (.int, .ubv_to_int x.2) := by
  obtain ⟨s, hs, h⟩ := mk1 hb hx h
  obtain ⟨sx, x⟩ := x
  cases sx <;> simp only [Op.sort, Option.some.injEq, reduceCtorEq] at hs
  subst hs
  exact ⟨_, rfl, h⟩

end

/-! ### The table -/

/-- Where `x` succeeds on nodes and `g` builds a term, it is the same term. -/
def Fits (x : String) (g : LogosTheories.Builder) (arity : Nat → Prop) : Prop :=
  ∀ ⦃b b' : Eremos.Builder⦄ ⦃is : List Nat⦄ ⦃xs : List Val⦄ ⦃k : Nat⦄, Good b → Are b is xs →
    arity is.length → Eremos.Reader.applyOperator x is b = .ok (k, b') →
      ∃ s t, (∀ t', g (sorts xs) (terms xs) = some t' → t' = t) ∧ Gives b b' k (s, t)

theorem Agrees.fits {x : String} {g : LogosTheories.Builder} {arity : Nat → Prop}
    (h : Agrees x g arity) :
    Fits x g arity := fun _ _ _ _ _ hb hx hl h' => by
  obtain ⟨s, t, ht, hk⟩ := h hb hx hl h'
  exact ⟨s, t, fun t' h => Option.some.inj (h.symm.trans ht), hk⟩

theorem word_ne_real {w : Nat} : Srt.word w ≠ .real := by simp

/-- `f a b` for two bit-vectors of one width. -/
theorem fits_two {x : String} {g : LogosTheories.Builder} {f : List Nat → ReadM Nat}
    (h0 : ∀ is, Eremos.Reader.applyOperator x is = Eremos.Reader.mixed is x >>= f)
    (h2 : ∀ {b b' : Eremos.Builder} {i j k : Nat} {y z : Val}, Good b → Is b i y → Is b j z →
      f [i, j] b = .ok (k, b') → ∃ w s t, y.1 = .word w ∧ z.1 = .word w ∧
        (∀ t', g [.BitVec w, .BitVec w] [y.2, z.2] = some t' → t' = t) ∧ Gives b b' k (s, t)) :
           Fits x g (· = 2) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok (arity := (· = 2)) h0 hb hx hl h
  obtain ⟨i, j, y, z, rfl, hr, hy, hz⟩ := hx.two hl
  obtain ⟨w, s, t, h3, h4, h5, hk⟩ := h2 hb hy hz h
  rw [not_real (s := .word w) word_ne_real (by simp [hr, h3, h4])] at hr
  subst hr
  exact ⟨s, t, by simpa [h3, h4, Srt.toSmt] using h5, last hk⟩

/-- The operators that Eremos has. -/
theorem fits_binary {x : String} {g : SmtTerm → SmtTerm → SmtTerm} {f : List Nat → ReadM Nat}
    (op : WordBinary)
    (h0 : ∀ is, Eremos.Reader.applyOperator x is = Eremos.Reader.mixed is x >>= f)
    (h2 : ∀ i j, f [i, j] = Eremos.Reader.mkBinary op x i j) (hg : op.toSmt = g) :
    Fits x (LogosTheories.binaryTerm g) (· = 2) :=
  fits_two h0 fun hb hx hy h => by
    rw [h2] at h
    obtain ⟨w, h1, h2, hk⟩ := binary_step hb hx hy h
    exact ⟨w, _, _, h1, h2, by simp [LogosTheories.binaryTerm], hg ▸ hk⟩

theorem fits_left {x : String} {g : SmtTerm → SmtTerm → SmtTerm} {f : List Nat → ReadM Nat}
    (op : WordBinary)
    (h0 : ∀ is, Eremos.Reader.applyOperator x is = Eremos.Reader.mixed is x >>= f)
    (h2 : ∀ i j is, f (i :: j :: is) = Eremos.Reader.leftAssoc (Eremos.Reader.mkBinary op x)
       (i :: j :: is))
    (hg : op.toSmt = g) : Fits x (EremosWords.sameTerm g) (2 ≤ ·) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok h0 hb hx hl h
  rcases js with _ | ⟨i, _ | ⟨j, js⟩⟩
  · simp at hl
  · simp at hl
  · rw [h2] at h
    have hop : Same (Eremos.Reader.mkBinary op x) IsWord fun x y => g x y.2 := fun hb hx hy h => by
      obtain ⟨w, h1, h2, hk⟩ := binary_step hb hx hy h
      exact ⟨⟨⟨w, h1⟩, h2.trans h1.symm⟩, by simpa only [h1, ← hg] using hk⟩
    obtain ⟨x, y, ys, hr, ⟨w, h1⟩, hall, hk⟩ :=
      same_left (C := IsWord) (g := fun x y => g x y.2) hop hb hx (by simp) h
    rw [not_real (s := .word w) word_ne_real (by rwa [h1] at hall)] at hr
    subst hr
    refine ⟨_, _, fun t' h => ?_, last (foldl_terms g _ _ ▸ hk)⟩
    simp only [EremosWords.sameTerm, List.map_cons, h1, Srt.toSmt] at h
    split at h
    · exact (Option.some.inj h).symm
    · contradiction

theorem fits_bvnot : Fits "bvnot" (LogosTheories.unaryTerm .bvnot) (· = 1) :=
  Agrees.fits (g := LogosTheories.unaryTerm .bvnot) (arity := (· = 1)) <| agrees_one (fun _ => rfl)
    fun hb hy h =>
    have ⟨_, _, hk⟩ := unary_step (f := .not) (name := "bvnot") hb hy h
    ⟨_, _, rfl, hk⟩

theorem fits_bvneg : Fits "bvneg" (LogosTheories.unaryTerm .bvneg) (· = 1) :=
  Agrees.fits (g := LogosTheories.unaryTerm .bvneg) (arity := (· = 1)) <| agrees_one (fun _ => rfl)
    fun hb hy h =>
    have ⟨_, _, hk⟩ := unary_step (f := .neg) (name := "bvneg") hb hy h
    ⟨_, _, rfl, hk⟩

theorem fits_ubv_to_int : Fits "ubv_to_int" (LogosTheories.unaryTerm .ubv_to_int) (· = 1) :=
  Agrees.fits (g := LogosTheories.unaryTerm .ubv_to_int) (arity := (· = 1)) <| agrees_one
    (fun _ => rfl) fun hb hy h =>
    have ⟨_, _, hk⟩ := toInt_ok (name := "ubv_to_int") hb hy h
    ⟨_, _, rfl, hk⟩

theorem fits_bvand : Fits "bvand" (EremosWords.sameTerm .bvand) (2 ≤ ·) :=
  fits_left .and (fun _ => rfl) (fun _ _ _ => rfl) rfl

theorem fits_bvor : Fits "bvor" (EremosWords.sameTerm .bvor) (2 ≤ ·) :=
  fits_left .or (fun _ => rfl) (fun _ _ _ => rfl) rfl

theorem fits_bvxor : Fits "bvxor" (EremosWords.sameTerm .bvxor) (2 ≤ ·) :=
  fits_left .xor (fun _ => rfl) (fun _ _ _ => rfl) rfl

theorem fits_bvadd : Fits "bvadd" (EremosWords.sameTerm .bvadd) (2 ≤ ·) :=
  fits_left .add (fun _ => rfl) (fun _ _ _ => rfl) rfl

theorem fits_bvmul : Fits "bvmul" (EremosWords.sameTerm .bvmul) (2 ≤ ·) :=
  fits_left .mul (fun _ => rfl) (fun _ _ _ => rfl) rfl

theorem fits_bvudiv : Fits "bvudiv" (LogosTheories.binaryTerm .bvudiv) (· = 2) :=
  fits_binary .udiv (fun _ => rfl) (fun _ _ => rfl) rfl

theorem fits_bvurem : Fits "bvurem" (LogosTheories.binaryTerm .bvurem) (· = 2) :=
  fits_binary .urem (fun _ => rfl) (fun _ _ => rfl) rfl

theorem fits_bvshl : Fits "bvshl" (LogosTheories.binaryTerm .bvshl) (· = 2) :=
  fits_binary .shl (fun _ => rfl) (fun _ _ => rfl) rfl

theorem fits_bvlshr : Fits "bvlshr" (LogosTheories.binaryTerm .bvlshr) (· = 2) :=
  fits_binary .lshr (fun _ => rfl) (fun _ _ => rfl) rfl

theorem fits_bvnand : Fits "bvnand" (LogosTheories.binaryTerm fun a b => .bvnot (.bvand a b))
    (· = 2) :=
  fits_two (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨w, hs, hs', ha, hm⟩ := binary_step hb hy hz h1
    later hb ha
    obtain ⟨ha2, hk⟩ := word_unary hb hm h
    exact ⟨w, _, _, hs, hs', fun _ h => (Option.some.inj h).symm, ha.trans ha2, hk⟩

theorem fits_bvnor : Fits "bvnor" (LogosTheories.binaryTerm fun a b => .bvnot (.bvor a b)) (· = 2)
    :=
  fits_two (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨w, hs, hs', ha, hm⟩ := binary_step hb hy hz h1
    later hb ha
    obtain ⟨ha2, hk⟩ := word_unary hb hm h
    exact ⟨w, _, _, hs, hs', fun _ h => (Option.some.inj h).symm, ha.trans ha2, hk⟩

theorem fits_bvxnor : Fits "bvxnor" (LogosTheories.binaryTerm fun a b => .bvnot (.bvxor a b))
    (· = 2) :=
  fits_two (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨w, hs, hs', ha, hm⟩ := binary_step hb hy hz h1
    later hb ha
    obtain ⟨ha2, hk⟩ := word_unary hb hm h
    exact ⟨w, _, _, hs, hs', fun _ h => (Option.some.inj h).symm, ha.trans ha2, hk⟩

theorem fits_bvsub : Fits "bvsub" (LogosTheories.binaryTerm fun a b => .bvadd a (.bvneg b)) (· = 2)
    :=
  fits_two (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨v, hs, ha, hm⟩ := unary_step hb hz h1
    later hb ha
    obtain ⟨w, hs1, hs2, ha2, hk⟩ := binary_step hb hy hm h
    obtain rfl : v = w := by simpa using hs2
    exact ⟨v, _, _, hs1, hs, fun _ h => (Option.some.inj h).symm, ha.trans ha2, hk⟩

/-- An operator that Noesis has for bit-vectors of one width. -/
theorem fits_words {x : String} {g : Nat → SmtTerm → SmtTerm → SmtTerm} {f : List Nat → ReadM Nat}
    (h0 : ∀ is, Eremos.Reader.applyOperator x is = Eremos.Reader.mixed is x >>= f)
    (h2 : ∀ {b b' : Eremos.Builder} {i j k : Nat} {y z : Val}, Good b → Is b i y → Is b j z →
      f [i, j] b = .ok (k, b') → ∃ w s, y.1 = .word w ∧ z.1 = .word w ∧
        Gives b b' k (s, g w y.2 z.2)) : Fits x (EremosWords.wordsTerm g) (· = 2) :=
  fits_two h0 fun hb hy hz h => by
    obtain ⟨w, s, h3, h4, hk⟩ := h2 hb hy hz h
    refine ⟨w, s, _, h3, h4, fun t' h => ?_, hk⟩
    simp only [EremosWords.wordsTerm, Option.ite_none_left_eq_some, Option.some.injEq] at h
    exact h.2.symm

theorem fits_bvult : Fits "bvult" (LogosTheories.binaryTerm .bvult) (· = 2) :=
  fits_two (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨w, hs, hs', hk⟩ := lt_word_step hb hy hz h
    exact ⟨w, _, _, hs, hs', fun _ h => (Option.some.inj h).symm, hk⟩

theorem fits_bvugt : Fits "bvugt" (LogosTheories.binaryTerm fun a b => .bvult b a) (· = 2) :=
  fits_two (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨w, hs, hs', hk⟩ := lt_word_step hb hz hy h
    exact ⟨w, _, _, hs', hs, fun _ h => (Option.some.inj h).symm, hk⟩

theorem wordLe_ok {b b' : Eremos.Builder} {i j k : Nat} {x y : Val} {name : String} (hb : Good b)
    (hx : Is b i x) (hy : Is b j y) (h : Eremos.Reader.mkWordLe name i j b = .ok (k, b')) :
    ∃ w, x.1 = .word w ∧ y.1 = .word w ∧ Gives b b' k (.bool, .not (.bvult y.2 x.2)) := by
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨w, hs, hs', ha, hm⟩ := lt_word_step hb hy hx h1
  later hb ha
  obtain ⟨-, ha2, hk⟩ := mkNot_ok hb hm h
  exact ⟨w, hs', hs, ha.trans ha2, hk⟩

theorem fits_bvule : Fits "bvule" (EremosWords.wordsTerm fun _ a b => .not (.bvult b a)) (· = 2) :=
  fits_words (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨w, hs, hs', hk⟩ := wordLe_ok hb hy hz h
    exact ⟨w, _, hs, hs', hk⟩

theorem fits_bvuge : Fits "bvuge" (EremosWords.wordsTerm fun _ a b => .not (.bvult a b)) (· = 2) :=
  fits_words (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨w, hs, hs', hk⟩ := wordLe_ok hb hz hy h
    exact ⟨w, _, hs', hs, hk⟩

/-- The arguments of these have one width, because their first steps compare them. -/
theorem signedLt_width {b b' : Eremos.Builder} {i j k : Nat} {x y : Val} {name : String}
    (hb : Good b)
    (hx : Is b i x) (hy : Is b j y) (h : Eremos.Reader.mkSignedLt name i j b = .ok (k, b')) :
    ∃ w s t, x = (.word w, s) ∧ y = (.word w, t) := by
  obtain ⟨low, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨w, hs, hs', -⟩ := lt_word_step hb hx hy h1
  exact ⟨w, x.2, y.2, Prod.ext hs rfl, Prod.ext hs' rfl⟩

theorem fits_bvslt : Fits "bvslt" (EremosWords.wordsTerm EremosWords.signedLtTerm) (· = 2) :=
  fits_words (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨w, s, t, rfl, rfl⟩ := signedLt_width hb hy hz h
    exact ⟨w, _, rfl, rfl, signedLt_ok hb hy hz h⟩

theorem fits_bvsgt :
    Fits "bvsgt" (EremosWords.wordsTerm fun w a b => EremosWords.signedLtTerm w b a) (· = 2) :=
  fits_words (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨w, s, t, rfl, rfl⟩ := signedLt_width hb hz hy h
    exact ⟨w, _, rfl, rfl, signedLt_ok hb hz hy h⟩

theorem signedLe_ok {b b' : Eremos.Builder} {i j k : Nat} {x y : Val} {name : String} (hb : Good b)
    (hx : Is b i x) (hy : Is b j y) (h : Eremos.Reader.mkSignedLe name i j b = .ok (k, b')) :
    ∃ w, x.1 = .word w ∧ y.1 = .word w ∧
      Gives b b' k (.bool, .not (EremosWords.signedLtTerm w y.2 x.2)) := by
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨w, s, t, rfl, rfl⟩ := signedLt_width hb hy hx h1
  obtain ⟨ha, hm⟩ := signedLt_ok hb hy hx h1
  later hb ha
  obtain ⟨-, ha2, hk⟩ := mkNot_ok hb hm h
  exact ⟨w, rfl, rfl, ha.trans ha2, hk⟩

theorem fits_bvsle :
    Fits "bvsle" (EremosWords.wordsTerm fun w a b => .not (EremosWords.signedLtTerm w b a)) (· = 2)
      :=
  fits_words (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨w, hs, hs', hk⟩ := signedLe_ok hb hy hz h
    exact ⟨w, _, hs, hs', hk⟩

theorem fits_bvsge :
    Fits "bvsge" (EremosWords.wordsTerm fun w a b => .not (EremosWords.signedLtTerm w a b)) (· = 2)
      :=
  fits_words (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨w, hs, hs', hk⟩ := signedLe_ok hb hz hy h
    exact ⟨w, _, hs', hs, hk⟩

theorem fits_bvcomp :
    Fits "bvcomp" (EremosWords.wordsTerm fun _ a b => .ite (.eq a b) (.Binary 1 1) (.Binary 1 0))
      (· = 2) :=
  fits_words (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨w, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, hw⟩ := widthOf_ok hy h1
    obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨hs, ha, hm⟩ := mkEq_ok hb hy hz h1
    later hb ha
    obtain ⟨n, b2, h1, h⟩ := bind_ok.mp h
    obtain ⟨-, -, ha2, hn⟩ := mkWord_ok hb h1
    later hb ha2
    obtain ⟨o, b3, h1, h⟩ := bind_ok.mp h
    obtain ⟨-, -, ha3, ho⟩ := mkWord_ok hb h1
    later hb ha3
    obtain ⟨-, -, ha4, hk⟩ := mkIte_ok hb hm hn ho h
    exact ⟨w, _, hw, hs ▸ hw, ((ha.trans ha2).trans ha3).trans ha4, hk⟩

theorem negative_width {b b' : Eremos.Builder} {i k : Nat} {x : Val} {name : String}
    (hx : Is b i x) (h : Eremos.Reader.mkNegative name i b = .ok (k, b')) : ∃ w t,
       x = (.word w, t) := by
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨w, b2, h2, h1⟩ := bind_ok.mp h1
  exact ⟨w, x.2, Prod.ext (widthOf_ok hx h2).2 rfl⟩

theorem magnitude_width {b b' : Eremos.Builder} {i k : Nat} {x : Val} {name : String}
    (hx : Is b i x) (h : Eremos.Reader.mkMagnitude name i b = .ok (k, b')) : ∃ w t,
       x = (.word w, t) := by
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  exact negative_width hx h1

/-- The widths of the arguments of a signed division. -/
theorem quotient_width {b b' : Eremos.Builder} {i j k : Nat} {x y : Val} {name : String}
    {f : WordBinary}
    {g : Nat → ReadM Nat} (hb : Good b) (hx : Is b i x) (hy : Is b j y)
    (h : (do let q ← Eremos.Reader.mkBinary f name (← Eremos.Reader.mkMagnitude name i)
              (← Eremos.Reader.mkMagnitude name j)
             g q) b = .ok (k, b')) : ∃ w s t, x = (.word w, s) ∧ y = (.word w, t) := by
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨w, s, rfl⟩ := magnitude_width hx h1
  obtain ⟨ha, hm⟩ := magnitude_ok hb hx h1
  later hb ha
  obtain ⟨n, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨v, t, rfl⟩ := magnitude_width hy h1
  obtain ⟨ha2, hn⟩ := magnitude_ok hb hy h1
  later hb ha2
  obtain ⟨q, b3, h1, h⟩ := bind_ok.mp h
  obtain ⟨u, h2, h3, -⟩ := binary_step hb hm hn h1
  obtain rfl : w = u := by simpa using h2
  obtain rfl : v = w := by simpa using h3
  exact ⟨_, _, _, rfl, rfl⟩

theorem fits_bvsdiv : Fits "bvsdiv" (EremosWords.wordsTerm EremosWords.divTerm) (· = 2) :=
  fits_words (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨w, s, t, rfl, rfl⟩ := quotient_width hb hy hz h
    exact ⟨w, _, rfl, rfl, signedDiv_ok hb hy hz h⟩

theorem fits_bvsrem : Fits "bvsrem" (EremosWords.wordsTerm EremosWords.remTerm) (· = 2) :=
  fits_words (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨w, s, t, rfl, rfl⟩ := quotient_width hb hy hz h
    exact ⟨w, _, rfl, rfl, signedRem_ok hb hy hz h⟩

theorem fits_bvsmod : Fits "bvsmod" (EremosWords.wordsTerm EremosWords.modTerm) (· = 2) :=
  fits_words (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨w, s, t, rfl, rfl⟩ := quotient_width hb hy hz h
    exact ⟨w, _, rfl, rfl, signedMod_ok hb hy hz h⟩

theorem shift_width {b b' : Eremos.Builder} {i j k : Nat} {x y : Val} {name : String} (hb : Good b)
    (hx : Is b i x) (hy : Is b j y) (h : Eremos.Reader.mkArithmeticShift name i j b = .ok (k, b')) :
    ∃ w s t, x = (.word w, s) ∧ y = (.word w, t) := by
  obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨w, s, rfl⟩ := negative_width hx h1
  obtain ⟨ha, hm⟩ := negative_ok hb hx h1
  later hb ha
  obtain ⟨n, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha2, hn⟩ := word_unary hb hx h1
  later hb ha2
  obtain ⟨q, b3, h1, h⟩ := bind_ok.mp h
  obtain ⟨u, h2, h3, -⟩ := binary_step hb hn hy h1
  obtain rfl : w = u := by simpa using h2
  exact ⟨w, s, y.2, rfl, Prod.ext h3 rfl⟩

theorem fits_bvashr : Fits "bvashr" (EremosWords.wordsTerm EremosWords.shiftTerm) (· = 2) :=
  fits_words (fun _ => rfl) fun hb hy hz h => by
    obtain ⟨w, s, t, rfl, rfl⟩ := shift_width hb hy hz h
    exact ⟨w, _, rfl, rfl, shift_ok hb hy hz h⟩

theorem fits_sbv_to_int : Fits "sbv_to_int" (EremosWords.wordTerm EremosWords.signedTerm)
    (· = 1) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨y, rfl⟩ : ∃ y, xs = [y] := by obtain ⟨_, y, _, h, _⟩ := hx.one hl; exact ⟨y, h⟩
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok (arity := (· = 1)) (fun _ => rfl) hb hx hl h
  obtain ⟨i, _, rfl, h2, hy⟩ := hx.one hl
  obtain rfl := List.singleton_inj.mp ((reals_one y).symm.trans h2)
  obtain ⟨n, b2, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, -, ha, hn⟩ := toInt_ok hb hy h1
  later hb ha
  obtain ⟨w, b3, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hw⟩ := widthOf_ok hy h1
  obtain ⟨s, y⟩ := y
  subst hw
  obtain ⟨m, b3, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha2, hm⟩ := mkInt_ok hb h1
  later hb ha2
  obtain ⟨o, b4, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, ha3, ho⟩ := sub_step hb hn hm h1
  later hb ha3
  obtain ⟨p, b5, h1, h⟩ := bind_ok.mp h
  obtain ⟨ha4, hp⟩ := negative_ok hb hy h1
  later hb ha4
  obtain ⟨-, -, ha5, hk⟩ := mkIte_ok hb hp ho hn h
  refine ⟨_, _, fun t' h => ?_, last ⟨(((ha.trans ha2).trans ha3).trans ha4).trans ha5, hk⟩⟩
  simp only [EremosWords.wordTerm, List.map_cons, List.map_nil, Srt.toSmt,
    Option.ite_none_left_eq_some, Option.some.injEq] at h
  rw [← h.2]
  simp [EremosWords.signedTerm, EremosTerms.negTerm]

/-- The sort of two bit-vectors one after the other. -/
def join : Srt → Srt → Srt
  | .word u, .word v => .word (u + v)
  | _, _ => .bool

theorem concat_step {name : String} : Step (fun a b => do
      Eremos.Reader.mk (.concat (← Eremos.Reader.widthOf b name)) [a, b] name)
    (fun x y => IsWord x.1 ∧ IsWord y.1) fun x y => (join x.1 y.1, .concat x.2 y.2) := by
  intro b b' i j k x y hb hx hy h
  obtain ⟨w, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hw⟩ := widthOf_ok hy h1
  obtain ⟨s, hs, h⟩ := mk2 hb hx hy h
  obtain ⟨sx, x⟩ := x
  rw [hw] at hs
  cases sx <;> simp only [Op.sort, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq]
    at hs
  obtain ⟨-, rfl⟩ := hs
  refine ⟨⟨⟨_, rfl⟩, ⟨_, hw⟩⟩, ?_⟩
  simp only [hw]
  exact h

theorem fits_concat : Fits "concat" EremosWords.concatTerm (2 ≤ ·) := by
  intro b b' is xs k hb hx hl h
  obtain ⟨js, b1, hb, hx, hl, h, last⟩ := cast_ok (fun _ => rfl) hb hx hl h
  generalize hr : reals xs = ys at hx
  rcases hx with _ | @⟨i, x, _, _, hx, _ | @⟨j, y, js, ys, hy, hys⟩⟩
  · simp at hl
  · simp at hl
  · obtain ⟨h1, hk⟩ := foldlM_ok concat_step hb hx (.cons hy hys) h
    have words : ∀ (ys : List Val) (x : Val), Along (fun x y => IsWord x.1 ∧ IsWord y.1)
        (fun x y => (join x.1 y.1, .concat x.2 y.2)) x ys → ∀ z ∈ ys, IsWord z.1 := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ih =>
        intro x h z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h.1.2
        · exact ih _ h.2 z hz
    have fold : ∀ (ys : List Val) (x : Val), ∃ s,
      ys.foldl (fun x y => ((join x.1 y.1, .concat x.2 y.2) : Val)) x =
        (s, (terms ys).foldl .concat x.2) := by
      intro ys
      induction ys with
      | nil => intro x; exact ⟨x.1, rfl⟩
      | cons y ys ih => intro x; exact ih _
    have hrr : reals xs = xs := mem_reals fun z hz => by
      rw [hr] at hz
      obtain ⟨w, hw⟩ : IsWord z.1 := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h1.1.1
        · exact words _ _ h1 z hz
      simp [hw]
    rw [hrr] at hr
    subst hr
    obtain ⟨s, hf⟩ := fold (y :: ys) x
    rw [hf] at hk
    refine ⟨s, _, fun t' h => ?_, last hk⟩
    unfold EremosWords.concatTerm at h
    split at h
    · exact (Option.some.inj h).symm
    · contradiction

/-! ## All operators -/

/-- The number of arguments that Eremos allows. -/
def allowed (least : Nat) (greatest : Option Nat) (n : Nat) : Prop := least ≤ n ∧ ∀ m ∈ greatest,
    n ≤ m

theorem Fits.allowed {x : String} {g : LogosTheories.Builder} {arity : Nat → Prop}
    (h : Fits x g arity)
    {least : Nat} {greatest : Option Nat} (ha : ∀ n, allowed least greatest n → arity n) :
    Fits x g (allowed least greatest) := fun _ _ _ _ _ hb hx hl h' => h hb hx (ha _ hl) h'

/-- Eremos's operators on Booleans, numbers, arrays and bit-vectors. -/
def table : List (String × Nat × Option Nat) :=
  Eremos.Reader.operators ++ Eremos.Reader.realOperators ++ Eremos.Reader.arrayOperators ++
    Eremos.Reader.wordOperators

/-- **Each of Eremos's operators builds the term that Noesis has for it.** -/
theorem operator_fits {x : String} {least : Nat} {greatest : Option Nat} {g : LogosTheories.Builder}
    (h : table.find? (·.1 == x) = some (x, least, greatest)) (hg : EremosTerms.builder x = some g) :
    Fits x g (allowed least greatest) := by
  have hm := List.mem_of_find?_eq_some h
  simp only [table, Eremos.Reader.operators, Eremos.Reader.realOperators,
    Eremos.Reader.arrayOperators, Eremos.Reader.wordOperators, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  clear h
  have two {n : Nat} (h : allowed 2 none n) : 2 ≤ n := h.1
  have one {n : Nat} (h : allowed 1 none n) : 1 ≤ n := h.1
  have just {m n : Nat} (h : allowed m (some m) n) : n = m := Nat.le_antisymm (h.2 m rfl) h.1
  rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
    | hm |
      hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm |
      hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
        <;>
    obtain ⟨rfl, rfl, rfl⟩ := hm <;> cases hg
  · exact agrees_not.fits.allowed fun _ => just
  · exact agrees_implies.fits.allowed fun _ => two
  · exact agrees_and.fits.allowed fun _ => one
  · exact agrees_or.fits.allowed fun _ => one
  · exact agrees_xor.fits.allowed fun _ => two
  · exact agrees_eq.fits.allowed fun _ => two
  · exact agrees_distinct.fits.allowed fun _ => two
  · exact agrees_ite.fits.allowed fun _ => just
  · exact agrees_add.fits.allowed fun _ => two
  · exact agrees_minus.fits.allowed fun _ => one
  · exact agrees_mul.fits.allowed fun _ => two
  · exact agrees_div.fits.allowed fun _ => two
  · exact agrees_mod.fits.allowed fun _ => just
  · exact agrees_abs.fits.allowed fun _ => just
  · exact agrees_le.fits.allowed fun _ => two
  · exact agrees_lt.fits.allowed fun _ => two
  · exact agrees_ge.fits.allowed fun _ => two
  · exact agrees_gt.fits.allowed fun _ => two
  · exact agrees_divide.fits.allowed fun _ => two
  · exact agrees_to_real.fits.allowed fun _ => just
  · exact agrees_to_int.fits.allowed fun _ => just
  · exact agrees_is_int.fits.allowed fun _ => just
  · exact agrees_select.fits.allowed fun _ => just
  · exact agrees_store.fits.allowed fun _ => just
  · exact fits_concat.allowed fun _ => two
  · exact fits_bvnot.allowed fun _ => just
  · exact fits_bvneg.allowed fun _ => just
  · exact fits_bvand.allowed fun _ => two
  · exact fits_bvor.allowed fun _ => two
  · exact fits_bvxor.allowed fun _ => two
  · exact fits_bvadd.allowed fun _ => two
  · exact fits_bvmul.allowed fun _ => two
  · exact fits_bvnand.allowed fun _ => just
  · exact fits_bvnor.allowed fun _ => just
  · exact fits_bvxnor.allowed fun _ => just
  · exact fits_bvcomp.allowed fun _ => just
  · exact fits_bvsub.allowed fun _ => just
  · exact fits_bvudiv.allowed fun _ => just
  · exact fits_bvurem.allowed fun _ => just
  · exact fits_bvsdiv.allowed fun _ => just
  · exact fits_bvsrem.allowed fun _ => just
  · exact fits_bvsmod.allowed fun _ => just
  · exact fits_bvshl.allowed fun _ => just
  · exact fits_bvlshr.allowed fun _ => just
  · exact fits_bvashr.allowed fun _ => just
  · exact fits_bvult.allowed fun _ => just
  · exact fits_bvule.allowed fun _ => just
  · exact fits_bvugt.allowed fun _ => just
  · exact fits_bvuge.allowed fun _ => just
  · exact fits_bvslt.allowed fun _ => just
  · exact fits_bvsle.allowed fun _ => just
  · exact fits_bvsgt.allowed fun _ => just
  · exact fits_bvsge.allowed fun _ => just
  · exact fits_ubv_to_int.allowed fun _ => just
  · exact fits_sbv_to_int.allowed fun _ => just

/-! ## Operators with indices -/

section

variable {b b' : Eremos.Builder} {i k w : Nat} {x : Val} {name : String} {t : SmtTerm}

theorem repeat_ok {n : Nat} : ∀ {b b' : Eremos.Builder} {k : Nat}, Good b → Is b i (.word w, t) →
    Eremos.Reader.mkRepeat name i n b = .ok (k, b') →
      Gives b b' k (.word ((n + 1) * w), EremosWords.repeatTerm t n) := by
  induction n with
  | zero =>
    intro b b' k hb hx h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨.refl hb, by simpa [EremosWords.repeatTerm] using hx⟩
  | succ n ih =>
    intro b b' k hb hx h
    obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨ha, hm⟩ := ih hb hx h1
    later hb ha
    obtain ⟨-, ha2, hk⟩ := concat_step hb hx hm h
    refine ⟨ha.trans ha2, ?_⟩
    rw [show (n + 1 + 1) * w = w + (n + 1) * w by rw [Nat.add_mul (n + 1) 1 w, Nat.one_mul,
      Nat.add_comm]]
    exact hk

theorem extract_ok {hi lo : Nat} (hb : Good b) (hx : Is b i x)
    (h : Eremos.Reader.mk (.extract hi lo) [i] name b = .ok (k, b')) :
    ∃ s, Gives b b' k (s, .extract (.Numeral hi) (.Numeral lo) x.2) := by
  obtain ⟨s, -, h⟩ := mk1 hb hx h
  exact ⟨s, h⟩

theorem rotate_ok {n : Nat} (hb : Good b) (hx : Is b i (.word w, t))
    (h : Eremos.Reader.mkRotate name i n b = .ok (k, b')) :
    ∃ s, Gives b b' k (s, EremosWords.rotateTerm w n t) := by
  obtain ⟨v, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hv⟩ := widthOf_ok hx h1
  obtain rfl : w = v := by simpa using hv
  by_cases hn : n = 0
  · simp only [hn, ite_true] at h ⊢
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨_, .refl hb, hx⟩
  · simp only [hn, ite_false, EremosWords.rotateTerm] at h ⊢
    obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨s, ha, hm⟩ := extract_ok hb hx h1
    later hb ha
    obtain ⟨o, b2, h1, h⟩ := bind_ok.mp h
    obtain ⟨s', ha2, ho⟩ := extract_ok hb hx h1
    later hb ha2
    obtain ⟨s2, -, ha3, hk⟩ := mk2 hb hm ho h
    exact ⟨s2, (ha.trans ha2).trans ha3, hk⟩

end

/-- The indices of an operator, which are numerals. -/
def Indices (is : List String) (ns : List Nat) : Prop := LogosTheories.numerals is = some
    (ns.map Int.ofNat)

/-- **An operator with indices builds the term that Noesis has for it.** -/
theorem indexed_fits {f x : String} {is : List String} {ns : List Nat} {g : LogosTheories.Builder}
    {b b' : Eremos.Builder} {i k : Nat} {y : Val} (hb : Good b) (hy : Is b i y) (hi : Indices is ns)
    (hs : SmtLib.symbolName f = some x)
    (hg : EremosTerms.indexedBuilder f is = some g) (h : Eremos.Reader.applyIndexed x ns i b = .ok
       (k, b')) :
    ∃ s t, (∀ t', g [y.1.toSmt] [y.2] = some t' → t' = t) ∧ Gives b b' k (s, t) := by
  have one {f : SmtTerm → SmtTerm} {s : Srt} (hg : some (LogosTheories.unaryTerm f) = some g)
      (hk : Gives b b' k (s, f y.2)) :
      ∃ s t, (∀ t', g [y.1.toSmt] [y.2] = some t' → t' = t) ∧ Gives b b' k (s, t) := by
    obtain rfl := Option.some.inj hg
    exact ⟨s, _, fun t' h => (Option.some.inj h).symm, hk⟩
  rw [Indices] at hi
  simp only [EremosTerms.indexedBuilder, hs, Option.bind_eq_bind, Option.bind_some, hi,
    EremosWords.indexedBuilder] at hg
  unfold Eremos.Reader.applyIndexed at h
  split at h <;> try simp only [List.map_cons, List.map_nil] at hg
  · rename_i n
    by_cases hn : n = 0
    · simp [hn, bind_ok, malformed_ok] at h
    · simp only [hn, ite_false] at h
      have hn' : ¬(Int.ofNat n = 0) := fun h => hn (Int.ofNat.inj h)
      rw [ite_eq_right hn'] at hg
      obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
      obtain ⟨s, hs, ha, hm⟩ := mk1 hb hy h1
      later hb ha
      obtain ⟨o, b2, h1, h⟩ := bind_ok.mp h
      obtain ⟨ha2, ho⟩ := mkInt_ok hb h1
      later hb ha2
      obtain ⟨-, ha3, hk⟩ := mkEq_ok hb hm ho h
      exact one hg ⟨(ha.trans ha2).trans ha3, hk⟩
  · obtain ⟨s, hk⟩ := extract_ok hb hy h
    exact one hg hk
  · obtain ⟨w, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, -⟩ := widthOf_ok hy h1
    obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, -⟩ := checkWidth_ok h1
    obtain ⟨s, -, hk⟩ := mk1 hb hy h
    exact one hg hk
  · obtain ⟨w, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, -⟩ := widthOf_ok hy h1
    obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, -⟩ := checkWidth_ok h1
    obtain ⟨s, -, hk⟩ := mk1 hb hy h
    exact one hg hk
  · rename_i n
    obtain ⟨w, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, hw⟩ := widthOf_ok hy h1
    obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, -⟩ := checkWidth_ok h1
    obtain ⟨s, y⟩ := y
    subst hw
    replace hg : (if Int.ofNat n < 1 then none else
        some (EremosWords.wordTerm fun _ a => EremosWords.repeatTerm a ((Int.ofNat n).toNat - 1))) =
          some g := hg
    split at hg
    · contradiction
    · obtain rfl := Option.some.inj hg
      refine ⟨_, _, fun t' h => ?_, repeat_ok hb hy h⟩
      simp only [EremosWords.wordTerm, Srt.toSmt, Option.ite_none_left_eq_some, Option.some.injEq]
        at h
      exact h.2.symm
  · rename_i n
    obtain ⟨w, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, hw⟩ := widthOf_ok hy h1
    obtain ⟨s, y⟩ := y
    subst hw
    obtain ⟨s, hk⟩ := rotate_ok hb hy h
    obtain rfl := Option.some.inj hg
    refine ⟨s, _, fun t' h => ?_, hk⟩
    simp only [EremosWords.wordTerm, Srt.toSmt, Option.ite_none_left_eq_some, Option.some.injEq]
      at h
    exact h.2.symm
  · rename_i n
    obtain ⟨w, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, hw⟩ := widthOf_ok hy h1
    obtain ⟨s, y⟩ := y
    subst hw
    obtain ⟨s, hk⟩ := rotate_ok hb hy h
    obtain rfl := Option.some.inj hg
    refine ⟨s, _, fun t' h => ?_, hk⟩
    simp only [EremosWords.wordTerm, Srt.toSmt, Option.ite_none_left_eq_some, Option.some.injEq]
      at h
    exact h.2.symm
  · obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, -⟩ := checkWidth_ok h1
    obtain ⟨s, -, hk⟩ := mk1 hb hy h
    exact one hg hk
  · obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, -⟩ := checkWidth_ok h1
    obtain ⟨s, -, hk⟩ := mk1 hb hy h
    exact one hg hk
  · exact (unsupported_ok.mp h).elim

end Noesis.EremosNodes
