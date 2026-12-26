import TelosApplications

/-!
# The constants with an index

`(_ bv5 32)` is a bit-vector and `(_ char #x41)` is a string. Telos reads each as Noesis does.
-/

namespace Noesis.TelosConstants

set_option autoImplicit false

open Smtm SmtEval
open SmtLib (symbolName numeralValue literalValue digitsValue)
open ReaderSyntax
open LogosTheories (Read build)
open Telos (Node)
open Telos.Frontend.Elab (indexedLiteral? literal)
open private numeral? from Telos.Frontend.Atom
open TelosState TelosNodes TelosFunctions TelosLiterals TelosAtoms

attribute [local instance] TelosTheories.style

/-- A numeral without a zero in front. -/
theorem numeral_some {a : String} {n : Nat} (h : numeralValue a = some n) : numeral? a = some n := by
  obtain ⟨c, cs, hl, hd, hn⟩ := numeral_digits h
  have ha : a = String.ofList (c :: cs) := by rw [← hl, String.ofList_toList]
  have h1 : a.all Char.isDigit = true := by
    rw [String.all_bool_eq, hl]
    exact List.all_eq_true.mpr hd
  have h2 : (decide (a.length > 1) && a.startsWith "0") = false := by
    rw [Bool.and_eq_false_iff, or_iff_not_imp_left]
    intro h1
    rw [Bool.eq_false_iff, Ne, String.startsWith_string_iff, hl]
    intro h2
    have hc : c = '0' := by exact (List.cons_prefix_cons.mp h2).1.symm
    subst hc
    have : cs ≠ [] := by
      rintro rfl
      simp [← String.length_toList, hl] at h1
    unfold numeralValue at h
    rw [hl] at h
    simp [this] at h
  unfold numeral?
  rw [h1, h2]
  simp only [Bool.not_false, Bool.and_self, guard_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [ha, toNat_digits (by simp) hd, hn]

theorem bv_ok {x i : String} {w n : Nat} (h : LogosTheories.bvConstant x [i] = some (w, n)) (hx : x ≠ "char") :
    indexedLiteral? x i = .ok (some (.const (.bitVector w n))) := by
  unfold LogosTheories.bvConstant at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i hb
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n', h1, w', h2, h⟩ := h
  split at h <;> try contradiction
  rename_i hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have hd : (x.drop 2).toString = String.ofList (x.toList.drop 2) := by
    apply String.toList_injective
    rw [String.toList_ofList]
    exact String.toList_copy_drop ..
  unfold indexedLiteral?
  rw [hd, numeral_some h1, numeral_some h2]
  have h3 : ¬ w' = 0 := by omega
  have h4 : ¬ w' ≤ n'.log2 := by
    rw [Nat.not_le]
    by_cases h0 : n' = 0
    · subst h0; simpa using hw.1
    · exact (Nat.log2_lt h0).mpr hw.2
  have h5 : (x == "char") = false := by simpa using hx
  have h6 : x.startsWith "bv" = true := by simpa using hb
  simp only [h5, h6, Bool.false_eq_true, ite_false]
  rw [ite_eq_left trivial, ite_eq_right (by simpa using h3), ite_eq_right (by simpa using h4)]
  rfl

theorem char_ok {i : String} {n : Nat} (h : LogosTheories.charConstant [i] = some n) :
    (∃ e, indexedLiteral? "char" i = .error e) ∨ indexedLiteral? "char" i = .ok (some (.const (.string [n]))) := by
  unfold LogosTheories.charConstant at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, h1, h⟩ := h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  rename_i w n hn
  unfold indexedLiteral?
  rw [bits_ok h1]
  rw [show ("char" == "char") = true by rfl, ite_eq_left rfl]
  dsimp only
  split
  · rw [ite_eq_left (by omega)]
    exact .inr rfl
  · exact .inl ⟨_, rfl⟩

theorem build_constant {t : SmtTerm} {k : Nat} {r : Read} (h : build (LogosTheories.constantTerm t) [] k = some r) :
    r.term = t ∧ r.sort = __smtx_typeof t := by
  simp only [build, List.map_nil, LogosTheories.constantTerm, Option.bind_eq_bind, Option.bind_some] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  exact ⟨rfl, rfl⟩

/-- **Telos reads a constant with an index as Noesis does.** -/
theorem constant_ok {f x i : String} {g : LogosTheories.Builder} {k : Nat} {r : Read} (hx : symbolName f = some x)
    (hw : x ∉ TelosApply.indexedNames) (hd : x ∉ ["divisible", "tuple.select", "tuple.update"])
    (hg : LogosTheories.indexedTerm f [i] = some g) (hr : build g [] k = some r) :
    (∃ e, indexedLiteral? x i = .error e) ∨ ∃ n, indexedLiteral? x i = .ok (some n) ∧ Shows n r := by
  have shows_const : ∀ {c : Telos.Const} {t : SmtTerm}, (Node.const c).toSmt = t → (∀ j, t ≠ .Numeral j) →
      build (LogosTheories.constantTerm t) [] k = some r → Shows (.const c) r := by
    intro c t h1 h2 h3 T hT
    obtain ⟨h4, h5⟩ := build_constant h3
    exact ⟨⟨h1.trans h4.symm, fun j hj => absurd (h4.symm.trans hj) (h2 j)⟩,
      (typeof_toSmt hT).symm.trans ((congrArg _ h1).trans h5.symm)⟩
  unfold LogosTheories.indexedTerm at hg
  rw [hx] at hg
  simp only [Option.bind_eq_bind, Option.bind_some] at hg
  split at hg
  all_goals try first
    | exact absurd (by decide) hw
    | exact absurd (by decide) hd
  · obtain ⟨n, h1, rfl⟩ := Option.map_eq_some_iff.mp hg
    rcases char_ok h1 with h | h
    · exact .inl h
    · exact .inr ⟨_, h, shows_const (by simp only [Node.toSmt, Node.toEo, Telos.Const.toEo]; rfl) (by simp) hr⟩
  · obtain ⟨⟨w, n⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp hg
    refine .inr ⟨_, bv_ok h1 ?_, shows_const (by simp only [Node.toSmt, Node.toEo, Telos.Const.toEo]; rfl) (by simp) hr⟩
    rintro rfl
    rw [TelosApply.bv_none (by decide)] at h1
    contradiction

end Noesis.TelosConstants
