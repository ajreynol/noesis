import Extension

/-!
# Terms keep their values in a richer model

A term that `firstOrder` accepts has the same value in a model and in one that `Extends` it.
-/

namespace Noesis.LogosTheories

set_option autoImplicit false
set_option linter.concreteInstances false
set_option linter.internalConstructors false

open Smtm SmtEval

variable {code : ℝ ⊕ native_String × List SmtValue ≃ ℝ} {defined : native_String → Bool}

/-- The terms that `firstOrder` accepts keep their values, up to the numbers of functions. -/
theorem Extends.carried [Style] (hdefined : ∀ {s}, defined s = true → reserved s = false) :
    ∀ (t : SmtTerm) {W W' : SmtModel}, Extends code defined W W' → ∀ {T}, firstOrder defined t = some T →
    Carried code W W' t T := by
  intro t W W' h T ht
  have notDefined {s : native_String} (hs : reserved s = true) : defined s = false := by
    by_contra hn
    simp [hdefined (by simpa using hn)] at hs
  match t with
  | .UConst id T' =>
    simp only [firstOrder] at ht
    split at ht <;> try contradiction
    rename_i hid
    have hc := h.constants id T' (by simpa using hid)
    split at ht
    · rename_i hf
      split at ht <;> try contradiction
      rename_i hwf
      obtain rfl := Option.some.inj ht
      simp only [Carried, hf, ite_true]
      exact ⟨hwf, h.wf.1 false id _ hwf, hc.trans (by simp only [relabelAt, hf, ite_true]; rfl)⟩
    · rename_i hf
      obtain rfl := Option.some.inj ht
      exact hc.trans (relabelAt_value (by simpa using hf) _)
  | .Var x T' =>
    simp only [firstOrder] at ht
    split at ht <;> try contradiction
    rename_i hf
    obtain rfl := Option.some.inj ht
    exact h.vars x T' (by simpa using hf)
  | .Apply f x =>
    by_cases hs : isSelector f = false
    · rw [firstOrder_application hs] at ht
      obtain ⟨⟨_, hx⟩, ht⟩ := then_some ht
      obtain ⟨-, hx⟩ := carried_value (h.carried hdefined x) hx
      cases hS : firstOrder defined f with
      | none => rw [hS] at ht; contradiction
      | some S => exact h.application hs (h.carried hdefined f) hx ht hS
    · match f, hs with
      | .DtTester s d i, _ =>
        obtain ⟨rfl, hx⟩ := carried_value (h.carried hdefined x) ht
        simp only [Carried, isFunction, Bool.false_eq_true, ite_false, __smtx_model_eval, hx]
      | .DtSel s d i j, _ =>
        simp only [firstOrder] at ht
        split at ht <;> try contradiction
        rename_i hT
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
          Bool.not_eq_true] at hT
        obtain ⟨rfl, hx⟩ := carried_value (h.carried hdefined x) ht
        simp only [Carried, isFunction, Bool.false_eq_true, ite_false, __smtx_model_eval, hx,
          __smtx_model_eval_dt_sel]
        rw [h.applyConstant (notDefined (by
          simp [reserved, native_wrong_apply_sel_id, native_string_lit])) hT.2 hT.1]
      | .None, hs => exact absurd rfl hs
  | .None | .Boolean _ | .Numeral _ | .Rational _ | .String _ | .Binary .. | .DtCons ..
  | .seq_empty _ | .set_empty _ | .re_allchar | .re_none | .re_all =>
    obtain rfl := Option.some.inj ht
    rfl
  | .not a
  | ._at_purify a
  | .to_real a
  | .to_int a
  | .is_int a
  | .abs a
  | .uneg a
  | .int_pow2 a
  | .int_log2 a
  | .bvnot a
  | .bvneg a
  | .bvnego a
  | .str_len a
  | .str_rev a
  | .str_to_lower a
  | .str_to_upper a
  | .str_to_code a
  | .str_from_code a
  | .str_is_digit a
  | .str_to_int a
  | .str_from_int a
  | .str_to_re a
  | .re_mult a
  | .re_plus a
  | .re_opt a
  | .re_comp a
  | .seq_unit a
  | .set_singleton a
  | .ubv_to_int a
  | .sbv_to_int a =>
    obtain ⟨rfl, ha⟩ := carried_value (h.carried hdefined a) ht
    simp only [Carried, isFunction, Bool.false_eq_true, ite_false, __smtx_model_eval, ha]
  | .forall x S a | .exists x S a =>
    simp only [firstOrder] at ht
    split at ht <;> try contradiction
    rename_i hS
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hS
    have hT : T = .None := by
      unfold value at ht
      split at ht
      · rename_i h'; exact (Option.some.inj (h'.symm.trans ht)).symm
      · contradiction
    subst hT
    have := eval_push_congr (x := x) (S := S) (a := a) h.domain fun v hv =>
      (carried_value ((h.push x hS.2 hv).carried hdefined a) ht).2
    first | exact this.1 | exact this.2
  | .div a b | .mod a b | .qdiv a b | .map_diff a b | .seq_nth a b =>
    obtain ⟨⟨_, h1⟩, h2⟩ := then_some ht
    obtain ⟨-, ha⟩ := carried_value (h.carried hdefined a) h1
    obtain ⟨rfl, hb⟩ := carried_value (h.carried hdefined b) h2
    simp only [Carried, isFunction, Bool.false_eq_true, ite_false, __smtx_model_eval, ha, hb]
    first
      | rw [h.applyConstant (notDefined (by rfl)) wf_div.1 (by rfl)]
      | rw [h.applyConstant (notDefined (by rfl)) wf_div.2 (by rfl)]
      | exact map_diff_domain h.domain _ _
      | exact seq_nth_constants (fun T => (h.constants _ _ (notDefined (by rfl))).trans
          (relabelAt_value (by rfl) _)) _ _
  | .or a b
  | .and a b
  | .imp a b
  | .xor a b
  | .eq a b
  | .plus a b
  | .neg a b
  | .mult a b
  | .lt a b
  | .leq a b
  | .gt a b
  | .geq a b
  | .divisible a b
  | .div_total a b
  | .mod_total a b
  | .select a b
  | .concat a b
  | .repeat a b
  | .bvand a b
  | .bvor a b
  | .bvnand a b
  | .bvnor a b
  | .bvxor a b
  | .bvxnor a b
  | .bvcomp a b
  | .bvadd a b
  | .bvmul a b
  | .bvudiv a b
  | .bvurem a b
  | .bvsub a b
  | .bvsdiv a b
  | .bvsrem a b
  | .bvsmod a b
  | .bvult a b
  | .bvule a b
  | .bvugt a b
  | .bvuge a b
  | .bvslt a b
  | .bvsle a b
  | .bvsgt a b
  | .bvsge a b
  | .bvshl a b
  | .bvlshr a b
  | .bvashr a b
  | .zero_extend a b
  | .sign_extend a b
  | .rotate_left a b
  | .rotate_right a b
  | .bvuaddo a b
  | .bvsaddo a b
  | .bvumulo a b
  | .bvsmulo a b
  | .bvusubo a b
  | .bvssubo a b
  | .bvsdivo a b
  | .str_concat a b
  | .str_contains a b
  | .str_at a b
  | .str_prefixof a b
  | .str_suffixof a b
  | .str_lt a b
  | .str_leq a b
  | .re_exp a b
  | .re_range a b
  | .re_concat a b
  | .re_inter a b
  | .re_union a b
  | .re_diff a b
  | .str_in_re a b
  | .seq_diff a b
  | .set_union a b
  | .set_inter a b
  | .set_minus a b
  | .set_member a b
  | .set_subset a b
  | .qdiv_total a b
  | .int_to_bv a b =>
    obtain ⟨⟨_, h1⟩, h2⟩ := then_some ht
    obtain ⟨-, ha⟩ := carried_value (h.carried hdefined a) h1
    obtain ⟨rfl, hb⟩ := carried_value (h.carried hdefined b) h2
    simp only [Carried, isFunction, Bool.false_eq_true, ite_false, __smtx_model_eval, ha, hb]
  | .ite a b c
  | .store a b c
  | .extract a b c
  | .str_substr a b c
  | .str_replace a b c
  | .str_indexof a b c
  | .str_update a b c
  | .str_replace_all a b c
  | .str_replace_re a b c
  | .str_replace_re_all a b c
  | .str_indexof_re a b c
  | .re_loop a b c =>
    obtain ⟨⟨_, h1⟩, h2⟩ := then_some ht
    obtain ⟨⟨_, h1⟩, h3⟩ := then_some h1
    obtain ⟨-, ha⟩ := carried_value (h.carried hdefined a) h1
    obtain ⟨-, hb⟩ := carried_value (h.carried hdefined b) h3
    obtain ⟨rfl, hc⟩ := carried_value (h.carried hdefined c) h2
    simp only [Carried, isFunction, Bool.false_eq_true, ite_false, __smtx_model_eval, ha, hb, hc]
  | .DtSel .. | .DtTester .. | .lam .. | .choice .. | .bind .. | .str_indexof_re_split ..
  | ._at_strings_occur_index .. | ._at_strings_occur_index_re .. => contradiction
termination_by structural t => t

end Noesis.LogosTheories
