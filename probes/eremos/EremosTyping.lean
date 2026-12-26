import EremosNames
import EremosTerms
import EremosProofs.Sort

/-!
# The sorts of Eremos's nodes are the sorts of their terms

Eremos works out the sort of each node, and Noesis works out the sort of each term with Logos. We
prove that these are the same for every operator of Eremos. So where the terms are equal, the sorts
are too.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder Regex TextOp)

/-! ## Applications -/

/-- The type of a function applied to arguments. `C` is the type of functions, or that of
constructors which expect arguments. -/
theorem apply_type {C : SmtType → SmtType → SmtType} {T : SmtType}
    (hC : ∀ (s : Srt) U, __smtx_typeof_apply (C s.toSmt U) s.toSmt = U) :
    ∀ {ss : List Srt} {ts : List SmtTerm} {f : SmtTerm},
      (∀ a, __smtx_typeof (.Apply f a) = __smtx_typeof_apply (__smtx_typeof f) (__smtx_typeof a)) →
      __smtx_typeof f = ss.foldr (fun s U => C s.toSmt U) T →
      ts.map __smtx_typeof = ss.map Srt.toSmt → __smtx_typeof (ts.foldl .Apply f) = T
  | [], ts, f, _, hf, ht => by
    obtain rfl : ts = [] := by simpa using ht
    exact hf
  | p :: ps, ts, f, ha, hf, ht => by
    obtain ⟨a, as, rfl, h1, h2⟩ := List.map_eq_cons_iff.mp ht
    refine apply_type hC (ss := ps) (f := .Apply f a) (fun _ => by rw [__smtx_typeof] <;> simp) ?_
      h2
    rw [ha, hf, h1]
    exact hC _ _

theorem distinct_type {s : Srt} : ∀ {ts : List SmtTerm}, (∀ t ∈ ts, __smtx_typeof t = s.toSmt) →
    __smtx_typeof (Eremos.distinctTerm ts) = .Bool
  | [], _ => by simp [Eremos.distinctTerm, __smtx_typeof]
  | a :: as, h => by
    have ih := distinct_type fun t ht => h t (List.mem_cons_of_mem _ ht)
    have ha := h a (List.mem_cons_self ..)
    have : ∀ bs : List SmtTerm, (∀ t ∈ bs, __smtx_typeof t = s.toSmt) → __smtx_typeof
        (bs.foldr (fun b t => .and (.not (.eq a b)) t) (Eremos.distinctTerm as)) = .Bool := by
      intro bs hbs
      induction bs with
      | nil => exact ih
      | cons b bs ihb =>
        have hb := hbs b (List.mem_cons_self ..)
        have := ihb fun t ht => hbs t (List.mem_cons_of_mem _ ht)
        simp [__smtx_typeof, this, ha, hb, __smtx_typeof_eq, __smtx_typeof_guard, native_ite,
          native_Teq, Srt.toSmt_ne_none]
    exact this as fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem word_type {w n : Nat} (h : n < 2 ^ w) : __smtx_typeof (.Binary w n) = .BitVec w := by
  have h1 : (n : Int) % 2 ^ w = n := by
    have : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
    rw [← this, ← Int.natCast_emod, Nat.mod_eq_of_lt h]
  have : ¬(w : Int) < 0 := by omega
  simp [__smtx_typeof, native_ite, native_and, native_zleq, native_zeq, native_mod_total,
    native_int_pow2, native_zexp_total, native_int_to_nat, h1, this]

theorem bit_type {a : SmtTerm} {w k : Nat} (ha : __smtx_typeof a = .BitVec w) (hk : k < w) :
    __smtx_typeof (Eremos.bitTerm a k) = .Bool := by
  have : (k : Int) + 1 + -(k : Int) = 1 := by omega
  have h1 : native_and true (native_zeq 1 (native_mod_total 1 (native_int_pow2 1))) = true := by
    decide
  simp [Eremos.bitTerm, __smtx_typeof, h1, ha, __smtx_typeof_extract, __smtx_typeof_eq,
    __smtx_typeof_guard, native_ite, native_Teq, native_zleq, native_zlt, native_zplus, native_zneg,
    native_nat_to_int, native_int_to_nat, hk, this]

theorem lowest_type {a : SmtTerm} {w : Nat} (ha : __smtx_typeof a = .BitVec w) :
    ∀ (n k : Nat), k + n = w → __smtx_typeof (Eremos.lowestTerm w a k n) = .BitVec w
  | 0, k, h => word_type (by rw [← h]; exact Nat.lt_two_pow_self)
  | n + 1, k, h => by
    have h1 := lowest_type ha n (k + 1) (by omega)
    have h2 := bit_type ha (k := k) (by omega)
    have h3 := word_type (w := w) (n := k) (Nat.lt_trans (by omega : k < w) Nat.lt_two_pow_self)
    simp [Eremos.lowestTerm, __smtx_typeof, h1, h2, __smtx_typeof_ite, native_ite, native_Teq] at *
    simp [*]

theorem highest_type {a : SmtTerm} {w : Nat} (ha : __smtx_typeof a = .BitVec w) :
    ∀ (n : Nat), n ≤ w → __smtx_typeof (Eremos.highestTerm w a n) = .BitVec w
  | 0, h => word_type (w := w) (n := 0) (Nat.two_pow_pos w)
  | n + 1, h => by
    have h1 := highest_type ha n (by omega)
    have h2 := bit_type ha (k := n) (by omega)
    have h3 := word_type (w := w) (n := n) (Nat.lt_trans (by omega : n < w) Nat.lt_two_pow_self)
    simp [Eremos.highestTerm, __smtx_typeof, h1, h2, __smtx_typeof_ite, native_ite, native_Teq] at *
    simp [*]

theorem dt_cons_rec (T : SmtType) (d : SmtDatatype) (n : Nat) :
    __smtx_typeof_dt_cons_rec T d n = __smtx_typeof_dt_cons_value_rec T d n := by
  fun_induction __smtx_typeof_dt_cons_rec T d n <;> simp_all [__smtx_typeof_dt_cons_value_rec]

theorem constructor_type {d : Eremos.Datatype} {c : Nat} {ss : List Srt} (h : d.fields c = some ss)
    :
    __smtx_typeof (.DtCons (native_string_lit d.name) d.block.toSmt c) = Eremos.constructorType
      (Srt.datatype d).toSmt ss := by
  have h1 := d.typeof_constructor h
  have h2 := (Srt.datatype d).type_wf
  simp only [Srt.toSmt] at h1 h2
  simp only [__smtx_typeof, __smtx_typeof_guard_wf, h2, native_ite, dt_cons_rec]
  simpa [__smtx_typeof_value, Srt.toSmt] using h1

theorem regex_type : ∀ {r : Regex}, r.valid = true → __smtx_typeof r.toSmt = .RegLan := by
  intro r h
  induction r <;>
    simp_all [Regex.valid, Regex.toSmt, __smtx_typeof, native_ite, native_Teq,
      __smtx_typeof_re_loop, native_zleq, native_string_valid, Eremos.Text.valid, native_char_valid,
      native_z_max_code_point, Eremos.Text.maxChar]
  · exact fun x hx => of_decide_eq_true (h x hx)
  · rw [ite_eq_left (of_decide_eq_true h.1), ite_eq_left (of_decide_eq_true h.2)]

theorem text_type {f : TextOp} {ts : List SmtTerm} (hf : f.valid = true)
    (ht : ts.map __smtx_typeof = f.params.map Srt.toSmt) : __smtx_typeof (f.toSmt ts) =
       f.result.toSmt := by
  cases f <;> simp only [TextOp.params, List.map_cons, List.map_nil, List.map_eq_cons_iff,
    List.map_eq_nil_iff, Srt.toSmt] at ht
  all_goals obtain ⟨a, _, rfl, ha, ht⟩ := ht
  all_goals try (obtain ⟨b, _, rfl, hb, ht⟩ := ht)
  all_goals try (obtain ⟨c, _, rfl, hc, rfl⟩ := ht)
  all_goals simp_all [TextOp.valid, TextOp.toSmt, TextOp.result, __smtx_typeof, native_ite,
    native_Teq, Srt.toSmt, regex_type, __smtx_typeof_eq, __smtx_typeof_guard,
    __smtx_typeof_seq_op_1_ret, __smtx_typeof_seq_op_2, __smtx_typeof_str_substr,
    __smtx_typeof_seq_op_2_ret, __smtx_typeof_str_indexof, __smtx_typeof_seq_op_3,
    __smtx_typeof_seq_diff, native_string_valid, Eremos.Text.valid, native_char_valid,
    native_z_max_code_point, Eremos.Text.maxChar]
  exact fun x hx => of_decide_eq_true (hf x hx)

/-! ## All operators -/

/-- **Eremos and Logos agree on the sort of every operator's result.** -/
theorem op_typeof {op : Op} {ss : List Srt} {s : Srt} {ts : List SmtTerm} (h : op.sort ss = some s)
    (ht : ts.map __smtx_typeof = ss.map Srt.toSmt) : __smtx_typeof (op.toSmt ts) = s.toSmt := by
  have ht' := ht
  unfold Op.sort at h
  split at h <;> simp only [List.map_cons, List.map_nil, List.map_eq_cons_iff, List.map_eq_nil_iff,
    reduceCtorEq, Srt.toSmt, Option.ite_none_right_eq_some, Option.ite_none_left_eq_some,
    Option.some.injEq] at ht h
  all_goals try (obtain ⟨a, _, rfl, ha, ht⟩ := ht)
  all_goals try (obtain ⟨b, _, rfl, hb, ht⟩ := ht)
  all_goals try (obtain ⟨c, _, rfl, hc, ht⟩ := ht)
  all_goals try subst ht
  all_goals (obtain ⟨h1, h⟩ := h)
  all_goals try subst h
  case h_2 =>
    obtain ⟨-, rfl⟩ := h1
    refine apply_type (C := .FunType) (fun s U => ?_) (fun _ => by rw [__smtx_typeof] <;> simp) ?_
      ht
    · simp [__smtx_typeof_apply, __smtx_typeof_guard, native_ite, native_Teq, Srt.toSmt_ne_none]
    · simp only [__smtx_typeof, __smtx_typeof_guard_wf, native_ite, Eremos.functionType_wf,
        ite_true]
      rfl
  case h_12 =>
    rename_i s _ _
    refine distinct_type (s := s) fun t h => ?_
    have h := List.mem_map_of_mem (f := __smtx_typeof) h
    rw [ht'] at h
    obtain ⟨u, hu, e⟩ := List.mem_map.mp h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact e.symm
    · rw [← e, h1 u hu]
  case h_28 => exact word_type h1
  case h_29 f _ _ =>
    subst h1
    cases f
    · simp [Op.toSmt, Eremos.WordUnary.toSmt, __smtx_typeof, ha, __smtx_typeof_bv_op_1, Srt.toSmt]
    · simp [Op.toSmt, Eremos.WordUnary.toSmt, __smtx_typeof, ha, __smtx_typeof_bv_op_1, Srt.toSmt]
    · exact lowest_type ha _ 0 (Nat.zero_add _)
    · exact highest_type ha _ (Nat.le_refl _)
  case h_30 f _ _ _ =>
    obtain ⟨rfl, rfl⟩ := h1
    cases f <;> simp [Op.toSmt, Eremos.WordBinary.toSmt, __smtx_typeof, ha, hb,
      __smtx_typeof_bv_op_2, native_ite, native_nateq, Srt.toSmt]
  case h_32 u v =>
    have : ((u : Int) + v).toNat = u + v := by omega
    simp [Op.toSmt, __smtx_typeof, ha, hb, __smtx_typeof_concat, native_zplus, native_nat_to_int,
      native_int_to_nat, Srt.toSmt, this]
  case h_33 h l w =>
    have h2 : ((h : Int) + 1 + -(l : Int)).toNat = h + 1 - l := by omega
    have h3 : (0 : Int) < (h : Int) + 1 + -(l : Int) := by omega
    simp [Op.toSmt, __smtx_typeof, ha, __smtx_typeof_extract, native_ite, native_zleq, native_zlt,
      native_zplus, native_zneg, native_nat_to_int, native_int_to_nat, Srt.toSmt, h2, h3, h1.2]
  case h_34 k w =>
    have : ((k : Int) + w).toNat = k + w := by omega
    simp [Op.toSmt, __smtx_typeof, ha, __smtx_typeof_zero_extend, native_ite, native_zleq,
      native_zplus, native_nat_to_int, native_int_to_nat, Srt.toSmt, this]
  case h_35 w k v =>
    subst h1
    have : ((k : Int) + v).toNat = k + v := by omega
    simp [Op.toSmt, __smtx_typeof, ha, __smtx_typeof_sign_extend, native_ite, native_zleq,
      native_zplus, native_nat_to_int, native_int_to_nat, Srt.toSmt, this]
  case h_38 =>
    refine apply_type (C := .DtcAppType) (fun s U => ?_) (fun _ => by simp only [__smtx_typeof])
      (constructor_type h1) ht
    simp [__smtx_typeof_apply, __smtx_typeof_guard, native_ite, native_Teq, Srt.toSmt_ne_none]
  case h_39 d c k _ =>
    subst h1
    obtain ⟨ss, hss, hs⟩ := Option.bind_eq_some_iff.mp h
    have := Eremos.Datatype.typeof_selector _ hss k
    simp [Op.toSmt, __smtx_typeof, ha, this, hs, __smtx_typeof_guard_wf, Srt.type_wf, native_ite,
      __smtx_typeof_apply, __smtx_typeof_guard, native_Teq]
  case h_40 d c e =>
    obtain ⟨he, h1⟩ := h1
    rw [he] at ha
    obtain ⟨ss, hss⟩ := Option.isSome_iff_exists.mp h1
    have h2 := constructor_type hss
    have h3 := (Srt.datatype d).type_wf
    simp only [Srt.toSmt] at h2 h3
    have h4 : Eremos.constructorType (.Datatype (native_string_lit d.name) d.block.toSmt) ss ≠
        .None := by
      cases ss <;> simp [Eremos.constructorType]
    simp only [__smtx_typeof, __smtx_typeof_guard_wf, h3, native_ite, ite_true] at h2
    simp [Op.toSmt, __smtx_typeof, ha, h2, h4, __smtx_typeof_apply, __smtx_typeof_guard, native_ite,
      native_Teq, Srt.toSmt]
  case h_44 =>
    obtain ⟨rfl, h1⟩ := h1
    exact text_type h1 ht
  all_goals simp_all [Op.toSmt, __smtx_typeof, native_ite, native_Teq, Srt.toSmt, __smtx_typeof_ite,
    __smtx_typeof_eq, __smtx_typeof_guard, __smtx_typeof_guard_wf, Srt.type_wf, Srt.toSmt_ne_none,
    __smtx_typeof_arith_overload_op_2, __smtx_typeof_arith_overload_op_2_ret, __smtx_typeof_select,
    __smtx_typeof_store, __smtx_typeof_map_diff, __smtx_typeof_bv_op_1_ret,
    __smtx_typeof_bv_op_2_ret, native_and, native_nateq, __smtx_typeof_int_to_bv, native_zleq,
    native_int_to_nat]

/-- **The term of a node has the sort of the node.** -/
theorem Good.typeof {b : Builder} (hb : Good b) {i : Nat} : ∀ {s : Srt}, b.sorts[i]? = some s →
    __smtx_typeof (term b.nodes i) = s.toSmt := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro s hs
    have hi := hb.size ▸ (Array.getElem?_eq_some_iff.mp hs).1
    have hn := Array.getElem?_eq_getElem hi
    have ho := hb.ordered _ _ hn
    have h := hb.sorts _ _ hn
    rw [hs] at h
    obtain ⟨ss, hss, h⟩ := Option.bind_eq_some_iff.mp h
    rw [term_eq hn ho]
    refine op_typeof h ?_
    rw [List.map_map]
    generalize b.nodes[i].args = args at ho hss
    clear h hn hs
    induction args generalizing ss with
    | nil => obtain rfl : [] = ss := by simpa [sortsOf] using hss
             rfl
    | cons a args iha =>
      rw [sortsOf_cons, Option.bind_eq_some_iff] at hss
      obtain ⟨s, hs, h⟩ := hss
      obtain ⟨ss', hss, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.map_cons, List.map_cons, iha _ (fun a h => ho a (List.mem_cons_of_mem _ h)) hss]
      exact congrArg (· :: _) (ih a (ho a (List.mem_cons_self ..)) hs)

end Noesis.EremosNodes
