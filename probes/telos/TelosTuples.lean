import TelosOperators

/-!
# Tuples

Telos builds the terms that Noesis reads for `tuple`, `tuple.select` and `tuple.update`. A tuple is
a value of a datatype with one constructor for both.
-/

namespace Noesis.TelosTuples

set_option autoImplicit false

open Eo Smtm SmtEval
open Telos (Node Op Kind TypeNode)
open LogosTheories (tupleName tupleBlock tupleTerm fieldSorts updateFields)
open TelosState TelosNodes

/-- The sort of the tuples with components of the sorts `Ts`. -/
theorem tuple_fields : ∀ Ts : List TypeNode,
    (TypeNode.mkTuple Ts).tupleFields = (Sorts Ts).foldr SmtDatatypeCons.cons .unit
  | [] => rfl
  | T :: Ts => by
    rw [TypeNode.mkTuple, List.foldr_cons, TypeNode.tupleFields]
    exact congrArg _ (tuple_fields Ts)

theorem tuple_isTuple (Ts : List TypeNode) : (TypeNode.mkTuple Ts).isTuple = true := by cases Ts <;> rfl

theorem tuple_sort (Ts : List TypeNode) : (TypeNode.mkTuple Ts).asTy = .Datatype tupleName (tupleBlock (Sorts Ts)) := by
  rw [TypeNode.asTy_tuple (tuple_isTuple Ts), tuple_fields]
  rfl

/-! ## New tuples -/

/-- The tuple of `cs`, a component at a time. -/
def nestNode (k : Kind) (cs : List Node) : Node :=
  cs.foldr (fun a acc => castNode (.kind k) #[a, acc]) (castNode (.kind .TUPLE_UNIT) #[])

theorem num_sels (Ts : List SmtType) : __smtx_dtc_num_sels (Ts.foldr .cons .unit) = Ts.length := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => rw [List.foldr_cons, __smtx_dtc_num_sels, ih]; rfl

theorem prepend_foldl (D : SmtDatatypeDecl) (d : SmtDatatype) (rest acc : SmtTerm) : ∀ n : Nat,
    __eo_to_smt_tuple_prepend_rec D d rest n acc =
      ((List.range n).map fun k => SmtTerm.Apply (.DtSel tupleName D 0 k) rest).foldl .Apply acc
  | 0 => rfl
  | n + 1 => by
    rw [__eo_to_smt_tuple_prepend_rec, prepend_foldl D d rest acc n, List.range_succ, List.map_append, List.foldl_append]
    rfl

theorem prepend_smt {t rest : SmtTerm} {T : SmtType} {Ts : List SmtType}
    (hr : __smtx_typeof rest = .Datatype tupleName (tupleBlock Ts))
    (hne : __eo_to_smt_tuple_prepend t T rest ≠ .None) : __eo_to_smt_tuple_prepend t T rest =
      ((List.range Ts.length).map fun k => SmtTerm.Apply (.DtSel tupleName (tupleBlock Ts) 0 k) rest).foldl
        .Apply (.Apply (.DtCons tupleName (tupleBlock (T :: Ts)) 0) t) := by
  rw [__eo_to_smt_tuple_prepend, hr, tupleBlock, __eo_to_smt_tuple_prepend_of_type] at hne ⊢
  unfold native_ite at hne ⊢
  split at hne
  · rename_i h
    rw [ite_eq_left h, prepend_foldl, __smtx_dt_num_sels, num_sels]
    rfl
  · contradiction

theorem tuple_smt {cs : List Node} {Ts : List TypeNode} (h : List.Forall₂ Arg cs Ts) :
    ∀ {T : TypeNode}, (nestNode .TUPLE cs).checkedType = some T →
      T = TypeNode.mkTuple Ts ∧ (nestNode .TUPLE cs).toSmt = tupleTerm (Sorts Ts) (Terms cs) := by
  induction h with
  | nil =>
    intro T hT
    change (Node.app (.kind .TUPLE_UNIT) [].toArray).checkedType = some T at hT
    have h := (right_constant (k := .TUPLE_UNIT) (fun _ => rfl) rfl rfl (by simp) .nil rfl hT rfl).term
    rw [type_app ⟨by simp, by simp, by simp⟩] at hT
    exact ⟨(Option.some.inj hT).symm, h⟩
  | @cons c C cs Ts h1 _ ih =>
    intro T hT
    rw [show nestNode .TUPLE (c :: cs) = Node.app (.kind .TUPLE) [c, nestNode .TUPLE cs].toArray from rfl] at hT ⊢
    have hne := toSmt_ne hT
    rw [type_app ⟨by simp, by simp, by simp⟩, Option.bind_eq_some_iff] at hT
    obtain ⟨Us, h3, h4⟩ := hT
    obtain _ | ⟨h5, _ | ⟨h6, ⟨⟩⟩⟩ := mapM_types h3
    obtain rfl := Option.some.inj (h1.type.symm.trans h5)
    obtain ⟨rfl, h7⟩ := ih h6
    change (if (TypeNode.tuple C (TypeNode.mkTuple Ts)).valid then some (TypeNode.tuple C (TypeNode.mkTuple Ts))
      else none) = some T at h4
    split at h4 <;> try contradiction
    refine ⟨(Option.some.inj h4).symm, ?_⟩
    have h8 : (Node.app (.kind .TUPLE) [c, nestNode .TUPLE cs].toArray).toSmt =
        __eo_to_smt_tuple_prepend c.toSmt (__smtx_typeof c.toSmt) (nestNode .TUPLE cs).toSmt :=
      (spine_eo (k := .TUPLE) (cs := [c, nestNode .TUPLE cs]) rfl rfl).trans rfl
    rw [h8] at hne ⊢
    rw [prepend_smt ((typeof_toSmt h6).trans (tuple_sort Ts)) hne, typeof_toSmt h1.type, h7]
    simp [tupleTerm]

theorem right_tuple : Right LogosTheories.newTupleTerm
    (fun cs => if cs.isEmpty then none else some (nestNode .TUPLE cs)) := by
  intro cs Ts n T t ha h hT ht
  dsimp only at h
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  unfold LogosTheories.newTupleTerm at ht
  split at ht <;> try contradiction
  obtain rfl := Option.some.inj ht
  refine ⟨(tuple_smt ha hT).2, fun i hi => ?_⟩
  -- The term of a tuple is an application, or the constructor.
  have apps : ∀ (ts : List SmtTerm) (f : SmtTerm), (∀ i, f ≠ .Numeral i) → ∀ i, ts.foldl .Apply f ≠ .Numeral i := by
    intro ts
    induction ts with
    | nil => exact fun _ h => h
    | cons t ts ih => exact fun f _ => ih _ (by simp)
  revert hi
  generalize Sorts Ts = Us
  generalize Terms cs = us
  cases Us with
  | nil => simp [tupleTerm]
  | cons U Us =>
    cases us with
    | nil => simp [tupleTerm]
    | cons u us =>
      rw [tupleTerm]
      exact fun hi => (apps _ _ (by simp) i hi).elim

/-! ## Components -/

theorem type_index (k : Kind) (is : List Int) (cs : List Node) :
    (Node.app (.indexed k is.toArray) cs.toArray).checkedType =
      (cs.mapM Node.checkedType).bind (Node.checkIndexed k is) := by
  have hm : (cs.map Node.checkType).mapM Node.Checked.type? = cs.mapM Node.checkedType := by
    rw [List.mapM_map]; rfl
  rw [Node.checkedType, checkType_app]
  dsimp only
  unfold Node.Checked.indexed
  rw [hm]
  cases (cs.mapM Node.checkedType).bind (Node.checkIndexed k is) <;> rfl

/-- What `opApp` builds for an operator with the indices `is` and `m` arguments. -/
def indexNode (k : Kind) (is : List Int) (m : Nat) (cs : List Node) : Option Node :=
  if cs.length = m then some (.app (.indexed k is.toArray) cs.toArray) else none

theorem fields_tuple : ∀ {T : TypeNode} {Fs : List TypeNode}, T.tupleFields? = some Fs → T = TypeNode.mkTuple Fs
  | .unitTuple, _, h => by
    obtain rfl := Option.some.inj h
    rfl
  | .tuple T U, _, h => by
    obtain ⟨Fs, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [fields_tuple h1]
    rfl

/-- The sort of a term that has the component `i`. -/
theorem field_sort {T U : TypeNode} {i : Int} (h : Node.tupleField T i = some U) :
    0 ≤ i ∧ ∃ Ts, T.asTy = .Datatype tupleName (tupleBlock Ts) := by
  unfold Node.tupleField at h
  obtain ⟨_, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨Fs, hF, -⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨?_, Sorts Fs, by rw [fields_tuple hF, tuple_sort]⟩
  unfold guard at h1
  split at h1 <;> try contradiction
  rename_i h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2.1

section

variable {T : SmtType} (hT : fieldSorts.arguments T = []) (D : SmtDatatypeDecl)
include hT

theorem constructor_length : ∀ (c : SmtDatatypeCons) (d : SmtDatatype),
    (fieldSorts.arguments (__smtx_typeof_dt_cons_rec T (.sum (__smtx_dtc_resolve c D) d) 0)).length = __smtx_dtc_num_sels c
  | .unit, d => by rw [__smtx_dtc_resolve, __smtx_typeof_dt_cons_rec, hT]; rfl
  | .cons U c, d => by
    obtain ⟨V, h⟩ : ∃ V, __smtx_dtc_resolve (.cons U c) D = .cons V (__smtx_dtc_resolve c D) := by
      cases U <;> exact ⟨_, rfl⟩
    rw [h, __smtx_typeof_dt_cons_rec, fieldSorts.arguments, List.length_cons, constructor_length c d]
    rfl

theorem datatype_length : ∀ (d : SmtDatatype) (i : Nat),
    (fieldSorts.arguments (__smtx_typeof_dt_cons_rec T (__smtx_dt_resolve d D) i)).length = __smtx_dt_num_sels d i
  | .null, i => by simp [__smtx_dt_resolve, __smtx_typeof_dt_cons_rec, fieldSorts.arguments, __smtx_dt_num_sels]
  | .sum c d, 0 => constructor_length hT D c _
  | .sum c d, i + 1 => by
    rw [__smtx_dt_resolve, __smtx_typeof_dt_cons_rec, __smtx_dt_num_sels, datatype_length d i]

end

/-- The fields that Logos counts are those that Noesis lists. -/
theorem sels_length (x : native_String) (D : SmtDatatypeDecl) (i : Nat) :
    __smtx_dt_num_sels (__smtx_dd_lookup x D) i = (fieldSorts x D i).length :=
  (datatype_length (T := .Datatype x D) rfl D _ i).symm

/-- Logos's term for a new value of a field. -/
theorem updater_smt {x : native_String} {D : SmtDatatypeDecl} {i j : Nat} (t u : SmtTerm)
    (h : j < (fieldSorts x D i).length) : __eo_to_smt_updater (.DtSel x D i j) t u =
      .ite (.Apply (.DtTester x D i) t) ((updateFields x D i j t u).foldl .Apply (.DtCons x D i)) t := by
  have fields : ∀ (n : Nat) (acc : SmtTerm), __eo_to_smt_updater_rec (.DtSel x D i j) n t u acc =
      ((List.range n).map fun k => if k = j then u else SmtTerm.Apply (.DtSel x D i k) t).foldl .Apply acc := by
    intro n acc
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [__eo_to_smt_updater_rec, ih, List.range_succ, List.map_append, List.foldl_append]
      simp [native_ite, native_nateq, eq_comm]
  rw [__eo_to_smt_updater, sels_length, fields, updateFields]
  simp [native_ite, native_zlt, native_nat_to_int, h]

theorem right_select {i : Int} : Right (LogosTheories.ofTupleTerm i.toNat (.selector 0 i.toNat))
    (indexNode .TUPLE_SELECT [i] 1) := by
  intro cs Ts n T t ha h hT ht
  unfold indexNode at h
  split at h <;> try contradiction
  rename_i hl
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain rfl := Option.some.inj h
  obtain _ | ⟨h1, ⟨⟩⟩ := ha
  rename_i C
  rw [type_index, types_mapM (.cons h1.type .nil), Option.bind_some] at hT
  obtain ⟨hi, Us, h2⟩ := field_sort (T := C) (U := T) (i := i) hT
  rw [Sorts, List.map_cons, h2] at ht
  simp only [LogosTheories.ofTupleTerm, List.head?_cons] at ht
  split at ht <;> try contradiction
  simp only [LogosTheories.datatypeTerm, LogosTheories.ofSortTerm, List.map_cons, List.map_nil, ↓reduceIte,
    Option.some.injEq] at ht
  subst ht
  refine ⟨?_, by simp⟩
  rw [toSmt_app]
  change __eo_to_smt_tuple_select (__smtx_typeof c.toSmt) (.Numeral i) c.toSmt = _
  rw [typeof_toSmt h1.type, h2, tupleBlock, __eo_to_smt_tuple_select]
  simp [native_ite, native_and, native_streq, native_zleq, native_int_to_nat, hi, tupleName]
  rfl

theorem right_update {i : Int} : Right (LogosTheories.ofTupleTerm i.toNat (.updater 0 i.toNat))
    (indexNode .TUPLE_UPDATE [i] 2) := by
  intro cs Ts n T t ha h hT ht
  unfold indexNode at h
  split at h <;> try contradiction
  rename_i hl
  obtain ⟨c, e, rfl⟩ := List.length_eq_two.mp hl
  obtain rfl := Option.some.inj h
  obtain _ | ⟨h1, _ | ⟨h3, ⟨⟩⟩⟩ := ha
  rename_i C U
  rw [type_index, types_mapM (.cons h1.type (.cons h3.type .nil)), Option.bind_some] at hT
  simp only [Node.checkIndexed] at hT
  split at hT <;> try contradiction
  rename_i h4
  obtain ⟨hi, Us, h2⟩ := field_sort (eq_of_beq h4)
  rw [Sorts, List.map_cons, h2] at ht
  simp only [LogosTheories.ofTupleTerm, List.head?_cons] at ht
  split at ht <;> try contradiction
  rename_i h5
  simp only [LogosTheories.datatypeTerm, LogosTheories.updateTerm, List.map_cons, List.map_nil, true_and,
    Option.ite_none_right_eq_some, Option.some.injEq] at ht
  obtain ⟨-, rfl⟩ := ht
  refine ⟨?_, by simp⟩
  rw [toSmt_app]
  change __eo_to_smt_tuple_update (__smtx_typeof c.toSmt) (.Numeral i) c.toSmt e.toSmt = _
  rw [typeof_toSmt h1.type, h2, ← updater_smt _ _ h5.2, tupleBlock, __eo_to_smt_tuple_update]
  simp [native_ite, native_and, native_streq, native_zleq, native_int_to_nat, hi, tupleName]
  rfl

end Noesis.TelosTuples
