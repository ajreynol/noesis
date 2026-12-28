import TelosNodes
import TelosProofs.Core.Node.CheckedDatatype

/-!
# The types of Telos's nodes

Telos checks the type of each node, and whether the type itself is a valid one. We show three things.
The type of a node is always valid. Two valid types with the same sort are the same type. And a type whose
sort is well-formed for Logos is valid, so Telos refuses no sort that Noesis accepts.
-/

namespace Noesis.TelosTypes

set_option autoImplicit false

open Smtm SmtEval Eo
open Telos (Node Op Kind TypeNode DtDecl Dt DtCons)
open Telos.Node (Checked)
open TelosNodes

/-! ## Valid types with the same sort -/

theorem asTy_inj {T U : TypeNode} (hT : T.valid = true) (hU : U.valid = true) (h : T.asTy = U.asTy) : T = U :=
  Option.some.inj ((TypeNode.valid_sound T hT).roundtrip.symm.trans
    ((congrArg _ h).trans (TypeNode.valid_sound U hU).roundtrip))

theorem asTys_inj : ∀ {Ts Us : List TypeNode}, (∀ T ∈ Ts, T.valid = true) → (∀ U ∈ Us, U.valid = true) →
    Ts.map TypeNode.asTy = Us.map TypeNode.asTy → Ts = Us
  | [], [], _, _, _ => rfl
  | T :: Ts, U :: Us, hT, hU, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [asTy_inj (hT T (by simp)) (hU U (by simp)) h.1,
      asTys_inj (fun x hx => hT x (by simp [hx])) (fun x hx => hU x (by simp [hx])) h.2]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

/-! ## The fields of a datatype -/

theorem lookup_fields {full : Std.HashSet String} {s : String} : ∀ {d : DtDecl} {known : Std.HashSet String} {f : Dt},
    d.checkNames full = some known → d.lookup? s = some f → f.checkFields full = true
  | .nil, _, _, _, h => by contradiction
  | .cons s' d rest, known, f, h, hl => by
    rw [DtDecl.checkNames, DtDecl.checkCons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ks, h1, _, h2, -⟩ := h
    simp only [guard] at h2
    split at h2 <;> try contradiction
    rename_i h3
    simp only [Bool.and_eq_true] at h3
    rw [DtDecl.lookup?] at hl
    split at hl
    · obtain rfl := Option.some.inj hl
      exact h3.1.2
    · exact lookup_fields h1 hl

theorem dt_mem {full : Std.HashSet String} : ∀ {d : Dt}, d.checkFields full = true → ∀ c ∈ d.toList, c.checkFields full = true
  | .null, _, c, hc => by simp [Dt.toList] at hc
  | .sum c d, h, c', hc => by
    rw [Dt.checkFields, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact dt_mem h.2 c' hc

theorem cons_mem {s : String} {d : DtDecl} (hv : (TypeNode.datatype s d).valid = true) : ∀ {c : DtCons},
    c.checkFields d.names = true → ∀ T ∈ c.toList, (T.resolveIn d).componentKind = true ∧ (T.resolveIn d).valid = true
  | .unit, _, T, hT => by simp [DtCons.toList] at hT
  | .cons T c, h, U, hU => by
    rw [DtCons.checkFields, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hU with rfl | hU
    · obtain ⟨h, -⟩ := h
      split at h
      · rename_i r
        simp only [Bool.and_eq_true] at h
        obtain ⟨-, h1, -⟩ := TypeNode.valid_decl hv
        simp only [TypeNode.resolveIn, TypeNode.valid, DtDecl.checkedNames_eq, h1, Bool.and_eq_true, Option.any_some]
        exact ⟨rfl, h⟩
      · rename_i hr
        rw [Bool.and_eq_true] at h
        have : U.resolveIn d = U := by
          unfold TypeNode.resolveIn
          split
          · exact (hr _ rfl).elim
          · rfl
        rw [this]
        exact h
    · exact cons_mem hv h.2 U hU

/-- The fields of a valid datatype have valid types, and none is a function. -/
theorem fields_valid {T : TypeNode} {i : Nat} {Us : List TypeNode} (hv : T.valid = true) (h : T.dtFields? i = some Us) :
    ∀ U ∈ Us, U.componentKind = true ∧ U.valid = true := by
  cases T <;> try contradiction
  rename_i s d
  simp only [TypeNode.dtFields?, TypeNode.dtConstructors?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨f, h1, rfl⟩, c, h2, rfl⟩ := h
  intro U hU
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hU
  exact cons_mem hv (dt_mem (lookup_fields (TypeNode.valid_decl hv).2.1 h1) c (List.mem_of_getElem? h2)) T hT

/-! ## The type of a node is valid -/

theorem fixed_result {args ts : List TypeNode} {res T : TypeNode} (h : Node.fixedArgs args res ts = some T) : T = res := by
  unfold Node.fixedArgs at h
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

theorem same_result {t res T : TypeNode} {ts : List TypeNode} (h : Node.sameArgs t res ts = some T) : T = res := by
  unfold Node.sameArgs at h
  split at h <;> try contradiction
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

theorem arith_valid {res : Option TypeNode} {ts : List TypeNode} {T : TypeNode} (hr : ∀ r, res = some r → r.valid = true)
    (h : Node.checkArith res ts = some T) : T.valid = true := by
  unfold Node.checkArith at h
  split at h <;> try contradiction
  all_goals
    obtain rfl := Option.some.inj h
    cases res with
    | none => rfl
    | some r => exact hr r rfl

theorem unary_valid {res : Option TypeNode} {ts : List TypeNode} {T : TypeNode} (hr : ∀ r, res = some r → r.valid = true)
    (hts : ∀ t ∈ ts, t.valid = true) (h : Node.checkBvUnary res ts = some T) : T.valid = true := by
  unfold Node.checkBvUnary at h
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  cases res with
  | none => exact hts _ (by simp)
  | some r => exact hr r rfl

theorem binary_valid {res : Option TypeNode} {ts : List TypeNode} {T : TypeNode} (hr : ∀ r, res = some r → r.valid = true)
    (hts : ∀ t ∈ ts, t.valid = true) (h : Node.checkBvBinary res ts = some T) : T.valid = true := by
  unfold Node.checkBvBinary at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  cases res with
  | none => exact hts _ (by simp)
  | some r => exact hr r rfl

theorem seq_valid {res : TypeNode → TypeNode} {args : TypeNode → List TypeNode} {ts : List TypeNode} {T : TypeNode}
    (hr : ∀ t, t.valid = true → (res t).valid = true) (hts : ∀ t ∈ ts, t.valid = true)
    (h : Node.checkSeqArgs res args ts = some T) : T.valid = true := by
  unfold Node.checkSeqArgs at h
  split at h <;> try contradiction
  · rw [fixed_result h]; exact hr _ rfl
  · rw [fixed_result h]; exact hr _ (hts _ (by simp))

theorem kind_valid {k : Kind} {ts : List TypeNode} {T : TypeNode} (hts : ∀ t ∈ ts, t.valid = true)
    (h : Node.checkKind k ts = some T) : T.valid = true := by
  have width : ∀ w : Nat, (TypeNode.bitVector w).valid = true := fun w => by simp [TypeNode.valid]
  cases k <;> unfold Node.checkKind at h <;> first
    | contradiction
    | (rw [fixed_result h]; rfl)
    | (rw [same_result h]; rfl)
    | exact arith_valid (by simp [TypeNode.valid]) h
    | exact unary_valid (by simp [TypeNode.valid]) hts h
    | exact binary_valid (by simp [TypeNode.valid]) hts h
    | exact seq_valid (by simp [TypeNode.valid]) hts h
    | (repeat' split at h
       all_goals first
         | contradiction
         | (rw [same_result h]; first | rfl | exact hts _ (.head _))
         | (obtain rfl := Option.some.inj h; first
             | rfl
             | assumption
             | exact hts _ (.head _)
             | exact hts _ (.tail _ (.head _))
             | (have h1 := hts _ (.head _); simp only [TypeNode.valid, Bool.and_eq_true] at h1; exact h1.2))
         | (cases hc : Node.concatWidth _ with
            | none => rw [hc] at h; contradiction
            | some w => rw [hc] at h; obtain rfl := Option.some.inj h; exact width w))

theorem tuple_valid : ∀ {T : TypeNode} {Us : List TypeNode}, T.valid = true → T.tupleFields? = some Us → ∀ U ∈ Us, U.valid = true
  | .unitTuple, _, _, h, U, hU => by
    obtain rfl := Option.some.inj h
    simp at hU
  | .tuple a r, _, hv, h, U, hU => by
    simp only [TypeNode.valid, Bool.and_eq_true] at hv
    obtain ⟨Us, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp hU with rfl | hU
    · exact hv.1.1.2
    · exact tuple_valid hv.2 h1 U hU
  | .boolean, _, _, h, _, _ | .integer, _, _, h, _, _ | .real, _, _, h, _, _ | .string, _, _, h, _, _
  | .regExp, _, _, h, _, _ | .bitVector _, _, _, h, _, _ | .array .., _, _, h, _, _ | .sequence _, _, _, h, _, _
  | .set _, _, _, h, _, _ | .function .., _, _, h, _, _ | .sort _, _, _, h, _, _ | .datatype .., _, _, h, _, _
  | .typeRef _, _, _, h, _, _ => by contradiction

theorem indexed_valid {k : Kind} {is : List Int} {ts : List TypeNode} {T : TypeNode} (hts : ∀ t ∈ ts, t.valid = true)
    (h : Node.checkIndexed k is ts = some T) : T.valid = true := by
  have field : ∀ {t : TypeNode} {i : Int} {u : TypeNode}, Node.tupleField t i = some u → u.valid = true := by
    intro t i u h
    simp only [Node.tupleField, guard, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, h1, Us, h2, h3⟩ := h
    split at h1 <;> try contradiction
    rename_i hv
    rw [Bool.and_eq_true] at hv
    exact tuple_valid hv.2 h2 u (List.mem_of_getElem? h3)
  unfold Node.checkIndexed at h
  split at h <;> try contradiction
  all_goals try (split at h <;> try contradiction)
  all_goals first
    | exact field h
    | (obtain rfl := Option.some.inj h
       first
       | rfl
       | exact hts _ (.head _)
       | (rename_i hc; simp only [TypeNode.valid, decide_eq_true_eq]; exact Int.mul_nonneg (by omega) hc.2)
       | (simp only [TypeNode.valid, decide_eq_true_eq]; omega))

/-- What the checker keeps of a node has valid types. -/
def Fine : Checked → Prop
  | .term t | .symbol t | .bound t => t.valid = true
  | .binder ts | .universal ts => ∀ t ∈ ts, t.valid = true
  | .skolemFn a r => a.valid = true ∧ r.valid = true
  | _ => True

theorem Fine.type {c : Checked} {T : TypeNode} (h : Fine c) (hT : c.type? = some T) : T.valid = true := by
  cases c <;> simp only [Checked.type?, Option.some.injEq, reduceCtorEq] at hT <;> subst hT <;> first | exact h | rfl

theorem fine_types {cs : List Checked} {ts : List TypeNode} (h : ∀ c ∈ cs, Fine c) (ht : cs.mapM Checked.type? = some ts) :
    ∀ t ∈ ts, t.valid = true := by
  induction cs generalizing ts with
  | nil => obtain rfl := Option.some.inj ht; simp
  | cons c cs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
    obtain ⟨t, h1, ts, h2, rfl⟩ := ht
    exact List.forall_mem_cons.mpr ⟨(h c (by simp)).type h1, ih (fun d hd => h d (by simp [hd])) h2⟩

theorem fine_bounds {cs : List Checked} {ts : List TypeNode} (h : ∀ c ∈ cs, Fine c) (ht : cs.mapM Checked.bound? = some ts) :
    ∀ t ∈ ts, t.valid = true := by
  induction cs generalizing ts with
  | nil => obtain rfl := Option.some.inj ht; simp
  | cons c cs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
    obtain ⟨t, h1, ts, h2, rfl⟩ := ht
    refine List.forall_mem_cons.mpr ⟨?_, ih (fun d hd => h d (by simp [hd])) h2⟩
    have hc := h c (by simp)
    cases c <;> simp only [Checked.bound?, Option.some.injEq, reduceCtorEq] at h1
    exact h1 ▸ hc

theorem fine_ofType {o : Option TypeNode} (h : ∀ t, o = some t → t.valid = true) : Fine (Checked.ofType o) := by
  cases o with
  | none => trivial
  | some t => exact h t rfl

theorem fine_app {k : Kind} {cs : List Checked} (h : ∀ c ∈ cs, Fine c) : Fine (Checked.app k cs) := by
  unfold Checked.app
  split
  · split
    · exact fine_bounds h ‹_›
    · trivial
  · split
    · exact h (.binder _) (by simp)
    · trivial
  · split
    · exact h (.binder _) (by simp)
    · trivial
  · split <;> first | rfl | trivial
  · split <;> first | rfl | trivial
  · split
    · trivial
    · rename_i ts h1
      split
      · trivial
      · rename_i t h2
        split
        · trivial
        · exact kind_valid (fine_types h h1) h2

theorem apply_valid : ∀ {F : TypeNode} {ts : List TypeNode} {T : TypeNode}, F.valid = true →
    Checked.applyArgs F ts = some T → T.valid = true
  | F, [], T, hF, h => by
    unfold Checked.applyArgs at h
    exact Option.some.inj h ▸ hF
  | F, t :: ts, T, hF, h => by
    unfold Checked.applyArgs at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [TypeNode.valid, Bool.and_eq_true] at hF
    exact apply_valid hF.2 h

theorem fine_term {k : Kind} {op : Checked} {c : Option Telos.Const} {cs : List Checked} (hop : Fine op) (h : ∀ c ∈ cs, Fine c) :
    Fine (Checked.termApp k op c cs) := by
  unfold Checked.termApp
  split
  · trivial
  · rename_i ts h1
    have hts := fine_types h h1
    split
    · unfold Checked.applySymbol
      split
      · exact fine_ofType fun t ht => apply_valid hop ht
      · exact fine_ofType fun t ht => apply_valid hop ht
      · split
        · exact hop.2
        · trivial
      · trivial
    · split
      · unfold Checked.datatypeApp
        split
        · split
          · rename_i hv
            rw [Bool.and_eq_true] at hv
            exact hv.1
          · trivial
        · split <;> first | rfl | trivial
        · split
          · rename_i hv
            rw [Bool.and_eq_true] at hv
            refine fine_ofType fun t ht => ?_
            obtain ⟨Us, h2, h3⟩ := Option.bind_eq_some_iff.mp ht
            exact (fields_valid hv.2 h2 t (List.mem_of_getElem? h3)).2
          · trivial
        · split
          · rename_i hv
            simp only [Bool.and_eq_true] at hv
            exact hv.1.2
          · trivial
        · trivial
      · trivial

theorem fine_skolem {id : Telos.SkolemId} {cs : List Checked} (h : ∀ c ∈ cs, Fine c) : Fine (Checked.skolem id cs) := by
  have element : ∀ {t : TypeNode}, t.sequence.valid = true ∨ t.set.valid = true → t.valid = true := by
    rintro t (h | h) <;> simp only [TypeNode.valid, Bool.and_eq_true] at h <;> exact h.2
  unfold Checked.skolem
  split
  · split
    · refine fine_ofType fun t ht => ?_
      exact h (.universal _) (by simp) t (List.mem_of_getElem? ht)
    · trivial
  · split <;> first | rfl | trivial
  · split
    · rename_i ts h1
      have hts := fine_types h h1
      unfold Checked.skolemArgs
      split <;> first
        | exact ⟨rfl, rfl⟩
        | rfl
        | trivial
        | exact hts _ (.head _)
        | (split <;> first
            | exact ⟨rfl, rfl⟩
            | rfl
            | trivial
            | exact ⟨rfl, hts _ (.head _)⟩
            | exact element (.inr (hts _ (.head _)))
            | (have h2 := hts _ (.head _); simp only [TypeNode.valid, Bool.and_eq_true] at h2; exact h2.1.1.2))
    · trivial

theorem fine_constant (c : Telos.Const) : Fine (Checked.constant c) := by
  unfold Checked.constant
  split <;> first
    | rfl
    | trivial
    | (split <;> first
        | rfl
        | trivial
        | (rename_i hv; rw [Bool.and_eq_true] at hv; exact hv.1)
        | (rename_i hv; simp only [Fine, TypeNode.valid, decide_eq_true_eq]; exact hv.1))

theorem fine : ∀ n : Node, Fine n.checkType
  | .const c => by rw [Node.checkType]; exact fine_constant c
  | .var _ t => by rw [Node.checkType]; split <;> first | assumption | trivial
  | .boundVar _ t => by rw [Node.checkType]; split <;> first | assumption | trivial
  | .skolem id cs => by
    have : (Node.skolem id cs).checkType = .skolem id (cs.toList.map Node.checkType) := by simp [Node.checkType]
    rw [this]
    refine fine_skolem fun c hc => ?_
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hc
    exact fine n
  | .app op ⟨cs⟩ => by
    have hcs : ∀ c ∈ cs.map Node.checkType, Fine c := by
      intro c hc
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hc
      exact fine n
    rw [checkType_app]
    cases op with
    | kind k => exact fine_app hcs
    | indexed k is =>
      refine fine_ofType fun t ht => ?_
      obtain ⟨ts, h1, h2⟩ := Option.bind_eq_some_iff.mp ht
      exact indexed_valid (fine_types hcs h1) h2
    | node k f => exact fine_term (fine f) hcs
termination_by n => sizeOf n
decreasing_by
  · have := Array.sizeOf_lt_of_mem (Array.mem_def.mpr hn)
    simp only [Node.skolem.sizeOf_spec]
    omega
  · have := List.sizeOf_lt_of_mem hn
    simp only [Node.app.sizeOf_spec, Array.mk.sizeOf_spec]
    omega
  · simp only [Node.app.sizeOf_spec, Op.node.sizeOf_spec]
    omega

/-- **The type of a node is valid.** -/
theorem checked_valid {n : Node} {T : TypeNode} (h : n.checkedType = some T) : T.valid = true := (fine n).type h

/-! ## A type with a well-formed sort is valid -/

mutual

/-- What the sort of a type does not show: bit-vectors have a width, the rest of a tuple is a tuple, and no datatype has
a name that is kept for tuples. -/
def Proper : TypeNode → Prop
  | .bitVector w => 0 ≤ w
  | .array i e => Proper i ∧ Proper e
  | .sequence e | .set e => Proper e
  | .function a r => Proper a ∧ Proper r
  | .tuple a r => Proper a ∧ Proper r ∧ r.isTuple = true
  | .datatype s d => DtDecl.userName s = true ∧ ProperDecl d
  | .typeRef s => DtDecl.userName s = true
  | _ => True

def ProperDecl : DtDecl → Prop
  | .nil => True
  | .cons s d rest => DtDecl.userName s = true ∧ ProperDt d ∧ ProperDecl rest

def ProperDt : Dt → Prop
  | .null => True
  | .sum c rest => ProperCons c ∧ ProperDt rest

def ProperCons : DtCons → Prop
  | .unit => True
  | .cons T rest => Proper T ∧ ProperCons rest

end

theorem user_name {s : String} (h : __eo_to_smt_reserved_datatype_name (native_string_lit s) = false) : DtDecl.userName s = true := by
  cases hu : DtDecl.userName s with
  | true => rfl
  | false =>
    exfalso
    cases he : s.toList with
    | nil => simp [DtDecl.userName, String.front?_eq, he] at hu
    | cons c cs =>
      simp [DtDecl.userName, String.front?_eq, he] at hu
      subst hu
      change native_string_prefix_eq ['@'.toNat] _ = false at h
      simp [native_string_lit, he, native_string_prefix_eq] at h

mutual

/-- A valid type is a proper one. -/
theorem valid_proper : ∀ T : TypeNode, T.valid = true → Proper T
  | .boolean, _ | .integer, _ | .real, _ | .string, _ | .regExp, _ | .unitTuple, _ | .sort _, _ => trivial
  | .bitVector w, h => by simpa [TypeNode.valid, Proper] using h
  | .array i e, h => by
    simp only [TypeNode.valid, Bool.and_eq_true] at h
    exact ⟨valid_proper i h.1.1.2, valid_proper e h.2⟩
  | .sequence e, h | .set e, h => by
    simp only [TypeNode.valid, Bool.and_eq_true] at h
    exact valid_proper e h.2
  | .function a r, h => by
    simp only [TypeNode.valid, Bool.and_eq_true] at h
    exact ⟨valid_proper a h.1.2, valid_proper r h.2⟩
  | .tuple a r, h => by
    simp only [TypeNode.valid, Bool.and_eq_true] at h
    exact ⟨valid_proper a h.1.1.2, valid_proper r h.2, h.1.2⟩
  | .datatype s d, h => ⟨(TypeNode.valid_decl h).1, decl_proper d (TypeNode.valid_decl h).2.1⟩
  | .typeRef s, h => by contradiction

theorem decl_proper : ∀ (d : DtDecl) {full known : Std.HashSet String}, d.checkNames full = some known → ProperDecl d
  | .nil, _, _, _ => trivial
  | .cons s d rest, full, known, h => by
    rw [DtDecl.checkNames, DtDecl.checkCons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ks, h1, _, h2, -⟩ := h
    simp only [guard] at h2
    split at h2 <;> try contradiction
    rename_i h3
    simp only [Bool.and_eq_true] at h3
    exact ⟨h3.1.1.1, dt_proper d h3.1.2, decl_proper rest h1⟩

theorem dt_proper : ∀ (d : Dt) {full : Std.HashSet String}, d.checkFields full = true → ProperDt d
  | .null, _, _ => trivial
  | .sum c rest, _, h => by
    simp only [Dt.checkFields, Bool.and_eq_true] at h
    exact ⟨cons_proper c h.1, dt_proper rest h.2⟩

theorem cons_proper : ∀ (c : DtCons) {full : Std.HashSet String}, c.checkFields full = true → ProperCons c
  | .unit, _, _ => trivial
  | .cons T rest, _, h => by
    simp only [DtCons.checkFields, Bool.and_eq_true] at h
    refine ⟨?_, cons_proper rest h.2⟩
    by_cases hr : ∃ s, T = .typeRef s
    · obtain ⟨s, rfl⟩ := hr
      have := h.1
      simp only [Bool.and_eq_true] at this
      exact this.1
    · have h1 := h.1
      split at h1
      · exact (hr ⟨_, rfl⟩).elim
      · rw [Bool.and_eq_true] at h1
        exact valid_proper T h1.2

end

abbrev smtDecl (d : DtDecl) : SmtDatatypeDecl := __eo_to_smt_datatype_decl d.toEo
abbrev smtDt (d : Dt) : SmtDatatype := __eo_to_smt_datatype d.toEo
abbrev smtCons (c : DtCons) : SmtDatatypeCons := __eo_to_smt_datatype_cons c.toEo
abbrev smtType (T : TypeNode) : SmtType := __eo_to_smt_type T.toEo

/-- The datatypes of `D` are those that `names` has, and each has a value. -/
def Names (names : Std.HashSet String) (D : SmtDatatypeDecl) : Prop :=
  ∀ s, __smtx_dd_has_dt (native_string_lit s) D = names.contains s ∧
    __smtx_decl_inhabited (native_string_lit s) D = names.contains s

theorem none_wf : __smtx_type_wf_component .None ≠ true := by
  simp [__smtx_type_wf_component, __smtx_type_wf_rec, native_and]

theorem guard_wf {T U : SmtType} (h : __smtx_type_wf_component (__smtx_typeof_guard T U) = true) :
    __smtx_type_wf_component U = true := by
  unfold __smtx_typeof_guard at h
  cases ht : native_Teq T .None <;> simp only [ht, native_ite, ite_true, Bool.false_eq_true, ite_false] at h
  · exact h
  · exact absurd h none_wf

theorem component_split {T : SmtType} (h : __smtx_type_wf_component T = true) :
    __smtx_inhabited_type T = true ∧ __smtx_type_wf_rec T = true := by
  simpa only [__smtx_type_wf_component, native_and, Bool.and_eq_true] using h

theorem has_names : ∀ (d : DtDecl) (s : String), __smtx_dd_has_dt (native_string_lit s) (smtDecl d) = d.names.contains s
  | .nil, s => by simp [smtDecl, DtDecl.toEo, __smtx_dd_has_dt, DtDecl.names, DtDecl.collectNames]
  | .cons t d rest, s => by
    have he : (DtDecl.cons t d rest).names = rest.names.insert t := rfl
    rw [smtDecl, DtDecl.toEo, __eo_to_smt_datatype_decl, __smtx_dd_has_dt, he, Std.HashSet.contains_insert,
      show native_streq (native_string_lit s) (native_string_lit t) = (s == t) from TypeNode.streq s t, ← has_names rest s,
      show (t == s) = (s == t) from Bool.beq_comm]
    rfl

theorem tuple_shape (U T : SmtType) : __eo_to_smt_type_tuple U T = .None ∨ ∃ s D, __eo_to_smt_type_tuple U T = .Datatype s D := by
  unfold __eo_to_smt_type_tuple native_ite
  repeat' split
  all_goals simp

/-- A field that is a reference is one for Telos. -/
theorem smt_ref {T : TypeNode} {x : native_String} (h : smtType T = .TypeRef x) : ∃ s, T = .typeRef s := by
  cases T with
  | typeRef s => exact ⟨s, rfl⟩
  | _ =>
    exfalso
    simp only [smtType, TypeNode.toEo, __eo_to_smt_type, __smtx_typeof_guard, native_ite] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (rcases tuple_shape _ _ with hn | ⟨_, _, hn⟩ <;> (rw [hn] at h; contradiction))

theorem cons_wf_known {D D' : SmtDatatypeDecl} (hD : ∀ x, __smtx_dd_has_dt x D = __smtx_dd_has_dt x D') :
    ∀ c, __smtx_dt_cons_wf_rec D c = __smtx_dt_cons_wf_rec D' c
  | .unit => rfl
  | .cons V c => by
    by_cases hV : ∃ x, V = .TypeRef x
    · obtain ⟨x, rfl⟩ := hV
      rw [__smtx_dt_cons_wf_rec, __smtx_dt_cons_wf_rec, hD, cons_wf_known hD c]
    · have hV : ∀ x, V ≠ .TypeRef x := fun x hx => hV ⟨x, hx⟩
      rw [__smtx_dt_cons_wf_rec.eq_2 _ _ _ hV, __smtx_dt_cons_wf_rec.eq_2 _ _ _ hV, cons_wf_known hD c]

/-- The rest of a well-formed tuple is well-formed, and so is its first component. -/
theorem tuple_wf {U T : SmtType} (h : __smtx_type_wf_component (__eo_to_smt_type_tuple U T) = true) :
    __smtx_type_wf_component U = true ∧ __smtx_type_wf_component T = true := by
  unfold __eo_to_smt_type_tuple at h
  split at h
  · rename_i s s2 c
    simp only [native_ite] at h
    split at h
    · rename_i hc
      simp only [native_and, Bool.and_eq_true, native_streq, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, hU⟩ := hc
      refine ⟨hU, ?_⟩
      have hne : ∀ x, U ≠ .TypeRef x := by
        rintro x rfl
        simp [__smtx_type_wf_component, __smtx_type_wf_rec, native_and] at hU
      simp only [__smtx_type_wf_component, __smtx_type_wf_rec, __smtx_inhabited_type, __eo_to_smt_tuple_decl, __smtx_dd_has_dt,
        __smtx_decl_wf_rec, __smtx_decl_inhabited, __smtx_dt_wf_rec, __smtx_dt_inhabited, __smtx_dt_cons_wf_rec.eq_2 _ _ _ hne,
        __smtx_dt_cons_inhabited.eq_2 _ _ _ hne, native_and, native_or, native_not, native_ite, native_streq, decide_true,
        Bool.and_eq_true, Bool.or_false, ite_true, Bool.not_false, Bool.true_and, Bool.and_true] at h ⊢
      refine ⟨h.1.2, ?_, h.1.2⟩
      refine Eq.trans ?_ h.2.1.2
      exact cons_wf_known (by intro x; rfl) c
    · exact absurd h none_wf
  · exact absurd h none_wf

mutual

theorem component_valid : ∀ T : TypeNode, Proper T → __smtx_type_wf_component (smtType T) = true →
    T.componentKind = true ∧ T.valid = true
  | .boolean, _, _ | .integer, _, _ | .real, _, _ | .string, _, _ | .unitTuple, _, _ | .sort _, _, _ => ⟨rfl, rfl⟩
  | .regExp, _, h => absurd h (by
    simp [smtType, TypeNode.toEo, __smtx_type_wf_component, __smtx_type_wf_rec, native_and])
  | .bitVector w, hp, _ => ⟨rfl, by simpa [TypeNode.valid, Proper] using hp⟩
  | .array i e, hp, h => by
    rw [Proper] at hp
    simp only [smtType, TypeNode.toEo, __eo_to_smt_type] at h
    obtain ⟨h1, h2⟩ := component_split (guard_wf (guard_wf h))
    simp only [__smtx_type_wf_rec, native_and, Bool.and_eq_true] at h2
    obtain ⟨h3, h4⟩ := component_valid i hp.1 (by simp [__smtx_type_wf_component, native_and, h2])
    obtain ⟨h5, h6⟩ := component_valid e hp.2 (by simp [__smtx_type_wf_component, native_and, h2])
    exact ⟨rfl, by simp [TypeNode.valid, h3, h4, h5, h6]⟩
  | .sequence e, hp, h => by
    rw [Proper] at hp
    simp only [smtType, TypeNode.toEo, __eo_to_smt_type] at h
    obtain ⟨h1, h2⟩ := component_split (guard_wf h)
    simp only [__smtx_type_wf_rec, native_and, Bool.and_eq_true] at h2
    obtain ⟨h3, h4⟩ := component_valid e hp (by simp [__smtx_type_wf_component, native_and, h2])
    exact ⟨rfl, by simp [TypeNode.valid, h3, h4]⟩
  | .set e, hp, h => by
    rw [Proper] at hp
    simp only [smtType, TypeNode.toEo, __eo_to_smt_type] at h
    obtain ⟨h1, h2⟩ := component_split (guard_wf h)
    simp only [__smtx_type_wf_rec, native_and, Bool.and_eq_true] at h2
    obtain ⟨h3, h4⟩ := component_valid e hp (by simp [__smtx_type_wf_component, native_and, h2])
    exact ⟨rfl, by simp [TypeNode.valid, h3, h4]⟩
  | .function a r, _, h => by
    simp only [smtType, TypeNode.toEo, __eo_to_smt_type] at h
    have := (component_split (guard_wf (guard_wf h))).2
    contradiction
  | .typeRef s, _, h => by
    simp only [smtType, TypeNode.toEo, __eo_to_smt_type, native_ite] at h
    split at h
    · exact absurd h none_wf
    · simp [__smtx_type_wf_component, __smtx_type_wf_rec, native_and] at h
  | .tuple a r, hp, h => by
    rw [Proper] at hp
    simp only [smtType, TypeNode.toEo, __eo_to_smt_type] at h
    have h : __smtx_type_wf_component (__eo_to_smt_type_tuple (smtType a) (smtType r)) = true := by
      rw [native_ite] at h
      split at h
      · exact h
      · exact absurd h none_wf
    obtain ⟨h1, h2⟩ := tuple_wf h
    obtain ⟨h3, h4⟩ := component_valid a hp.1 h1
    obtain ⟨-, h5⟩ := component_valid r hp.2.1 h2
    exact ⟨rfl, by simp [TypeNode.valid, h3, h4, h5, hp.2.2]⟩
  | .datatype s d, hp, h => by
    rw [Proper] at hp
    simp only [smtType, TypeNode.toEo, __eo_to_smt_type, TypeNode.reserved hp.1, native_ite, Bool.false_eq_true, ite_false] at h
    obtain ⟨h1, h2⟩ := component_split h
    simp only [__smtx_type_wf_rec, native_and, Bool.and_eq_true] at h2
    obtain ⟨h3, h4⟩ := decl_valid d hp.2 (D := smtDecl d) (full := d.names) (has_names d) (fun _ _ => rfl) h2.2
    refine ⟨rfl, ?_⟩
    simp only [TypeNode.valid, DtDecl.checkedNames_eq, h3, Option.any_some, hp.1, Bool.true_and]
    exact (h4 s).1.symm.trans h2.1

theorem decl_valid : ∀ (d : DtDecl) {full : Std.HashSet String} {D : SmtDatatypeDecl}, ProperDecl d →
    (∀ s, __smtx_dd_has_dt (native_string_lit s) D = full.contains s) →
    (∀ s, __smtx_dd_has_dt (native_string_lit s) (smtDecl d) = true →
      __smtx_decl_inhabited (native_string_lit s) D = __smtx_decl_inhabited (native_string_lit s) (smtDecl d)) →
    __smtx_decl_wf_rec D (smtDecl d) = true → d.checkNames full = some d.names ∧ Names d.names (smtDecl d)
  | .nil, _, _, _, _, _, _ => by
    refine ⟨rfl, fun s => ?_⟩
    simp [smtDecl, DtDecl.toEo, __smtx_dd_has_dt, __smtx_decl_inhabited, DtDecl.names, DtDecl.collectNames]
  | .cons s d rest, full, D, hp, hn, hi, h => by
    rw [ProperDecl] at hp
    have hs : smtDecl (.cons s d rest) = .cons (native_string_lit s) (smtDt d) (smtDecl rest) := by
      rw [smtDecl, DtDecl.toEo, __eo_to_smt_datatype_decl]
    rw [hs] at h hi ⊢
    simp only [__smtx_decl_wf_rec, native_and, native_not, Bool.and_eq_true, Bool.not_eq_true', __smtx_inhabited_type] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have streq : ∀ t, native_streq (native_string_lit t) (native_string_lit s) = (t == s) := fun t => TypeNode.streq t s
    have hrest := decl_valid rest hp.2.2 hn (fun t ht => by
      have hne : (t == s) = false := by
        rw [Bool.eq_false_iff]
        intro he
        rw [eq_of_beq he, h4] at ht
        contradiction
      rw [hi t (by simp [__smtx_dd_has_dt, native_or, ht]), __smtx_decl_inhabited, streq, hne]
      rfl) h3
    obtain ⟨h5, h6⟩ := hrest
    obtain ⟨h7, h8⟩ := dt_valid d hp.2.1 hn h1
    have h9 : d.productive rest.names = true := by
      rw [← h8 h6, ← h2, hi s (by simp [__smtx_dd_has_dt, native_or, streq]), __smtx_decl_inhabited, streq]
      simp [native_ite]
    have hfresh : rest.names.contains s = false := (h6 s).1.symm.trans h4
    refine ⟨?_, fun t => ?_⟩
    · have he : (DtDecl.cons s d rest).names = rest.names.insert s := rfl
      have hm : s ∉ rest.names := by rw [← Std.HashSet.contains_iff_mem, hfresh]; simp
      rw [DtDecl.checkNames, DtDecl.checkCons, h5, he]
      simp [guard, hp.1, hm, h7, h9]
    · have he : (DtDecl.cons s d rest).names = rest.names.insert s := rfl
      rw [he, Std.HashSet.contains_insert, __smtx_dd_has_dt, __smtx_decl_inhabited, streq, h8 h6, h9, (h6 t).1, (h6 t).2,
        show (s == t) = (t == s) from Bool.beq_comm]
      cases t == s <;> simp [native_or, native_ite]

theorem dt_valid : ∀ (d : Dt) {full : Std.HashSet String} {D : SmtDatatypeDecl}, ProperDt d →
    (∀ s, __smtx_dd_has_dt (native_string_lit s) D = full.contains s) → __smtx_dt_wf_rec D (smtDt d) = true →
    d.checkFields full = true ∧ ∀ {known : Std.HashSet String} {D' : SmtDatatypeDecl}, Names known D' →
      __smtx_dt_inhabited (smtDt d) D' = d.productive known
  | .null, _, _, _, _, _ => by
    refine ⟨rfl, fun _ => ?_⟩
    simp [smtDt, Dt.toEo, __smtx_dt_inhabited, Dt.productive]
  | .sum c rest, full, D, hp, hn, h => by
    rw [ProperDt] at hp
    rw [smtDt, Dt.toEo, __eo_to_smt_datatype] at h ⊢
    simp only [__smtx_dt_wf_rec, native_and, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := cons_valid c hp.1 hn h.1
    obtain ⟨h3, h4⟩ := dt_valid rest hp.2 hn h.2
    refine ⟨by simp only [Dt.checkFields, h1, h3, Bool.and_self], fun hk => ?_⟩
    rw [__smtx_dt_inhabited, h2 hk, h4 hk]
    rfl

theorem cons_valid : ∀ (c : DtCons) {full : Std.HashSet String} {D : SmtDatatypeDecl}, ProperCons c →
    (∀ s, __smtx_dd_has_dt (native_string_lit s) D = full.contains s) → __smtx_dt_cons_wf_rec D (smtCons c) = true →
    c.checkFields full = true ∧ ∀ {known : Std.HashSet String} {D' : SmtDatatypeDecl}, Names known D' →
      __smtx_dt_cons_inhabited (smtCons c) D' = c.productive known
  | .unit, _, _, _, _, _ => by
    refine ⟨rfl, fun _ => ?_⟩
    simp [smtCons, DtCons.toEo, __smtx_dt_cons_inhabited, DtCons.productive]
  | .cons T rest, full, D, hp, hn, h => by
    rw [ProperCons] at hp
    rw [smtCons, DtCons.toEo, __eo_to_smt_datatype_cons] at h ⊢
    by_cases hr : ∃ s, T = .typeRef s
    · obtain ⟨s, rfl⟩ := hr
      have hu : DtDecl.userName s = true := by simpa only [Proper] using hp.1
      have he : __eo_to_smt_type (TypeNode.typeRef s).toEo = .TypeRef (native_string_lit s) := by
        simp [TypeNode.toEo, __eo_to_smt_type, TypeNode.reserved hu, native_ite]
      rw [he] at h ⊢
      simp only [__smtx_dt_cons_wf_rec, native_and, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := cons_valid rest hp.2 hn h.2
      refine ⟨by simp [DtCons.checkFields, hu, ← hn s, h.1, h1], fun hk => ?_⟩
      rw [__smtx_dt_cons_inhabited, (hk s).2, h2 hk]
      rfl
    · have hne : ∀ x, __eo_to_smt_type T.toEo ≠ .TypeRef x := fun x hx => hr (smt_ref hx)
      rw [__smtx_dt_cons_wf_rec.eq_2 _ _ _ hne] at h
      simp only [native_and, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := cons_valid rest hp.2 hn h.2
      obtain ⟨h3, h4⟩ := component_valid T hp.1 (by simp [__smtx_type_wf_component, native_and, h.1])
      refine ⟨?_, fun hk => ?_⟩
      · simp only [DtCons.checkFields, h1, Bool.and_true]
        split
        · exact (hr ⟨_, rfl⟩).elim
        · simp [h3, h4]
      · rw [__smtx_dt_cons_inhabited.eq_2 _ _ _ hne, h.1.1, h2 hk, DtCons.productive]
        split
        · exact (hr ⟨_, rfl⟩).elim
        · rfl

end

theorem component_of {T : TypeNode} (h : __smtx_type_wf (smtType T) = true) (hr : T ≠ .regExp) (hf : ∀ a r, T ≠ .function a r) :
    __smtx_type_wf_component (smtType T) = true := by
  unfold __smtx_type_wf at h
  split at h
  case h_3 => exact h
  all_goals
    rename_i hs
    exfalso
    cases T <;> try first | exact hr rfl | exact hf _ _ rfl
    all_goals
      simp only [smtType, TypeNode.toEo, __eo_to_smt_type, __smtx_typeof_guard, native_ite] at hs
      repeat' split at hs
      all_goals first
        | contradiction
        | (rcases tuple_shape _ _ with hn | ⟨_, _, hn⟩ <;> (rw [hn] at hs; contradiction))

/-- **Telos refuses no sort that Logos calls well-formed.** -/
theorem wf_valid : ∀ T : TypeNode, Proper T → __smtx_type_wf (smtType T) = true → T.valid = true
  | .regExp, _, _ => rfl
  | .function a r, hp, h => by
    rw [Proper] at hp
    simp only [smtType, TypeNode.toEo, __eo_to_smt_type, __smtx_typeof_guard, native_ite] at h
    split at h
    · exact absurd h (by simp [__smtx_type_wf, none_wf])
    · split at h
      · exact absurd h (by simp [__smtx_type_wf, none_wf])
      · simp only [__smtx_type_wf, native_and, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := component_valid a hp.1 h.1
        simp [TypeNode.valid, h1, h2, wf_valid r hp.2 h.2]
  | .boolean, _, _ | .integer, _, _ | .real, _, _ | .string, _, _ | .unitTuple, _, _ | .sort _, _, _ => rfl
  | .bitVector w, hp, _ => by simpa [TypeNode.valid, Proper] using hp
  | .array i e, hp, h => (component_valid _ hp (component_of h (by simp) (by simp))).2
  | .sequence e, hp, h => (component_valid _ hp (component_of h (by simp) (by simp))).2
  | .set e, hp, h => (component_valid _ hp (component_of h (by simp) (by simp))).2
  | .tuple a r, hp, h => (component_valid _ hp (component_of h (by simp) (by simp))).2
  | .datatype s d, hp, h => (component_valid _ hp (component_of h (by simp) (by simp))).2
  | .typeRef s, hp, h => (component_valid _ hp (component_of h (by simp) (by simp))).2

end Noesis.TelosTypes
