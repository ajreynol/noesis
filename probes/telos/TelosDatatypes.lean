import TelosTyping
import TelosTuples
import DatatypeSyntax
import TelosProofs.Core.Node.CheckedDatatype

/-!
# Constructors, selectors, testers and updaters

Telos's node for one of these applied to arguments has the term that
Noesis builds, if the node has a type. The arguments then have the sorts of the fields, so Noesis
casts none of them.
-/

namespace Noesis.TelosDatatypes

set_option autoImplicit false

open Smtm SmtEval Eo
open Telos (Node Op Kind TypeNode DtDecl)
open LogosTheories (Read build Builder Builds datatypeTerm fieldSorts)
open DatatypeSyntax (castAll_self datatype_builds)
open TelosState TelosNodes TelosTyping TelosFunctions

attribute [local instance] TelosTheories.style

/-- The application of the constructor or selector `c`. -/
def part (k : Kind) (c : Telos.Const) (cs : List Node) : Node := .app (.node k (.const c)) cs.toArray

theorem part_type {k : Kind} {c : Telos.Const} {cs : List Node} {T : TypeNode} (hk : k ≠ .APPLY_UF)
    (h : (part k c cs).checkedType = some T) :
    ∃ ts, cs.mapM Node.checkedType = some ts ∧ (Node.Checked.datatypeApp k c ts).type? = some T := by
  have hm : (cs.map Node.checkType).mapM Node.Checked.type? = cs.mapM Node.checkedType := by
    rw [List.mapM_map]; rfl
  rw [part, Node.checkedType, checkType_app] at h
  dsimp only at h
  unfold Node.Checked.termApp at h
  rw [hm] at h
  cases ht : cs.mapM Node.checkedType with
  | none => rw [ht] at h; contradiction
  | some ts =>
    rw [ht] at h
    refine ⟨ts, rfl, ?_⟩
    dsimp only at h
    rwa [ite_eq_right (by simpa using hk)] at h

theorem part_typed {k : Kind} {c : Telos.Const} {cs : List Node} {n : Node} (hk : k ≠ .APPLY_UF)
    (hn : some (part k c cs) = some n) (h : Typed n) : ∀ c ∈ cs, Typed c := by
  obtain rfl := Option.some.inj hn
  obtain ⟨T, h⟩ := h
  obtain ⟨ts, h1, -⟩ := part_type hk h
  exact mapM_typed h1

theorem types_eq {cs : List Node} {Ts ts : List TypeNode} (h : List.Forall₂ Arg cs Ts)
    (ht : cs.mapM Node.checkedType = some ts) : ts = Ts := by
  have := types_mapM (h.imp fun _ _ h => h.type)
  exact Option.some.inj (ht.symm.trans this)

variable {s : String} {d : DtDecl}

/-- The sort of the datatype. -/
theorem datatype_asTy : (TypeNode.datatype s d).asTy =
    .Datatype (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo) := by
  rw [TypeNode.asTy]

theorem arguments_fields (T : SmtType) (hT : ∀ A B, T ≠ .DtcAppType A B) : ∀ xs : List TypeNode,
    fieldSorts.arguments (xs.foldr (fun t r => .DtcAppType t.asTy r) T) = xs.map TypeNode.asTy
  | [] => by
    rw [List.foldr_nil]
    cases T <;> first | rfl | exact absurd rfl (hT _ _)
  | x :: xs => by rw [List.foldr_cons, fieldSorts.arguments, arguments_fields T hT xs]; rfl

/-- The sorts of the fields are the same for both. -/
theorem fields_ok {i : Nat} {xs : List TypeNode} (hv : (TypeNode.datatype s d).valid = true)
    (h : (TypeNode.datatype s d).dtFields? i = some xs) :
    fieldSorts (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo) i = xs.map TypeNode.asTy := by
  unfold fieldSorts
  rw [Telos.Node.dt_constructor_type hv h]
  exact arguments_fields _ (by simp) xs

theorem constructor_smt : ∀ (cs : List Node) (f : Term) (t : SmtTerm), Node.UHead f → __eo_to_smt f = t →
    __eo_to_smt ((cs.map Node.toEo).foldl .Apply f) = (Terms cs).foldl .Apply t
  | [], _, _, _, h => h
  | c :: cs, f, t, hf, h => by
    rw [List.map_cons, List.foldl_cons, constructor_smt cs _ _ (.app _ hf) rfl, Node.toSmt_apply_uhead hf, h]
    rfl

theorem not_numeral (x : native_String) (D : SmtDatatypeDecl) (i : Nat) (ts : List SmtTerm) (j : Int) :
    ts.foldl SmtTerm.Apply (SmtTerm.DtCons x D i) ≠ SmtTerm.Numeral j := by
  have : ∀ (ts : List SmtTerm) (u : SmtTerm), u ≠ .Numeral j → ts.foldl .Apply u ≠ .Numeral j := by
    intro ts
    induction ts with
    | nil => exact fun u h => h
    | cons a ts ih => exact fun u h => ih _ (by simp)
  exact this ts _ (by simp)

theorem right_constructor (i : Nat) : Right (datatypeTerm (TypeNode.datatype s d).asTy (.constructor i))
    (fun cs => some (part .APPLY_CONSTRUCTOR (.dtCons (.datatype s d) i) cs)) := by
  intro cs Ts n T t ha hn hT ht
  obtain rfl := Option.some.inj hn
  obtain ⟨ts, h1, h2⟩ := part_type (by decide) hT
  obtain rfl := types_eq ha h1
  unfold Node.Checked.datatypeApp at h2
  dsimp only at h2
  split at h2 <;> try contradiction
  rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hu := (TypeNode.valid_decl hc.1).1
  rw [datatype_asTy] at ht
  simp only [datatypeTerm, fields_ok hc.1 hc.2] at ht
  split at ht <;> try contradiction
  rename_i hl
  obtain rfl := Option.some.inj ht
  rw [Sorts, castAll_self hl]
  refine ⟨?_, fun i hi => absurd hi (not_numeral _ _ _ _ _)⟩
  rw [part, toSmt_app]
  have : (Op.node .APPLY_CONSTRUCTOR (.const (.dtCons (.datatype s d) i))).eoShape =
      .spine (.DtCons (native_string_lit s) d.toEo i) (.atLeast 0) := by
    simp [Op.eoShape, Telos.nodeEoShape, Node.toEo, Telos.Const.toEo]
  rw [this, Telos.AppShape.toEo]
  simp only [Telos.Arity.accepts, Nat.zero_le, decide_true, ite_true]
  refine constructor_smt cs _ _ (.dtcons _ _ _) ?_
  change native_ite (__eo_to_smt_reserved_datatype_name _) _ _ = _
  rw [TypeNode.reserved hu]
  rfl

/-- A selector or a tester, which take one argument. -/
theorem one_type {k : Kind} {c : Telos.Const} {t : TypeNode} {ts : List TypeNode} {T : TypeNode}
    (hk : (k = .APPLY_SELECTOR ∧ ∃ i j, c = .dtSel t i j) ∨ k = .APPLY_TESTER ∧ ∃ i, c = .dtCons t i)
    (h : (Node.Checked.datatypeApp k c ts).type? = some T) : ts = [t] ∧ t.valid = true := by
  rcases hk with ⟨rfl, i, j, rfl⟩ | ⟨rfl, i, rfl⟩ <;>
  · unfold Node.Checked.datatypeApp at h
    split at h <;> try contradiction
    rename_i h1
    split at h <;> try contradiction
    rename_i h2
    simp only [Telos.Const.dtSel.injEq, Telos.Const.dtCons.injEq] at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    grind

theorem right_one {k : Kind} {c : Telos.Const} {f : SmtTerm}
    (hk : (k = .APPLY_SELECTOR ∧ ∃ i j, c = .dtSel (.datatype s d) i j) ∨
      k = .APPLY_TESTER ∧ ∃ i, c = .dtCons (.datatype s d) i)
    (hf : DtDecl.userName s = true → ∀ a : Node, (part k c [a]).toSmt = .Apply f a.toSmt) :
    Right (LogosTheories.ofSortTerm (TypeNode.datatype s d).asTy (.Apply f)) (fun cs => some (part k c cs)) := by
  intro cs Ts n T t ha hn hT ht
  obtain rfl := Option.some.inj hn
  obtain ⟨ts, h1, h2⟩ := part_type (by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide) hT
  obtain rfl := types_eq ha h1
  obtain ⟨rfl, hv⟩ := one_type hk h2
  obtain _ | ⟨-, h4⟩ := ha
  cases h4
  simp only [LogosTheories.ofSortTerm, Sorts, Terms, List.map_cons, List.map_nil, ite_true] at ht
  obtain rfl := Option.some.inj ht
  exact ⟨hf (TypeNode.valid_decl hv).1 _, by simp⟩

theorem right_selector (i j : Nat) : Right (datatypeTerm (TypeNode.datatype s d).asTy (.selector i j))
    (fun cs => some (part .APPLY_SELECTOR (.dtSel (.datatype s d) i j) cs)) := by
  have h : datatypeTerm (TypeNode.datatype s d).asTy (.selector i j) = LogosTheories.ofSortTerm (TypeNode.datatype s d).asTy
      (.Apply (.DtSel (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo) i j)) := by rw [datatype_asTy]; rfl
  rw [h]
  refine @right_one s d _ _ _ (.inl ⟨rfl, i, j, rfl⟩) fun hu a => ?_
  · rw [part, toSmt_app]
    have : (Op.node .APPLY_SELECTOR (.const (.dtSel (.datatype s d) i j))).eoShape =
        .spine (.DtSel (native_string_lit s) d.toEo i j) (.exactly 1) := by
      simp [Op.eoShape, Telos.nodeEoShape, Node.toEo, Telos.Const.toEo]
    rw [this, Telos.AppShape.toEo]
    simp only [Telos.Arity.accepts, List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.zero_add,
      List.foldl_cons, List.foldl_nil]
    change SmtTerm.Apply (native_ite (__eo_to_smt_reserved_datatype_name _) _ _) _ = _
    rw [TypeNode.reserved hu]
    rfl

theorem right_tester (i : Nat) : Right (datatypeTerm (TypeNode.datatype s d).asTy (.tester i))
    (fun cs => some (part .APPLY_TESTER (.dtCons (.datatype s d) i) cs)) := by
  have h : datatypeTerm (TypeNode.datatype s d).asTy (.tester i) = LogosTheories.ofSortTerm (TypeNode.datatype s d).asTy
      (.Apply (.DtTester (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo) i)) := by rw [datatype_asTy]; rfl
  rw [h]
  refine @right_one s d _ _ _ (.inr ⟨rfl, i, rfl⟩) fun hu a => ?_
  · rw [part, toSmt_app]
    have : (Op.node .APPLY_TESTER (.const (.dtCons (.datatype s d) i))).eoShape =
        .spine (.UOp1 .is (.DtCons (native_string_lit s) d.toEo i)) (.exactly 1) := by
      simp [Op.eoShape, Telos.nodeEoShape, Node.toEo, Telos.Const.toEo]
    rw [this, Telos.AppShape.toEo]
    simp only [Telos.Arity.accepts, List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.zero_add,
      List.foldl_cons, List.foldl_nil]
    change SmtTerm.Apply (__eo_to_smt_tester (native_ite (__eo_to_smt_reserved_datatype_name _) _ _)) _ = _
    rw [TypeNode.reserved hu]
    rfl

theorem update_type {t : TypeNode} {i j : Nat} {ts : List TypeNode} {T : TypeNode}
    (h : (Node.Checked.datatypeApp .APPLY_UPDATER (.dtSel t i j) ts).type? = some T) :
    ∃ v, ts = [t, v] ∧ t.valid = true := by
  unfold Node.Checked.datatypeApp at h
  split at h <;> try contradiction
  rename_i h1
  split at h <;> try contradiction
  rename_i h2
  simp only [Telos.Const.dtSel.injEq] at h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨⟨rfl, h3⟩, -⟩ := h2
  obtain ⟨rfl, -⟩ := h1
  exact ⟨_, rfl, h3⟩

theorem right_updater (i j : Nat) : Right (datatypeTerm (TypeNode.datatype s d).asTy (.updater i j))
    (fun cs => some (part .APPLY_UPDATER (.dtSel (.datatype s d) i j) cs)) := by
  intro cs Ts n T t ha hn hT ht
  obtain rfl := Option.some.inj hn
  obtain ⟨ts, h1, h2⟩ := part_type (by decide) hT
  obtain rfl := types_eq ha h1
  obtain ⟨v, rfl, hv⟩ := update_type h2
  obtain _ | ⟨-, _ | ⟨-, h5⟩⟩ := ha
  cases h5
  rename_i a b
  have hu := (TypeNode.valid_decl hv).1
  rw [datatype_asTy] at ht
  simp only [datatypeTerm, LogosTheories.updateTerm, Sorts, Terms, List.map_cons, List.map_nil] at ht
  split at ht <;> try contradiction
  rename_i hc
  obtain rfl := Option.some.inj ht
  refine ⟨?_, by simp⟩
  rw [part, toSmt_app]
  have : (Op.node .APPLY_UPDATER (.const (.dtSel (.datatype s d) i j))).eoShape =
      .spine (.UOp1 .update (.DtSel (native_string_lit s) d.toEo i j)) (.exactly 2) := by
    simp [Op.eoShape, Telos.nodeEoShape, Node.toEo, Telos.Const.toEo]
  rw [this, Telos.AppShape.toEo]
  simp only [Telos.Arity.accepts, List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.zero_add,
    List.foldl_cons, List.foldl_nil]
  change __eo_to_smt_updater (native_ite (__eo_to_smt_reserved_datatype_name _) _ _) _ _ = _
  rw [TypeNode.reserved hu]
  exact TelosTuples.updater_smt _ _ (List.getElem?_eq_some_iff.mp hc.2).1

/-! ## What Noesis reads -/

variable {cs : List Node} {rs : List Read} {k : Nat} {r : Read}

theorem constructor_shows {i : Nat} (hcs : List.Forall₂ Shows cs rs)
    (hr : build (datatypeTerm (TypeNode.datatype s d).asTy (.constructor i)) rs k = some r) :
    Shows (part .APPLY_CONSTRUCTOR (.dtCons (.datatype s d) i) cs) r :=
  build_shows (datatype_builds _ _) (right_constructor i) (part_typed (by decide)) hcs rfl hr

theorem selector_shows {i j : Nat} (hcs : List.Forall₂ Shows cs rs)
    (hr : build (datatypeTerm (TypeNode.datatype s d).asTy (.selector i j)) rs k = some r) :
    Shows (part .APPLY_SELECTOR (.dtSel (.datatype s d) i j) cs) r :=
  build_shows (datatype_builds _ _) (right_selector i j) (part_typed (by decide)) hcs rfl hr

theorem tester_shows {i : Nat} (hcs : List.Forall₂ Shows cs rs)
    (hr : build (datatypeTerm (TypeNode.datatype s d).asTy (.tester i)) rs k = some r) :
    Shows (part .APPLY_TESTER (.dtCons (.datatype s d) i) cs) r :=
  build_shows (datatype_builds _ _) (right_tester i) (part_typed (by decide)) hcs rfl hr

theorem updater_shows {i j : Nat} (hcs : List.Forall₂ Shows cs rs)
    (hr : build (datatypeTerm (TypeNode.datatype s d).asTy (.updater i j)) rs k = some r) :
    Shows (part .APPLY_UPDATER (.dtSel (.datatype s d) i j) cs) r :=
  build_shows (datatype_builds _ _) (right_updater i j) (part_typed (by decide)) hcs rfl hr

/-! ## Datatypes with parameters

Noesis finds the instance from the sorts of the arguments. If Telos's node has a type, then the instance in it
is one that the arguments fit, so it is the one that Noesis finds. -/

theorem instance_term {Ts Us : List SmtType} {ts : List SmtTerm} {T : SmtType} {op : SmtLib.DatatypeOp} {t : SmtTerm}
    (hT : T ∈ Ts) (hu : LogosTheories.usable op Us T = true) (h : LogosTheories.instanceTerm Ts op Us ts = some t) :
    datatypeTerm T op Us ts = some t := by
  unfold LogosTheories.instanceTerm at h
  split at h
  · rename_i T' he
    have : T ∈ [T'] := he ▸ List.mem_filter.mpr ⟨hT, hu⟩
    obtain rfl := List.mem_singleton.mp this
    exact h
  · contradiction

variable {Ts : List SmtType}

theorem right_constructors (hT : (TypeNode.datatype s d).asTy ∈ Ts) (i : Nat) : Right (LogosTheories.instanceTerm Ts (.constructor i))
    (fun cs => some (part .APPLY_CONSTRUCTOR (.dtCons (.datatype s d) i) cs)) := by
  intro cs Us n T t ha hn hn' ht
  refine right_constructor i ha hn hn' (instance_term hT ?_ ht)
  obtain rfl := Option.some.inj hn
  obtain ⟨ts, h1, h2⟩ := part_type (by decide) hn'
  obtain rfl := types_eq ha h1
  unfold Node.Checked.datatypeApp at h2
  dsimp only at h2
  split at h2 <;> try contradiction
  rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rw [datatype_asTy]
  simp only [LogosTheories.usable, fields_ok hc.1 hc.2, Sorts, decide_true]

theorem right_selectors (hT : (TypeNode.datatype s d).asTy ∈ Ts) (i j : Nat) : Right (LogosTheories.instanceTerm Ts (.selector i j))
    (fun cs => some (part .APPLY_SELECTOR (.dtSel (.datatype s d) i j) cs)) := by
  intro cs Us n T t ha hn hn' ht
  refine right_selector i j ha hn hn' (instance_term hT ?_ ht)
  obtain rfl := Option.some.inj hn
  obtain ⟨ts, h1, h2⟩ := part_type (by decide) hn'
  obtain rfl := types_eq ha h1
  obtain ⟨rfl, -⟩ := one_type (.inl ⟨rfl, i, j, rfl⟩) h2
  simp [LogosTheories.usable, Sorts]

theorem right_testers (hT : (TypeNode.datatype s d).asTy ∈ Ts) (i : Nat) : Right (LogosTheories.instanceTerm Ts (.tester i))
    (fun cs => some (part .APPLY_TESTER (.dtCons (.datatype s d) i) cs)) := by
  intro cs Us n T t ha hn hn' ht
  refine right_tester i ha hn hn' (instance_term hT ?_ ht)
  obtain rfl := Option.some.inj hn
  obtain ⟨ts, h1, h2⟩ := part_type (by decide) hn'
  obtain rfl := types_eq ha h1
  obtain ⟨rfl, -⟩ := one_type (.inr ⟨rfl, i, rfl⟩) h2
  simp [LogosTheories.usable, Sorts]

theorem right_updaters (hT : (TypeNode.datatype s d).asTy ∈ Ts) (i j : Nat) : Right (LogosTheories.instanceTerm Ts (.updater i j))
    (fun cs => some (part .APPLY_UPDATER (.dtSel (.datatype s d) i j) cs)) := by
  intro cs Us n T t ha hn hn' ht
  refine right_updater i j ha hn hn' (instance_term hT ?_ ht)
  obtain rfl := Option.some.inj hn
  obtain ⟨ts, h1, h2⟩ := part_type (by decide) hn'
  obtain rfl := types_eq ha h1
  obtain ⟨v, rfl, -⟩ := update_type h2
  simp [LogosTheories.usable, Sorts]

theorem instance_builds (Ts : List SmtType) (op : SmtLib.DatatypeOp) (M : SmtModel) :
    ∃ m, LogosTheories.Builds M m (LogosTheories.instanceTerm Ts op) :=
  ⟨_, LogosTheories.instance_agrees M Ts op⟩

theorem constructors_show {i : Nat} (hT : (TypeNode.datatype s d).asTy ∈ Ts) (hcs : List.Forall₂ Shows cs rs)
    (hr : build (LogosTheories.instanceTerm Ts (.constructor i)) rs k = some r) :
    Shows (part .APPLY_CONSTRUCTOR (.dtCons (.datatype s d) i) cs) r :=
  build_shows (instance_builds _ _) (right_constructors hT i) (part_typed (by decide)) hcs rfl hr

theorem selectors_show {i j : Nat} (hT : (TypeNode.datatype s d).asTy ∈ Ts) (hcs : List.Forall₂ Shows cs rs)
    (hr : build (LogosTheories.instanceTerm Ts (.selector i j)) rs k = some r) :
    Shows (part .APPLY_SELECTOR (.dtSel (.datatype s d) i j) cs) r :=
  build_shows (instance_builds _ _) (right_selectors hT i j) (part_typed (by decide)) hcs rfl hr

theorem testers_show {i : Nat} (hT : (TypeNode.datatype s d).asTy ∈ Ts) (hcs : List.Forall₂ Shows cs rs)
    (hr : build (LogosTheories.instanceTerm Ts (.tester i)) rs k = some r) :
    Shows (part .APPLY_TESTER (.dtCons (.datatype s d) i) cs) r :=
  build_shows (instance_builds _ _) (right_testers hT i) (part_typed (by decide)) hcs rfl hr

theorem updaters_show {i j : Nat} (hT : (TypeNode.datatype s d).asTy ∈ Ts) (hcs : List.Forall₂ Shows cs rs)
    (hr : build (LogosTheories.instanceTerm Ts (.updater i j)) rs k = some r) :
    Shows (part .APPLY_UPDATER (.dtSel (.datatype s d) i j) cs) r :=
  build_shows (instance_builds _ _) (right_updaters hT i j) (part_typed (by decide)) hcs rfl hr

end Noesis.TelosDatatypes
