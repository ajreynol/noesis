import TelosAtoms
import TelosBinds

/-!
# Constructors and selectors with the name of an operator

A datatype may have a constructor `set.insert`. As for a function (`TelosClashes`), Telos has a second reading, that of
the operator, and takes the first one that has a type. We show that the constructor's node has a type if the arguments
do and Noesis reads it. The exception is a field of the sort `Real`: Noesis casts an integer there, and Telos does not.
-/

namespace Noesis.TelosConstructors

set_option autoImplicit false

open Smtm SmtEval Eo
open LogosTheories (Read Item build datatypeTerm fieldSorts castAll castTerm sample sortsOf)
open Telos (Node Op Kind TypeNode DtDecl)
open Telos.Frontend.Elab (Entry isReading)
open TelosState TelosNodes TelosTyping TelosFunctions TelosClashes TelosDatatypes TelosTypes TelosNames TelosAtoms

attribute [local instance] TelosTheories.style

variable {W : Whole}

/-! ## The sorts of the arguments -/

theorem foldl_none : ∀ Ts : List SmtType, Ts.foldl __smtx_typeof_apply .None = .None
  | [] => rfl
  | _ :: Ts => foldl_none Ts

/-- A constructor that is applied to as many arguments as it has fields gets those sorts. -/
theorem apply_sorts {R : SmtType} : ∀ {xs : List TypeNode} {Ts : List SmtType}, Ts.length = xs.length →
    Ts.foldl __smtx_typeof_apply (xs.foldr (fun t r => .DtcAppType t.asTy r) R) ≠ .None → Ts = xs.map TypeNode.asTy
  | [], [], _, _ => rfl
  | x :: xs, T :: Ts, hl, h => by
    rw [List.foldr_cons, List.foldl_cons] at h
    by_cases hx : x.asTy = T
    · subst hx
      have : ∀ r, __smtx_typeof_apply (.DtcAppType x.asTy r) x.asTy = r := by
        intro r
        simp [__smtx_typeof_apply, __smtx_typeof_guard, native_ite, native_Teq, TypeNode.asTy_ne]
      rw [this] at h
      rw [List.map_cons, ← apply_sorts (by simpa using hl) h]
    · have : ∀ r, __smtx_typeof_apply (.DtcAppType x.asTy r) T = .None := by
        intro r
        simp [__smtx_typeof_apply, __smtx_typeof_guard, native_ite, native_Teq, hx]
      rw [this, foldl_none] at h
      exact absurd rfl h

theorem typeof_foldl : ∀ (ts : List SmtTerm) (f : SmtTerm), (∀ s D i j, f ≠ .DtSel s D i j) → (∀ s D i, f ≠ .DtTester s D i) →
    __smtx_typeof (ts.foldl .Apply f) = (ts.map __smtx_typeof).foldl __smtx_typeof_apply (__smtx_typeof f)
  | [], _, _, _ => rfl
  | t :: ts, f, h1, h2 => by
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, typeof_foldl ts _ (by simp) (by simp)]
    congr 1
    rw [__smtx_typeof]
    · exact h1
    · exact h2

theorem castAll_same : ∀ {Fs Ts : List SmtType} {ts : List SmtTerm}, (∀ F ∈ Fs, F ≠ .Real) → Ts.length = Fs.length →
    ts.length = Fs.length → castAll Fs Ts ts = ts
  | [], [], [], _, _, _ => rfl
  | F :: Fs, T :: Ts, t :: ts, h, h1, h2 => by
    rw [castAll, castAll_same (fun G hG => h G (by simp [hG])) (by simpa using h1) (by simpa using h2), castTerm,
      ite_eq_right (h F (by simp))]

variable {T : TypeNode} {i : Nat} {xs : List TypeNode}

/-- Noesis reads a constructor only with arguments of the sorts of its fields, if none is `Real`. -/
theorem constructor_sorts (hv : T.valid = true) (hx : T.dtFields? i = some xs) (hr : ∀ x ∈ xs, x ≠ .real) {rs : List Read} {k : Nat}
    {r : Read} (h : build (datatypeTerm T.asTy (.constructor i)) rs k = some r) :
    rs.map (·.sort) = xs.map TypeNode.asTy := by
  cases T <;> try contradiction
  rename_i s d
  simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  split at h <;> try contradiction
  rename_i hs
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, h⟩ := h
  split at h <;> try contradiction
  rename_i ht
  rw [datatype_asTy] at hu
  simp only [datatypeTerm, fields_ok hv hx] at hu
  split at hu <;> try contradiction
  rename_i hl
  obtain rfl := Option.some.inj hu
  simp only [List.length_map] at hl
  rw [castAll_same (by
      intro F hF
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hF
      exact fun h => hr x hx (asTy_real.mp h)) (by simpa using hl) (by simpa using hl),
    typeof_foldl _ _ (by simp) (by simp)] at ht
  have hs' : (((rs.map (·.sort)).map sample).map __smtx_typeof) = rs.map (·.sort) := hs
  rw [hs', __smtx_typeof] at ht
  refine apply_sorts (R := .Datatype (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo)) (by simpa using hl) fun hn => ht ?_
  rw [Telos.Node.dt_constructor_type hv hx]
  unfold __smtx_typeof_guard_wf native_ite
  split
  · exact hn
  · exact foldl_none _

/-- Arguments with types that have the sorts of the fields have their types. -/
theorem argument_types {cs : List Node} {rs : List Read} (hcs : List.Forall₂ Shows cs rs) (ht : ∀ c ∈ cs, Typed c)
    {Us : List TypeNode} (hU : ∀ U ∈ Us, U.valid = true) (h : rs.map (·.sort) = Us.map TypeNode.asTy) :
    cs.mapM Node.checkedType = some Us := by
  induction hcs generalizing Us with
  | nil =>
    cases Us with
    | nil => rfl
    | cons => simp at h
  | @cons c r cs rs h1 _ ih =>
    cases Us with
    | nil => simp at h
    | cons U Us =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨V, hV⟩ := ht c (by simp)
      obtain rfl := asTy_inj (checked_valid hV) (hU U (by simp)) ((h1 V hV).2.trans h.1)
      rw [List.mapM_cons, hV, ih (fun d hd => ht d (by simp [hd])) (fun W hW => hU W (by simp [hW])) h.2]
      rfl

theorem part_checked {k : Kind} {c : Telos.Const} {cs : List Node} {ts : List TypeNode} (hk : k ≠ .APPLY_UF)
    (h : cs.mapM Node.checkedType = some ts) :
    (part k c cs).checkedType = (Node.Checked.datatypeApp k c ts).type? := by
  have hm : (cs.map Node.checkType).mapM Node.Checked.type? = cs.mapM Node.checkedType := by
    rw [List.mapM_map]; rfl
  rw [part, Node.checkedType, checkType_app]
  dsimp only
  unfold Node.Checked.termApp
  rw [hm, h]
  dsimp only
  rw [ite_eq_right (by simpa using hk)]

theorem reading_of {n : Node} {T : TypeNode} (h : n.checkedType = some T) (hT : T.componentKind = true) : isReading n = true := by
  unfold isReading
  rw [h]
  cases T <;> first | rfl | contradiction

/-! ## The two kinds of symbols -/

theorem ready_constructor (hv : T.valid = true) (hx : T.dtFields? i = some xs) (hr : ∀ x ∈ xs, x ≠ .real) (n : Nat) :
    Ready W n (.cons T i (.const (.dtCons T i))) (LogosTheories.namedItem (datatypeTerm T.asTy) n i) := by
  intro E name vs cs rs r _ _ hcs ht h
  refine (yields_part (.constructor T i) name cs true).mono fun _ hm => hm ▸ ?_
  simp only [LogosTheories.namedItem, LogosTheories.Item.applyTo] at h
  split at h <;> try contradiction
  have h1 := argument_types hcs ht (fun U hU => (fields_valid hv hx U hU).2) (constructor_sorts hv hx hr h)
  have h2 : (part .APPLY_CONSTRUCTOR (.dtCons T i) cs).checkedType = some T := by
    rw [part_checked (by decide) h1]
    cases T <;> try contradiction
    unfold Node.Checked.datatypeApp
    dsimp only
    rw [ite_eq_left (by simp [hv, hx])]
    rfl
  refine reading_of h2 ?_
  cases T <;> first | rfl | contradiction

theorem ready_selector (hv : T.valid = true) (hx : T.dtFields? i = some xs) {j : Nat} (hj : j < xs.length) :
    Ready W 1 (.sel T i j (.const (.dtSel T i j))) (LogosTheories.operatorItem (datatypeTerm T.asTy) 1 (.selector i j)) := by
  intro E name vs cs rs r _ _ hcs ht h
  refine (yields_part (.selector T i j) name cs true).mono fun _ hm => hm ▸ ?_
  simp only [LogosTheories.operatorItem, LogosTheories.Item.applyTo] at h
  split at h <;> try contradiction
  rename_i hl
  have hs : rs.map (·.sort) = [T].map TypeNode.asTy := by
    simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, -⟩ := h
    cases T <;> try contradiction
    rw [datatype_asTy] at hu
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    simp only [datatypeTerm, List.map_cons, List.map_nil, LogosTheories.ofSortTerm] at hu
    split at hu <;> try contradiction
    rename_i ha
    simp only [List.map_cons, List.map_nil, ha, datatype_asTy]
  have h1 := argument_types hcs ht (Us := [T]) (by simpa using hv) hs
  have h2 : (part .APPLY_SELECTOR (.dtSel T i j) cs).checkedType = some xs[j] := by
    rw [part_checked (by decide) h1]
    cases T <;> try contradiction
    unfold Node.Checked.datatypeApp
    dsimp only
    rw [ite_eq_left (by simp [hv]), hx]
    simp [Node.Checked.ofType, Node.Checked.type?, List.getElem?_eq_getElem hj]
  exact reading_of h2 (fields_valid hv hx _ (List.getElem_mem hj)).1

theorem named_size {g : SmtLib.DatatypeOp → LogosTheories.Builder} {n : Nat} {vs : List LogosTheories.Variable} {rs : List Read} {r : Read}
    (h : (LogosTheories.namedItem g n i).applyTo vs rs = some r) : rs.length = n := by
  simp only [LogosTheories.namedItem, LogosTheories.Item.applyTo] at h
  split at h <;> first | assumption | contradiction

theorem operator_size {g : SmtLib.DatatypeOp → LogosTheories.Builder} {n : Nat} {o : SmtLib.DatatypeOp} {vs : List LogosTheories.Variable}
    {rs : List Read} {r : Read} (h : (LogosTheories.operatorItem g n o).applyTo vs rs = some r) : rs.length = n := by
  simp only [LogosTheories.operatorItem, LogosTheories.Item.applyTo] at h
  split at h <;> first | assumption | contradiction

/-! ## The fields of a datatype of a block -/

open Telos.Frontend.Elab (mkDt)

theorem mkDt_toList (Fss : List (List TypeNode)) : (mkDt Fss).toList.map Telos.DtCons.toList = Fss := by
  have cons : ∀ Fs : List TypeNode, (Fs.foldr Telos.DtCons.cons .unit).toList = Fs := by
    intro Fs
    induction Fs with
    | nil => rfl
    | cons F Fs ih => rw [List.foldr_cons, Telos.DtCons.toList, ih]
  induction Fss with
  | nil => rfl
  | cons Fs Fss ih =>
    change (Telos.Dt.toList (.sum (Fs.foldr .cons .unit) (mkDt Fss))).map Telos.DtCons.toList = _
    rw [Telos.Dt.toList, List.map_cons, cons, ih]

theorem block_lookup {src : String → String} {names : List String} {fields : List (List (List TypeNode))} {i : Nat} :
    ∀ {order : List Nat}, i ∈ order → (∀ j ∈ order, src (names.getD j "") = src (names.getD i "") → j = i) →
      (TelosBlocks.blockOf src names fields order).lookup? (src (names.getD i "")) = some (mkDt (fields.getD i []))
  | j :: order, hi, h => by
    change (DtDecl.cons (src (names.getD j "")) (mkDt (fields.getD j [])) (TelosBlocks.blockOf src names fields order)).lookup? _ = _
    rw [DtDecl.lookup?]
    by_cases hj : src (names.getD j "") = src (names.getD i "")
    · rw [ite_eq_left (beq_iff_eq.mpr hj), h j (.head _) hj]
    · rw [ite_eq_right (by simpa using hj)]
      refine block_lookup ((List.mem_cons.mp hi).resolve_left fun he => hj (he ▸ rfl)) fun k hk => h k (.tail _ hk)

/-- The fields of constructor `j` of the datatype at `i`: a reference to a datatype of the block stands for that one. -/
theorem block_fields {names : List String} {fields : List (List (List TypeNode))} {order : List Nat} {i j : Nat} (hi : i ∈ order)
    (h : ∀ j ∈ order, Telos.Frontend.Elab.sourceName (names.getD j "") = Telos.Frontend.Elab.sourceName (names.getD i "") → j = i)
    {Fs : List TypeNode} (hj : (fields.getD i [])[j]? = some Fs) : ∃ d, (TelosBinds.sortAt names fields order i).dtFields? j =
      some (Fs.map (TypeNode.resolveIn d)) := by
  refine ⟨TelosBlocks.blockOf Telos.Frontend.Elab.sourceName names fields order, ?_⟩
  rw [← mkDt_toList (fields.getD i []), List.getElem?_map] at hj
  obtain ⟨c, h1, rfl⟩ := Option.map_eq_some_iff.mp hj
  simp only [TelosBinds.sortAt, TypeNode.dtFields?, TypeNode.dtConstructors?, block_lookup hi h, Option.map_some,
    Option.bind_eq_bind, Option.bind_some, h1, Option.pure_def]

theorem resolved_real {F : TypeNode} {d : DtDecl} (h : F ≠ .real) : F.resolveIn d ≠ .real := by
  unfold TypeNode.resolveIn
  split
  · simp
  · exact h

end Noesis.TelosConstructors
