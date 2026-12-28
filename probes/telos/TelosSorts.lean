import TelosFields

/-!
# The sorts of a block of datatypes

Telos and Noesis have the same sort for each datatype of a block: the same declaration, with the
datatypes in the same order and with fields of the same sorts.
-/

namespace Noesis.TelosSorts

set_option autoImplicit false

open Smtm SmtEval Eo
open SmtLib (symbolName)
open SmtLib.Syntax (SortScope SortExpr)
open ReaderSyntax DatatypeSyntax
open LogosTheories (datatypeName inRounds)
open Telos (Node Op Kind TypeNode DtDecl)
open Telos.Frontend (unquote)
open Telos.Frontend.Elab (M Entry canon sourceName)
open TelosState TelosNames TelosDeclarations TelosBlocks TelosBinds TelosFields
open TelosTables (Keeps)

attribute [local instance] TelosTheories.style

variable {W : Whole} {E : Env W} {scope : SortScope} {B : List RawDatatype}

theorem yields_each {α β γ : Type} {f : α → M β} {R : β → γ → Prop} {xs : List α} {cs : List γ}
    (h : List.Forall₂ (fun x c => Yields E (f x) (R · c)) xs cs) (hk : ∀ x, Keeps (f x) := by keeps) :
    Yields E (xs.mapM f) (fun ys => List.Forall₂ R ys cs) := by
  induction h with
  | nil => exact yields_pure .nil
  | cons h1 _ ih =>
    rw [List.mapM_cons]
    exact h1.bind fun y hy => ih.bind fun ys hys => yields_pure (.cons hy hys)

theorem forall_mem {α β : Type} {R Q : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    (hq : ∀ x ∈ xs, ∀ y, R x y → Q x y) : List.Forall₂ Q xs ys := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (hq _ (.head _) _ h1) (ih fun x hx => hq x (.tail _ hx))

/-- The constructors of a datatype, as Telos keeps them. -/
def toTelos (d : RawDatatype) : Constructors :=
  d.2.map fun c => (unquote c.1, c.2.map fun f => (unquote f.1, conv f.2))

/-- Noesis reads the sorts `Tsss` for the fields of the block. -/
abbrev BlockReads (scope : SortScope) (B : List RawDatatype) (Tsss : List (List (List SmtType))) : Prop :=
  List.Forall₂ (fun d Tss => List.Forall₂ (fun (c : RawConstructor) Ts => List.Forall₂ (FieldReads scope) c.2 Ts) d.2 Tss) B Tsss

/-- What Telos reads for the fields of a block. -/
structure FieldsRead (fields : List (List (List TypeNode))) (Tsss : List (List (List SmtType))) : Prop where
  sorts : fields.map (·.map (·.map TypeNode.asTy)) = Tsss
  plain : ∀ Fss ∈ fields, ∀ Fs ∈ Fss, ∀ F ∈ Fs, Plain F

theorem forall_map {α β : Type} {f : α → β} {P : α → Prop} {R : α → β → Prop} (hr : ∀ x y, R x y → f x = y ∧ P x)
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) : xs.map f = ys ∧ ∀ x ∈ xs, P x := by
  induction h with
  | nil => exact ⟨rfl, fun _ h => absurd h (by simp)⟩
  | cons h1 _ ih =>
    obtain ⟨h2, h3⟩ := hr _ _ h1
    refine ⟨by rw [List.map_cons, h2, ih.1], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h3
    · exact ih.2 x hx

/-- **Telos reads the fields of a block as Noesis does.** -/
theorem yields_fields (hs : SortsAgree W (sortOf E) scope) (hB : ∀ d ∈ B, SortName d.1) (hd : (sortNames B).Nodup)
    (hok : FieldsOk B) {Tsss : List (List (List SmtType))}
    (h : BlockReads (defines (sortNames B) .member ++ scope) B Tsss) :
    Yields E (readFields E.commands (telosNames B) (B.map toTelos)) (FieldsRead · Tsss) := by
  have key : Yields E (readFields E.commands (telosNames B) (B.map toTelos)) (fun fields =>
      List.Forall₂ (List.Forall₂ (List.Forall₂ fun (F : TypeNode) T => F.asTy = T ∧ Plain F)) fields Tsss) := by
    unfold readFields
    refine yields_each (List.forall₂_map_left_iff.mpr (forall_mem h fun d hd' Tss h1 => ?_))
    refine yields_each (List.forall₂_map_left_iff.mpr (forall_mem h1 fun c hc Ts h2 => ?_))
    refine yields_each (List.forall₂_map_left_iff.mpr (forall_mem h2 fun f hf T h3 => ?_))
    obtain ⟨s, s', h4, h5, h6⟩ := h3
    exact yields_sortIn (agree_block hs hB hd) finds_block f.2 h4 (.inl h5) h6 (hok d hd' c hc f hf).1
  refine key.mono fun fields h => ?_
  obtain ⟨h1, h2⟩ := forall_map (P := fun Fss => ∀ Fs ∈ Fss, ∀ F ∈ Fs, Plain F) (fun Fss Tss h =>
    forall_map (P := fun Fs => ∀ F ∈ Fs, Plain F) (fun Fs Ts h => forall_map (fun F T h => h) h) h) h
  exact ⟨h1, h2⟩

theorem order_rounds (rows : List (native_String × SmtDatatype)) :
    LogosTheories.BlockOrder.order rows = inRounds rows.length [] rows := rfl

theorem getD_get {γ : Type} {xs : List γ} {i : Nat} (h : i < xs.length) (d : γ) : xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- The rows of the block, as Noesis has them. -/
theorem rows_same (hB : ∀ d ∈ B, SortName d.1) {Tsss : List (List (List SmtType))} (hl : B.length = Tsss.length)
    {sorts : List (String × List (List SortExpr))}
    (h : List.Forall₂ (fun (d : RawDatatype) (s : String × List (List SortExpr)) => symbolName d.1 = some s.1) B sorts) :
    ((sorts.zip Tsss).map fun d => (datatypeName d.1.1, dtOf d.2)) =
      (List.range (telosNames B).length).map (rowOf nm (telosNames B) Tsss) := by
  have hl' := h.length_eq
  have hln : (telosNames B).length = B.length := List.length_map _
  refine List.ext_getElem ?_ fun j hj hj' => ?_
  · rw [List.length_map, List.length_zip, List.length_map, List.length_range, hln, ← hl', ← hl, Nat.min_self]
  · have hjB : j < B.length := by rwa [List.length_map, List.length_range, hln] at hj'
    have hjs : j < sorts.length := hl' ▸ hjB
    have hjT : j < Tsss.length := hl ▸ hjB
    have h5 := (List.forall₂_iff_get.mp h).2 j hjB hjs
    have hs := hB _ (List.getElem_mem hjB)
    have h6 : sorts[j].1 = nameOf B[j].1 := Option.some.inj (h5.symm.trans hs.symbol)
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_zip, rowOf, getD_get (hln.symm ▸ hjB),
      getD_get hjT, List.getElem_map]
    exact Prod.ext ((congrArg datatypeName h6).trans hs.source) rfl

/-- **The sorts are the same.** -/
theorem sort_same (hs : SortsAgree W (sortOf E) scope)
    (hc : ∀ x s, scope.lookup x = some (.defined [] s) → ∃ y block, s = .datatype y block)
    (hB : ∀ d ∈ B, SortName d.1) (hd : (sortNames B).Nodup) (hok : FieldsOk B)
    {sorts : List (String × List (List SortExpr))} {Tsss : List (List (List SmtType))}
    (h1 : BlockReads (defines (sortNames B) .member ++ scope) B Tsss)
    (h2 : List.Forall₂ (fun (d : RawDatatype) s => symbolName d.1 = some s.1) B sorts)
    (h3 : LogosTheories.readSort.readBlock sorts = some ((sorts.zip Tsss).map fun d => (datatypeName d.1.1, dtOf d.2)))
    (hwf : ∀ d ∈ B, ∃ T, LogosTheories.sort (.datatype (nameOf d.1) sorts) = some T)
    {fields : List (List (List TypeNode))} (hf : FieldsRead fields Tsss) {i : Nat} {d : RawDatatype}
    (hi : B[i]? = some d) :
    IsSort (sortAt (telosNames B) fields (orderOf (telosNames B) (B.map toTelos)) i) (.datatype (nameOf d.1) sorts) := by
  have hlen : (telosNames B).length = (B.map toTelos).length := by simp
  have hl1 := h1.length_eq
  have hl2 := h2.length_eq
  have hdB : d ∈ B := List.mem_of_getElem? hi
  have hname : (telosNames B).getD i "" = unquote d.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hi]; rfl
  have hrows := rows_same hB hl1 h2
  have hrefs : List.Forall₂ (List.Forall₂ fun (c : String × List (String × Telos.Sexp)) Ts =>
      List.Forall₂ (fun f T => Refers (telosNames B) nm (refOf (telosNames B) f.2) T) c.2 Ts) (B.map toTelos) Tsss := by
    refine List.forall₂_map_left_iff.mpr (forall_mem h1 fun d hd' Tss h => ?_)
    refine List.forall₂_map_left_iff.mpr (forall_mem h fun c hc' Ts h => ?_)
    refine List.forall₂_map_left_iff.mpr (forall_mem h fun f hf' T h => ?_)
    obtain ⟨h4, h5⟩ := hok d hd' c hc' f hf'
    exact refers hs hc hB hd h h4 h5
  have horder := order_rows (fun x _ y _ h => nm_inj h) hlen hrefs
  -- The sort of a datatype of the block is well formed, so the fields are what they seem.
  have hdecl : ∀ T, LogosTheories.readSort (.datatype (nameOf d.1) sorts) = some T →
      T = .Datatype (datatypeName (nameOf d.1)) (declOf ((orderOf (telosNames B) (B.map toTelos)).map
        (rowOf nm (telosNames B) Tsss))) := by
    intro T hT
    obtain ⟨rows, h4, rfl⟩ := read_datatype hT
    obtain rfl := Option.some.inj (h3.symm.trans h4)
    rw [order_rounds, hrows, horder, List.length_map, List.length_range]
    rfl
  have hexact : ∀ j ∈ orderOf (telosNames B) (B.map toTelos), ∀ Fs ∈ fields.getD j [], ∀ F ∈ Fs, Exact F := by
    obtain ⟨T, hT⟩ := hwf d hdB
    simp only [LogosTheories.sort, Option.bind_eq_bind, Option.bind_eq_some_iff] at hT
    obtain ⟨T', hT', hT⟩ := hT
    split at hT <;> try contradiction
    rename_i hw
    rw [hdecl T' hT'] at hw
    unfold __smtx_type_wf __smtx_type_wf_component at hw
    have hw := wf_component hw
    rw [__smtx_type_wf_rec] at hw
    simp only [native_and, Bool.and_eq_true] at hw
    intro j hj
    have h4 := wf_rows hw.2 _ (List.mem_map.mpr ⟨j, hj, rfl⟩)
    have h5 : Tsss.getD j [] = (fields.getD j []).map (·.map TypeNode.asTy) := by
      rw [← hf.sorts, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases fields[j]? <;> rfl
    rw [rowOf, h5] at h4
    refine exact_fields (fun Fs hFs F hF => ?_) h4
    rw [List.getD_eq_getElem?_getD] at hFs
    cases h6 : fields[j]? with
    | none => simp [h6] at hFs
    | some Fss =>
      rw [h6] at hFs
      exact hf.plain Fss (List.mem_of_getElem? h6) Fs hFs F hF
  intro T hT
  unfold sortAt
  rw [hname]
  refine ⟨?_, .datatype (hB d hdB).free (block_proper (fun j hj => ?_) hf.plain)⟩
  swap
  · have hj' := List.mem_range.mp ((order_perm hlen).mem_iff.mp hj)
    rw [getD_get hj', List.getElem_map]
    exact (hB _ (List.getElem_mem _)).free
  rw [hdecl T hT, TypeNode.asTy, block_smt hexact, hf.sorts, (hB d hdB).source]
  rfl

end Noesis.TelosSorts
