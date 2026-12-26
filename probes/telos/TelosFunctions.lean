import TelosApply

/-!
# How Telos applies declared functions

The node for a function applied to arguments has the term that Noesis reads, with the same casts
from integers to reals.
-/

namespace Noesis.TelosFunctions

set_option autoImplicit false

open Smtm SmtEval Eo
open Telos (Node Op Kind TypeNode)
open TelosState TelosNodes TelosOperators
open LogosTheories (Read)

attribute [local instance] TelosTheories.style

/-- The node stands for what Noesis has read. Nothing is said if Telos gives the node no type,
because it refuses the assertion then. -/
def Shows (n : Node) (r : Read) : Prop :=
  ∀ T, n.checkedType = some T → Gives n r.term ∧ T.asTy = r.sort

/-- The arguments of a function of the sort `F`, with the casts. -/
def castList : TypeNode → List Node → List Node
  | .function a r, c :: cs => castTo a c :: castList r cs
  | _, cs => cs

theorem castList_stop {F : TypeNode} (hF : ∀ a r, F ≠ .function a r) (cs : List Node) :
    castList F cs = cs := by
  cases F with
  | function a r => exact absurd rfl (hF a r)
  | _ => rfl

theorem castList_nil (F : TypeNode) : castList F [] = [] := by cases F <;> rfl

theorem castList_other : ∀ (F : TypeNode) (cs : List Node), (∀ c ∈ cs, isInt c = false) →
    castList F cs = cs
  | F, [], _ => castList_nil F
  | F, c :: cs, h => by
    by_cases hF : ∀ a r, F ≠ .function a r
    · exact castList_stop hF _
    · obtain ⟨a, r, rfl⟩ : ∃ a r, F = .function a r := by simpa using hF
      rw [castList, castTo_other (h c (by simp)), castList_other r cs fun c h' => h c (by simp [h'])]

theorem realAt_castList : ∀ (F : TypeNode) (cs : List Node) (before : List TypeNode),
    (cs.zipIdx before.length).map (fun (c, i) =>
      if (before ++ Telos.Frontend.argSorts F)[i]? == some .real then realNode c else c) = castList F cs
  | F, [], _ => by rw [castList_nil]; rfl
  | F, c :: cs, before => by
    by_cases hF : ∀ a r, F ≠ .function a r
    · have : Telos.Frontend.argSorts F = [] := by
        cases F with
        | function a r => exact absurd rfl (hF a r)
        | _ => rfl
      rw [this, castList_stop hF, List.append_nil]
      refine (List.map_congr_left fun x hx => ?_).trans (List.zipIdx_map_fst before.length (c :: cs))
      have := List.le_snd_of_mem_zipIdx hx
      simp [List.getElem?_eq_none this]
    · obtain ⟨a, r, rfl⟩ : ∃ a r, F = .function a r := by simpa using hF
      have := realAt_castList r cs (before ++ [a])
      rw [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at this
      rw [List.zipIdx_cons, List.map_cons, Telos.Frontend.argSorts, this, castList]
      congr 1
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      unfold castTo
      by_cases ha : a = .real <;> simp [ha]

/-- A declared symbol or a quantified variable. -/
def Symbol (f : Node) : Prop := ∃ x F, f = .var x F ∨ f = .boundVar x F

theorem castNode_uf {f : Node} {F : TypeNode} (hf : f.checkedType = some F) (cs : List Node) :
    castNode (.node .APPLY_UF f) cs.toArray = .app (.node .APPLY_UF f) (castList F cs).toArray := by
  change (if cs.toArray.any isInt then _ else _) = _
  split
  · rw [hf]
    refine congrArg (Node.app _) ?_
    have := realAt_castList F cs []
    rw [← this]
    unfold realAt
    simp
  · rename_i h
    rw [castList_other F cs]
    simpa using h

theorem type_uf {f : Node} {F T : TypeNode} {ds : List Node}
    (hf : f.checkType = .symbol F ∨ f.checkType = .bound F)
    (h : (Node.app (.node .APPLY_UF f) ds.toArray).checkedType = some T) :
    ∃ ts, ds.mapM Node.checkedType = some ts ∧ Node.Checked.applyArgs F ts = some T := by
  have hm : (ds.map Node.checkType).mapM Node.Checked.type? = ds.mapM Node.checkedType := by
    rw [List.mapM_map]; rfl
  rw [Node.checkedType, checkType_app] at h
  dsimp only at h
  unfold Node.Checked.termApp at h
  rw [hm] at h
  cases ht : ds.mapM Node.checkedType with
  | none => rw [ht] at h; contradiction
  | some ts =>
    rw [ht] at h
    refine ⟨ts, rfl, ?_⟩
    simp only [beq_self_eq_true, ite_true] at h
    cases ts with
    | nil => rcases hf with hf | hf <;> rw [hf] at h <;> contradiction
    | cons t ts =>
      have : (Node.Checked.ofType (Node.Checked.applyArgs F (t :: ts))).type? = some T := by
        rcases hf with hf | hf <;> rw [hf] at h <;> exact h
      cases ha : Node.Checked.applyArgs F (t :: ts) with
      | none => rw [ha] at this; contradiction
      | some U => rw [ha] at this; exact this

theorem symbol_type {f : Node} {F : TypeNode} (hs : Symbol f) (hf : f.checkedType = some F) :
    (f.checkType = .symbol F ∨ f.checkType = .bound F) ∧ Telos.Node.UHead f.toEo ∧
      Telos.isFnSkolemTerm f.toEo = false := by
  obtain ⟨x, G, rfl | rfl⟩ := hs
  all_goals
    rw [Node.checkedType, Node.checkType.eq_def] at hf
    rw [Node.checkType.eq_def]
    dsimp only at hf ⊢
    split at hf
    · rename_i h
      rw [ite_eq_left h]
      obtain rfl := Option.some.inj hf
      rw [Node.toEo]
      constructor
      · simp
      · exact ⟨by constructor, rfl⟩
    · contradiction

theorem uf_smt {f : Node} (h : Telos.isFnSkolemTerm f.toEo = false) {ds : List Node} (hd : ds ≠ []) :
    (Node.app (.node .APPLY_UF f) ds.toArray).toSmt = __eo_to_smt ((ds.map Node.toEo).foldl .Apply f.toEo) := by
  have hl : 1 ≤ ds.length := by
    cases ds with
    | nil => contradiction
    | cons _ _ => simp
  rw [toSmt_app]
  have : (Op.node .APPLY_UF f).eoShape = .spine f.toEo (.atLeast 1) := by
    simp [Op.eoShape, Telos.nodeEoShape, h]
  rw [this, Telos.AppShape.toEo]
  simp [Telos.Arity.accepts, hl]

/-- The arguments that Noesis applies one at a time are those of Telos's application. -/
theorem applied_ok : ∀ {cs : List Node} {rs : List Read} {F T : TypeNode} {ts : List TypeNode} {f r : Read}
    {g : Term}, Telos.Node.UHead g → f.term = __eo_to_smt g → f.sort = F.asTy → List.Forall₂ Shows cs rs →
    (castList F cs).mapM Node.checkedType = some ts → Node.Checked.applyArgs F ts = some T →
    LogosTheories.applyAll f rs = some r →
    r.term = __eo_to_smt (((castList F cs).map Node.toEo).foldl .Apply g) ∧ r.sort = T.asTy
  | [], _, F, T, ts, f, r, g, _, hf, hs, .nil, ht, ha, hr => by
    rw [castList_nil] at ht ⊢
    obtain rfl := Option.some.inj ht
    obtain rfl := Option.some.inj hr
    unfold Node.Checked.applyArgs at ha
    obtain rfl : F = T := by cases F <;> exact Option.some.inj ha
    exact ⟨hf, hs⟩
  | c :: cs, _, F, T, ts, f, r, g, hg, hf, hs, .cons (l₂ := rs) (b := a) hc hcs, ht, ha, hr => by
    by_cases hF : ∀ A B, F ≠ .function A B
    · rw [castList_stop hF, List.mapM_cons] at ht
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
      obtain ⟨t, -, ts, -, rfl⟩ := ht
      cases F with
      | function A B => exact absurd rfl (hF A B)
      | _ => contradiction
    · obtain ⟨A, B, rfl⟩ : ∃ A B, F = .function A B := by simpa using hF
      rw [castList, List.mapM_cons] at ht
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
      obtain ⟨t, h1, ts, h2, rfl⟩ := ht
      rw [Node.Checked.applyArgs] at ha
      split at ha <;> try contradiction
      -- The argument has a type if it has one after the cast.
      obtain ⟨S, hS⟩ : ∃ S, c.checkedType = some S := by
        cases hc' : c.checkedType with
        | some S => exact ⟨S, rfl⟩
        | none =>
          have : castTo A c = c := castTo_other (by simp [isInt, hc'])
          rw [this, hc'] at h1
          contradiction
      obtain ⟨hv, hS'⟩ := hc S hS
      have harg : Arg c S := ⟨hS, fun i hi => hv.numeral i (hv.term.symm.trans hi)⟩
      simp only [LogosTheories.applyAll, hs, TypeNode.asTy] at hr
      split at hr <;> try contradiction
      rw [castList, List.map_cons, List.foldl_cons]
      refine applied_ok (g := .Apply g (castTo A c).toEo) (.app _ hg) ?_ rfl hcs h2 ha hr
      rw [Telos.Node.toSmt_apply_uhead hg]
      change SmtTerm.Apply _ _ = SmtTerm.Apply _ (castTo A c).toSmt
      rw [hf, castTo_smt harg, hv.term, hS']

theorem applyAll_apply : ∀ {rs : List Read} {f r : Read}, LogosTheories.applyAll f rs = some r →
    (rs ≠ [] ∨ ∃ a b, f.term = .Apply a b) → ∃ a b, r.term = .Apply a b
  | [], f, r, h, hn => by
    obtain rfl := Option.some.inj h
    exact hn.resolve_left (by simp)
  | a :: rs, f, r, h, _ => by
    simp only [LogosTheories.applyAll] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    exact applyAll_apply h (.inr ⟨_, _, rfl⟩)

/-- **Telos applies a declared function as Noesis does.** -/
theorem apply_shows {f : Node} {cs : List Node} {rf r : Read} {rs : List Read} (hs : Symbol f)
    (hf : Shows f rf) (hcs : List.Forall₂ Shows cs rs) (hn : cs ≠ [])
    (hr : LogosTheories.applyAll rf rs = some r) :
    Shows (castNode (.node .APPLY_UF f) cs.toArray) r := by
  intro T hT
  cases hF : f.checkedType with
  | none =>
    -- Without a type for the function there is none for the application.
    have h1 : castNode (.node .APPLY_UF f) cs.toArray = .app (.node .APPLY_UF f) cs.toArray := by
      change (if cs.toArray.any isInt then _ else _) = _
      split
      · rw [hF]
      · rfl
    have h2 : f.checkType = .invalid := by
      obtain ⟨x, G, rfl | rfl⟩ := hs
      all_goals
        rw [Node.checkedType, Node.checkType.eq_def] at hF
        rw [Node.checkType.eq_def]
        dsimp only at hF ⊢
        split
        · rename_i h
          rw [ite_eq_left h] at hF
          contradiction
        · rfl
    rw [h1, Node.checkedType, checkType_app] at hT
    dsimp only at hT
    unfold Node.Checked.termApp at hT
    rw [h2] at hT
    split at hT <;> contradiction
  | some F =>
    obtain ⟨h1, h2, h3⟩ := symbol_type hs hF
    obtain ⟨hg, hs'⟩ := hf F hF
    rw [castNode_uf hF] at hT ⊢
    obtain ⟨ts, ht, ha⟩ := type_uf h1 hT
    obtain ⟨h4, h5⟩ := applied_ok h2 hg.term.symm hs'.symm hcs ht ha hr
    have hd : castList F cs ≠ [] := by
      cases cs with
      | nil => contradiction
      | cons c cs => cases F <;> simp [castList]
    refine ⟨⟨(uf_smt h3 hd).trans h4.symm, fun i hi => ?_⟩, h5.symm⟩
    obtain ⟨a, b, hab⟩ := applyAll_apply hr (.inl (by rintro rfl; cases hcs; exact hn rfl))
    rw [hab] at hi
    contradiction

end Noesis.TelosFunctions
