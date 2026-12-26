import TelosConstants

/-!
# The quantifiers that Telos builds

Telos has one node for a quantifier with its variables. Its term is the one that Noesis builds from
the variables, one at a time.
-/

namespace Noesis.TelosQuantifiers

set_option autoImplicit false

open Smtm SmtEval Eo
open LogosTheories (Read)
open Telos (Node Op Kind TypeNode)
open TelosState TelosNodes TelosTable TelosFunctions TelosTyping

attribute [local instance] TelosTheories.style

/-- The variables of a quantifier. -/
def binder (vs : List (String × TypeNode)) : Node :=
  .app (.kind .BOUND_VAR_LIST) (vs.map fun v => Node.boundVar v.1 v.2).toArray

/-- `(exists (vs) t)` -/
def close (vs : List (String × SmtType)) (t : SmtTerm) : SmtTerm :=
  vs.foldr (fun v t => .exists (native_string_lit v.1) v.2 t) t

theorem exists_eo : ∀ {vs : List (String × TypeNode)} (t : SmtTerm), (∀ v ∈ vs, v.2.valid = true) →
    __eo_to_smt_exists (Telos.eoList (vs.map fun v => (Node.boundVar v.1 v.2).toEo)) t =
      close (vs.map fun v => (v.1, v.2.asTy)) t
  | [], t, _ => rfl
  | v :: vs, t, h => by
    have h1 : (Node.boundVar v.1 v.2).toEo = .Var (.String (native_string_lit v.1)) v.2.toEo := by rw [Node.toEo]
    rw [List.map_cons, h1, Telos.eoList, __eo_to_smt_exists, exists_eo t fun w hw => h w (by simp [hw]),
      (toEo_valid (h v (by simp))).2]
    rfl

theorem bound_types : ∀ {vs : List (String × TypeNode)} {ts : List TypeNode},
    ((vs.map fun v => Node.boundVar v.1 v.2).map Node.checkType).mapM Node.Checked.bound? = some ts →
      ts = vs.map (·.2) ∧ ∀ v ∈ vs, v.2.valid = true
  | [], ts, h => by
    obtain rfl := Option.some.inj h
    exact ⟨rfl, by simp⟩
  | v :: vs, ts, h => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, h1, us, h2, rfl⟩ := h
    obtain ⟨rfl, h3⟩ := bound_types h2
    rw [Node.checkType.eq_def] at h1
    dsimp only at h1
    split at h1
    · rename_i hv
      obtain rfl := Option.some.inj h1
      exact ⟨rfl, by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hv
        · exact h3 w hw⟩
    · contradiction

theorem binder_type {vs : List (String × TypeNode)} {ts : List TypeNode}
    (h : (binder vs).checkType = .binder ts) : ts = vs.map (·.2) ∧ ∀ v ∈ vs, v.2.valid = true := by
  unfold binder at h
  rw [checkType_app] at h
  dsimp only at h
  unfold Node.Checked.app at h
  dsimp only at h
  split at h
  · rename_i us hu
    obtain rfl := Node.Checked.binder.inj h
    exact bound_types hu
  · contradiction

/-- A quantifier may have a list `ps` of patterns after its body. -/
theorem quantifier_type {k : Kind} (hk : k = .FORALL ∨ k = .EXISTS) {vs : List (String × TypeNode)} {b : Node} {ps : List Node}
    (hp : ps.length ≤ 1) {T : TypeNode} (h : (Node.app (.kind k) (binder vs :: b :: ps).toArray).checkedType = some T) :
    T = .boolean ∧ vs ≠ [] ∧ (∀ v ∈ vs, v.2.valid = true) ∧ b.checkedType = some .boolean := by
  rw [Node.checkedType, checkType_app] at h
  dsimp only at h
  rw [List.map_cons, List.map_cons] at h
  obtain ⟨cs, hcs, hl⟩ : ∃ cs, ps.map Node.checkType = cs ∧ cs.length ≤ 1 := ⟨_, rfl, by simpa using hp⟩
  rw [hcs] at h
  have hb : ∃ us, (binder vs).checkType = .binder us ∨ (binder vs).checkType = .invalid := by
    unfold binder
    rw [checkType_app]
    dsimp only
    unfold Node.Checked.app
    dsimp only
    split
    · exact ⟨_, .inl rfl⟩
    · exact ⟨[], .inr rfl⟩
  obtain ⟨us, hb | hb⟩ := hb
  · obtain ⟨h1, h2⟩ := binder_type hb
    rw [hb] at h
    cases us with
    | nil => rcases cs with _ | ⟨c, _ | ⟨c', cs⟩⟩ <;> rcases hk with rfl | rfl <;> contradiction
    | cons u us =>
      have hn : vs ≠ [] := by rintro rfl; contradiction
      rcases cs with _ | ⟨c, _ | ⟨c', cs⟩⟩ <;> try (simp at hl; done)
      all_goals rcases hk with rfl | rfl
      all_goals
        unfold Node.Checked.app at h
        dsimp only at h
        split at h
        · rename_i h3
          exact ⟨(Option.some.inj h).symm, hn, h2, by simpa [Node.checkedType] using h3⟩
        · contradiction
  · rw [hb] at h
    rcases cs with _ | ⟨c, _ | ⟨c', cs⟩⟩ <;> rcases hk with rfl | rfl <;> contradiction

/-- **The node of a quantifier has the term that Noesis reads.** -/
theorem quantifier_shows {univ : Bool} {vs : List (String × TypeNode)} {b : Node} {ps : List Node}
    (hp : ps.length ≤ 1) {rb r : Read} (hb : Shows b rb)
    (hs : r.sort = .Bool)
    (ht : r.term = if univ then .not (close (vs.map fun v => (v.1, v.2.asTy)) (.not rb.term))
      else close (vs.map fun v => (v.1, v.2.asTy)) rb.term) :
    Shows (.app (.kind (if univ then .FORALL else .EXISTS)) (binder vs :: b :: ps).toArray) r := by
  intro T hT
  obtain ⟨rfl, h1, h2, h3⟩ := quantifier_type (by cases univ <;> simp) hp hT
  obtain ⟨h4, -⟩ := hb _ h3
  obtain ⟨v, us, rfl⟩ := List.exists_cons_of_ne_nil h1
  have hv : (binder (v :: us)).toEo = Telos.eoList ((v :: us).map fun v => (Node.boundVar v.1 v.2).toEo) := by
    unfold binder
    rw [Node.toEo_app, List.map_map]
    rfl
  have hc : ∃ x l, Telos.eoList ((v :: us).map fun v => (Node.boundVar v.1 v.2).toEo) = .Apply x l := ⟨_, _, rfl⟩
  have hx : ∀ t, __eo_to_smt_exists (binder (v :: us)).toEo t = close ((v :: us).map fun v => (v.1, v.2.asTy)) t :=
    fun t => by rw [hv]; exact exists_eo t h2
  have he : (Node.app (.kind (if univ then .FORALL else .EXISTS)) (binder (v :: us) :: b :: ps).toArray).toSmt = r.term := by
    rw [toSmt_app, ht]
    obtain ⟨x, l, hc⟩ := hc
    rw [← h4.term]
    rcases ps with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;> try (simp at hp; done)
    all_goals cases univ
    all_goals first
    | change __eo_to_smt (.Apply (.Apply (.UOp .exists) (binder (v :: us)).toEo) b.toEo) = _
      rw [ite_eq_right (by simp), ← hx, hv, hc]
      rfl
    | change __eo_to_smt (.Apply (.Apply (.UOp .forall) (binder (v :: us)).toEo) b.toEo) = _
      rw [ite_eq_left rfl, ← hx, hv, hc]
      rfl
  refine ⟨⟨he, fun i hi => ?_⟩, hs.symm⟩
  rw [ht] at hi
  cases univ <;> simp [close] at hi

end Noesis.TelosQuantifiers
