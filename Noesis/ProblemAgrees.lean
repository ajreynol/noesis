import Noesis.Problem

/-!
# The problem reader agrees with the SMT-LIB definition

Given a `Link` between an SMT-LIB model and a model of the signature:

- `readExpr_agrees`: each expression has the value, as `SmtLib.denote` gives
  it, that its term has, as `Cpc.value` gives it. Both may be missing, and then
  both are.
- `satisfiable_iff` and `unsatisfiable_iff`: a problem the reader reads is
  satisfiable, or unsatisfiable, exactly when its terms are, as `Noesis.Cpc`
  says of a proof's assumptions.

The proof has three parts. The values of the terms the reader builds come from
the values of their arguments (`value_desugar`). Those terms have no value when
an argument has none, as SMT-LIB's operators have none (`sugarO_strict`). And
the environments of the two definitions stay related as the reader goes under
quantifiers and past declarations (`Rel`).
-/

namespace Noesis.Problem

open Noesis.Eunoia

variable {N : Cpc.Model} {sig : Scope}

/-! ## Values of applications -/

/-- The heads `Cpc.value` applies one argument at a time: not a binder, and not `eo::var`. -/
def Spine (sig : Scope) : Term → Prop
  | .const c => Cpc.binderShape sig c = none ∧ c ≠ "eo::var"
  | .var _ _ => True
  | .app f _ => Spine sig f
  | _ => False

theorem mkApp_spine {f : Term} (h : Spine sig f) (a : Term) : mkApp f a = .app f a := by
  unfold mkApp; split
  · simp [Spine] at h
  · rfl

theorem value_app {I : String → Option N.Val} {σ : Cpc.Assignment N} {f : Term}
    (h : Spine sig f) (a : Term) :
    Cpc.value N sig I σ (.app f a) = appO N (Cpc.value N sig I σ f) (Cpc.value N sig I σ a) := by
  match f, h with
  | .app (.const q) v, h =>
    have hq : Cpc.binderShape sig q = none := h.1
    simp only [Cpc.value, hq]
    split <;> simp_all [appO, Option.bind_assoc]
  | .const _, _ => rw [Cpc.value.eq_9] <;> simp [appO]
  | .var _ _, _ => rw [Cpc.value.eq_9] <;> simp [appO]
  | .app (.var _ _) _, _ => rw [Cpc.value.eq_9] <;> simp [appO]
  | .app (.app _ _) _, _ => rw [Cpc.value.eq_9] <;> simp [appO]

theorem value_applyAll {I : String → Option N.Val} {σ : Cpc.Assignment N} :
    ∀ {h : Term} (ts : List Term), Spine sig h →
      Cpc.value N sig I σ (applyAll h ts) =
        applyAllO N (Cpc.value N sig I σ h) (ts.map (Cpc.value N sig I σ))
  | _, [], _ => rfl
  | h, t :: ts, hs => by
    have := value_applyAll (I := I) (σ := σ) (h := .app h t) ts hs
    simp only [applyAll, List.foldl, mkApp_spine hs, List.map_cons, applyAllO] at this ⊢
    rw [this, value_app hs]

/-! ## Constants of the signature -/

/-- The constant `c` of the signature, declared with `attr`, which is no binder. -/
structure SigConst (sig : Scope) (c : String) (attr : Option Attr) : Prop where
  find : sig.find c = some (.const attr)
  notVar : c ≠ "eo::var"
  notBinder : ∀ cons, attr ≠ some (.binder cons)

theorem SigConst.binderShape {c : String} {attr : Option Attr} (h : SigConst sig c attr) :
    Cpc.binderShape sig c = none := by
  unfold Cpc.binderShape
  rw [h.find]
  split
  · rename_i heq
    simp only [Option.some.injEq, Entry.const.injEq] at heq
    exact absurd heq (h.notBinder _)
  · rfl

theorem SigConst.spine {c : String} {attr : Option Attr} (h : SigConst sig c attr) :
    Spine sig (.const c) := ⟨h.binderShape, h.notVar⟩

/-- The constants of the signature get no value from the problem. -/
def SigFree (sig : Scope) (I : String → Option N.Val) : Prop :=
  ∀ c, (sig.find c).isSome → I c = none

theorem value_sigConst {I : String → Option N.Val} {σ : Cpc.Assignment N} (hI : SigFree sig I)
    {c : String} (h : (sig.find c).isSome) : Cpc.value N sig I σ (.const c) = N.const c := by
  simp [Cpc.value, Cpc.constValue, hI c h]

theorem value_app2 {I : String → Option N.Val} {σ : Cpc.Assignment N} (hI : SigFree sig I)
    {c : String} {attr : Option Attr} (hc : SigConst sig c attr) (a b : Term) :
    Cpc.value N sig I σ (app2 c a b) =
      app2O N c (Cpc.value N sig I σ a) (Cpc.value N sig I σ b) := by
  rw [app2, value_applyAll _ hc.spine, value_sigConst hI (by simp [hc.find])]
  rfl

/-- `declHead` gives a constant only one the signature declares, with its attribute. -/
theorem find_of_declHead {x c : String} {attr : Option Attr}
    (h : declHead sig x = some (.sugar c attr)) : sig.find c = some (.const attr) := by
  unfold declHead headOf at h
  split at h
  · simp_all
  · split at h <;> simp_all
  · simp at h
  · simp at h
  · simp at h

theorem notBinder_of_assocOk {attr : Option Attr} {n : Nat} (h : assocOk sig attr n) :
    ∀ cons, attr ≠ some (.binder cons) := by
  rintro cons rfl
  simp [assocOk] at h

/-! ## Values of sugar -/

theorem map_zip_tail {α β γ : Type} (f : α → β) (g : β → β → γ) : ∀ l : List α,
    ((l.map f).zip (l.map f).tail).map (fun p => g p.1 p.2) =
      (l.zip l.tail).map (fun p => g (f p.1) (f p.2))
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have := map_zip_tail f g (b :: rest)
    simp only [List.map_cons, List.tail_cons, List.zip_cons_cons] at this ⊢
    rw [this]

theorem value_nil {I : String → Option N.Val} {σ : Cpc.Assignment N} (hI : SigFree sig I)
    {nil : Term} (h : atomNil sig nil) : Cpc.value N sig I σ nil = nilValue N sig nil := by
  cases nil with
  | const d =>
    simp only [atomNil] at h
    rw [value_sigConst hI h]
    simp [nilValue, Cpc.value, Cpc.constValue]
  | numeral | rational | binary | string => rfl
  | var | param | app => simp [atomNil] at h

section
variable {I : String → Option N.Val} {σ : Cpc.Assignment N} (hI : SigFree sig I)
  {c : String} {attr : Option Attr} (hc : SigConst sig c attr)
include hI hc

theorem value_foldr_app2 (nil : Term) : ∀ ts : List Term,
    Cpc.value N sig I σ (ts.foldr (app2 c) nil) =
      (ts.map (Cpc.value N sig I σ)).foldr (app2O N c) (Cpc.value N sig I σ nil)
  | [] => rfl
  | t :: ts => by
    simp only [List.foldr, List.map_cons, value_app2 hI hc, value_foldr_app2 nil ts]

theorem value_foldl_app2 : ∀ (ts : List Term) (acc : Term),
    Cpc.value N sig I σ (ts.foldl (app2 c) acc) =
      (ts.map (Cpc.value N sig I σ)).foldl (app2O N c) (Cpc.value N sig I σ acc)
  | [], _ => rfl
  | t :: ts, acc => by
    simp only [List.foldl, List.map_cons, value_foldl_app2 ts, value_app2 hI hc]

theorem value_rightNest : ∀ ts : List Term,
    Cpc.value N sig I σ (rightNest c ts) = rightNestO N c (ts.map (Cpc.value N sig I σ))
  | [] => value_sigConst hI (by simp [hc.find])
  | [_] => rfl
  | t :: t' :: ts => by
    simp only [rightNest, List.map_cons, rightNestO, value_app2 hI hc]
    rw [← List.map_cons, value_rightNest (t' :: ts)]

theorem value_applyAll_const (ts : List Term) :
    Cpc.value N sig I σ (applyAll (.const c) ts) =
      applyAllO N (N.const c) (ts.map (Cpc.value N sig I σ)) := by
  rw [value_applyAll _ hc.spine, value_sigConst hI (by simp [hc.find])]

theorem value_assoc {ts : List Term} {t : Term} (h : assoc c attr ts = some t)
    (hok : assocOk sig attr ts.length) :
    Cpc.value N sig I σ t = assocO N sig c attr (ts.map (Cpc.value N sig I σ)) := by
  rcases attr with _ | ⟨nil | nil | _ | _ | comb | comb | cons | cons⟩
  · simp only [assoc, Option.some.injEq] at h
    subst h
    exact value_applyAll_const hI hc ts
  · simp only [assocOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [assoc] at h
    split at h
    · simp_all
    · simp only [Option.some.injEq] at h
      subst h
      rw [value_foldr_app2 hI hc, value_nil hI hok.2]
      rfl
  · simp only [assocOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [assoc] at h
    split at h
    · simp_all
    · simp only [Option.some.injEq] at h
      subst h
      rw [value_foldl_app2 hI hc, value_nil hI hok.2]
      rfl
  · simp only [assocOk, decide_eq_true_eq] at hok
    simp only [assoc] at h
    split at h <;> simp only [Option.some.injEq] at h <;> subst h
    · exact value_rightNest hI hc ts
    · rw [value_applyAll_const hI hc]
      match ts, hok with
      | [a, b], _ => rfl
      | _ :: _ :: _ :: _, _ => simp_all
  · simp only [assocOk, decide_eq_true_eq] at hok
    match ts, hok with
    | t₀ :: ts', hok =>
      simp only [assoc] at h
      split at h <;> simp only [Option.some.injEq] at h <;> subst h
      · rw [value_foldl_app2 hI hc]
        rfl
      · rw [value_applyAll_const hI hc]
        match ts', hok with
        | [_], _ => rfl
        | _ :: _ :: _, _ => simp_all
  all_goals simp [assocOk] at hok

end

theorem value_desugar {I : String → Option N.Val} {σ : Cpc.Assignment N} (hI : SigFree sig I)
    {c : String} {attr : Option Attr} (hc : SigConst sig c attr) {ts : List Term} {t : Term}
    (h : desugar sig c attr ts = some t) (hok : sugarOk sig attr ts.length) :
    Cpc.value N sig I σ t = sugarO N sig c attr (ts.map (Cpc.value N sig I σ)) := by
  rcases attr with _ | ⟨nil | nil | _ | _ | comb | comb | cons | cons⟩
  case some.chainable =>
    match ts with
    | [] | [_] => simp [sugarOk] at hok
    | [a, b] =>
      simp only [desugar, Option.some.injEq] at h
      subst h
      rw [value_applyAll_const hI hc]
      simp [sugarO]
    | a :: b :: d :: rest =>
      simp only [sugarOk, List.length_cons] at hok
      simp only [desugar, assocHead] at h
      simp only [sugarO, List.length_map, List.length_cons]
      split at hok
      · rename_i c' a' hhead
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
          bne_iff_ne, ne_eq] at hok
        rw [hhead] at h
        have hc' : SigConst sig c' a' :=
          ⟨find_of_declHead hhead, hok.resolve_left (by omega) |>.2.1,
            notBinder_of_assocOk (hok.resolve_left (by omega)).2.2⟩
        have hlen := (hok.resolve_left (by omega)).2.2
        rw [value_assoc hI hc' h (by simpa using hlen)]
        simp only [show ¬(rest.length + 1 + 1 + 1 = 2) by omega, ↓reduceIte]
        rw [map_zip_tail, List.map_map]
        simp [Function.comp_def, value_app2 hI hc]
      · simp at hok
  all_goals
    first
    | (simp only [desugar] at h
       simp only [sugarO]
       exact value_assoc hI hc h (by simpa only [sugarOk] using hok))
    | simp [sugarOk, assocOk] at hok

/-! ## Missing arguments -/

section Strict

variable (N)

theorem appO_none_right (f : Option N.Val) : appO N f none = none := by
  cases f <;> rfl

theorem app2O_none_left (c : String) (b : Option N.Val) : app2O N c none b = none := by
  simp [app2O, appO]

theorem app2O_none_right (c : String) (a : Option N.Val) : app2O N c a none = none := by
  simp [app2O, appO_none_right]

theorem applyAllO_none : ∀ os : List (Option N.Val), applyAllO N none os = none
  | [] => rfl
  | _ :: os => applyAllO_none os

theorem applyAllO_absorb : ∀ (os : List (Option N.Val)) (f : Option N.Val), none ∈ os →
    applyAllO N f os = none
  | o :: os, f, h => by
    simp only [applyAllO, List.foldl] at h ⊢
    rcases List.mem_cons.mp h with h | h
    · subst h
      rw [appO_none_right]
      exact applyAllO_none N os
    · exact applyAllO_absorb os _ h

theorem foldr_app2O_absorb (c : String) : ∀ (os : List (Option N.Val)) (z : Option N.Val),
    none ∈ os → os.foldr (app2O N c) z = none
  | o :: os, z, h => by
    simp only [List.foldr]
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact app2O_none_left N c _
    · rw [foldr_app2O_absorb c os z h, app2O_none_right]

theorem foldl_app2O_none (c : String) : ∀ os : List (Option N.Val),
    os.foldl (app2O N c) none = none
  | [] => rfl
  | _ :: os => by
    simp only [List.foldl, app2O_none_left]
    exact foldl_app2O_none c os

theorem foldl_app2O_absorb (c : String) : ∀ (os : List (Option N.Val)) (z : Option N.Val),
    none ∈ os → os.foldl (app2O N c) z = none
  | o :: os, z, h => by
    simp only [List.foldl]
    rcases List.mem_cons.mp h with h | h
    · subst h
      rw [app2O_none_right]
      exact foldl_app2O_none N c os
    · exact foldl_app2O_absorb c os _ h

theorem rightNestO_absorb (c : String) : ∀ os : List (Option N.Val), none ∈ os →
    rightNestO N c os = none
  | [_], h => by simp_all [rightNestO]
  | o :: o' :: os, h => by
    simp only [rightNestO]
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact app2O_none_left N c _
    · rw [rightNestO_absorb c (o' :: os) h, app2O_none_right]

theorem assocO_absorb (c : String) {attr : Option Attr} {os : List (Option N.Val)}
    (hok : assocOk sig attr os.length) (h : none ∈ os) : assocO N sig c attr os = none := by
  rcases attr with _ | ⟨nil | nil | _ | _ | comb | comb | cons | cons⟩
  · exact applyAllO_absorb N os _ h
  · exact foldr_app2O_absorb N c os _ h
  · exact foldl_app2O_absorb N c os _ h
  · exact rightNestO_absorb N c os h
  · match os, h with
    | o :: os, h =>
      simp only [assocO]
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact foldl_app2O_none N c os
      · exact foldl_app2O_absorb N c os _ h
  all_goals simp [assocOk] at hok

theorem zip_absorb (c : String) : ∀ os : List (Option N.Val), none ∈ os → 2 ≤ os.length →
    none ∈ (os.zip os.tail).map (fun (x, y) => app2O N c x y)
  | a :: b :: rest, h, _ => by
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.mem_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact .inl (app2O_none_left N c _).symm
    · match rest, h with
      | [], h =>
        simp only [List.mem_singleton] at h
        subst h
        exact .inl (app2O_none_right N c _).symm
      | r :: rest, h =>
        exact .inr (zip_absorb c (b :: r :: rest) h (by simp))

theorem sugarO_absorb (c : String) {attr : Option Attr} {os : List (Option N.Val)}
    (hok : sugarOk sig attr os.length) (h : none ∈ os) : sugarO N sig c attr os = none := by
  rcases attr with _ | ⟨nil | nil | _ | _ | comb | comb | cons | cons⟩
  case some.chainable =>
    simp only [sugarO]
    split
    · exact applyAllO_absorb N os _ h
    · rename_i hlen
      simp only [sugarOk, Bool.or_eq_true, beq_iff_eq, hlen, false_or, Bool.and_eq_true,
        decide_eq_true_eq] at hok
      split at hok
      · rename_i c' a' hhead
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
        exact assocO_absorb N c' (by simpa using hok.2.2) (zip_absorb N c os h (by omega))
      · simp at hok
  all_goals
    first
    | (simp [sugarOk, assocOk] at hok; done)
    | (simp only [sugarO]
       exact assocO_absorb N c hok h)

/-- Every value, if every option has one. -/
def allSome {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | o :: os => do
    let v ← o
    let vs ← allSome os
    some (v :: vs)

theorem allSome_some {α : Type} : ∀ {os : List (Option α)} {vs : List α},
    allSome os = some vs → os = vs.map some
  | [], vs, h => by simp_all [allSome]
  | o :: os, vs, h => by
    cases o with
    | none => simp [allSome] at h
    | some v =>
      cases hs : allSome os with
      | none => simp [allSome, hs] at h
      | some vs' =>
        simp only [allSome, hs] at h
        cases h
        simp [allSome_some hs]

theorem allSome_none {α : Type} : ∀ {os : List (Option α)}, allSome os = none → none ∈ os
  | o :: os, h => by
    simp only [allSome] at h
    cases o
    · simp
    · cases hs : allSome os
      · exact List.mem_cons_of_mem _ (allSome_none hs)
      · simp [hs] at h

theorem strict {F : List (Option N.Val) → Option N.Val} {os : List (Option N.Val)}
    (hF : none ∈ os → F os = none) : F os = (allSome os).bind fun vs => F (vs.map some) := by
  cases h : allSome os
  · exact hF (allSome_none h)
  · simp [allSome_some h]

theorem sugarO_strict (c : String) {attr : Option Attr} {os : List (Option N.Val)}
    (hok : sugarOk sig attr os.length) :
    sugarO N sig c attr os = (allSome os).bind (sugarValue N sig c attr) :=
  strict N (sugarO_absorb N c hok)

theorem applyAllO_strict (f : Option N.Val) (os : List (Option N.Val)) :
    applyAllO N f os = (allSome os).bind fun vs => applyAllO N f (vs.map some) :=
  strict N (applyAllO_absorb N os f)

end Strict

/-! ## The two environments -/

/--
The environments of the two definitions agree on every name: `ρ`, which
`SmtLib.denote` reads, and `I` and `σ`, which `Cpc.value` reads, as `Δ` says.
-/
structure Rel (L : Link N sig) (Δ : Locals) (ρ : SmtLib.Env L.smt)
    (I : String → Option N.Val) (σ : Cpc.Assignment N) : Prop where
  /-- A name the problem has not declared or bound is the signature's. -/
  unbound : ∀ x, Δ x = none → ρ x = none
  /-- A declared symbol has the same value in both, and is not the signature's. -/
  declared : ∀ x, Δ x = some .const →
    (∃ v, ρ x = some (.val v) ∧ I x = some v) ∧ sig.find x = none ∧ x ≠ "eo::var"
  /-- A bound name has the value its variable has. -/
  bound : ∀ x ty, Δ x = some (.var ty) → ∃ v, ρ x = some (.val v) ∧ σ x ty = some v
  sigFree : SigFree sig I

theorem Rel.bindVar {L : Link N sig} {Δ : Locals} {ρ : SmtLib.Env L.smt}
    {I : String → Option N.Val} {σ : Cpc.Assignment N} (h : Rel L Δ ρ I σ)
    (x : String) (ty : Term) (v : N.Val) :
    Rel L (Δ.bind x (.var ty)) (ρ.bind x (.val v)) I (σ.bind x ty v) where
  unbound y hy := by
    by_cases hyx : y = x
    · simp [Locals.bind, hyx] at hy
    · simp only [Locals.bind, hyx, ite_false] at hy
      simp [SmtLib.Env.bind, hyx, h.unbound y hy]
  declared y hy := by
    by_cases hyx : y = x
    · simp [Locals.bind, hyx] at hy
    · simp only [Locals.bind, hyx, ite_false] at hy
      simpa [SmtLib.Env.bind, hyx] using h.declared y hy
  bound y ty' hy := by
    by_cases hyx : y = x
    · subst hyx
      simp only [Locals.bind, ite_true, Option.some.injEq, Local.var.injEq] at hy
      subst hy
      exact ⟨v, by simp [SmtLib.Env.bind], by simp [Cpc.Assignment.bind]⟩
    · simp only [Locals.bind, hyx, ite_false] at hy
      obtain ⟨w, hρ, hσ⟩ := h.bound y ty' hy
      exact ⟨w, by simp [SmtLib.Env.bind, hyx, hρ], by simp [Cpc.Assignment.bind, hyx, hσ]⟩
  sigFree := h.sigFree

/-! ## Expressions -/

theorem quantify_agrees {L : Link N sig} {I : String → Option N.Val} (u : Bool)
    (B : SmtLib.Env L.smt → Option N.Val) (B' : Cpc.Assignment N → Option N.Val) :
    ∀ (vars : List Sexp) {vs : List (String × Term)} {Δ : Locals} {ρ : SmtLib.Env L.smt}
      {σ : Cpc.Assignment N}, sortedVars sig vars = some vs → Rel L Δ ρ I σ →
      (∀ ρ' σ', Rel L (Δ.bindVars vs) ρ' I σ' → B ρ' = B' σ') →
      SmtLib.quantify L.smt u B ρ vars = Cpc.quantify N u B' σ vs
  | [], vs, Δ, ρ, σ, h, hr, hB => by
    simp only [sortedVars, Option.some.injEq] at h
    subst h
    exact hB ρ σ hr
  | .expr [.atom y, s] :: rest, vs, Δ, ρ, σ, h, hr, hB => by
    simp only [sortedVars, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨name, hy, ty, hs, vs', hr', rfl⟩ := h
    have ih : ∀ v, SmtLib.quantify L.smt u B (ρ.bind name (.val v)) rest =
        Cpc.quantify N u B' (σ.bind name ty v) vs' := fun v =>
      quantify_agrees u B B' rest hr' (hr.bindVar name ty v) hB
    simp only [SmtLib.quantify, Cpc.quantify, hy, L.sort_eq s ty hs, Option.bind_eq_bind,
      Option.bind_some, ih]
  | .atom _ :: _, _, _, _, _, h, _, _ => by simp [sortedVars] at h
  | .expr [] :: _, _, _, _, _, h, _, _ => by simp [sortedVars] at h
  | .expr [_] :: _, _, _, _, _, h, _, _ => by simp [sortedVars] at h
  | .expr [.expr _, _] :: _, _, _, _, _, h, _, _ => by simp [sortedVars] at h
  | .expr (_ :: _ :: _ :: _) :: _, _, _, _, _, h, _, _ => by simp [sortedVars] at h

theorem not_reserved {f x : String} (h : SmtLib.symbolName f = some x) :
    f ≠ "let" ∧ f ≠ "forall" ∧ f ≠ "exists" := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rintro rfl
    simp [SmtLib.symbolName, SmtLib.reservedWords] at h

theorem denote_app {M : SmtLib.Model} {ρ : SmtLib.Env M} {f x : String} {args : List Sexp}
    (hx : SmtLib.symbolName f = some x) :
    SmtLib.denote M ρ (.expr (.atom f :: args)) =
      (SmtLib.denoteList M ρ args).bind (SmtLib.applyName M ρ f) := by
  obtain ⟨h1, h2, h3⟩ := not_reserved hx
  rw [SmtLib.denote.eq_5] <;> simp_all

theorem sigHead_some {x c : String} {attr : Option Attr} (h : sigHead sig x = some (c, attr)) :
    declHead sig x = some (.sugar c attr) ∧ c ≠ "eo::var" := by
  unfold sigHead at h
  split at h
  · simp at h
  · split at h
    · split at h
      · simp at h
      · simp_all
    · simp at h

theorem notBinder_of_sugarOk {attr : Option Attr} {n : Nat} (h : sugarOk sig attr n) :
    ∀ cons, attr ≠ some (.binder cons) := by
  rintro cons rfl
  simp [sugarOk, assocOk] at h

theorem length_of_allSome {α : Type} {os : List (Option α)} {vs : List α}
    (h : allSome os = some vs) : vs.length = os.length := by
  rw [allSome_some h, List.length_map]

/-- An operator of the signature, applied to terms, has the value SMT-LIB's operator gives. -/
theorem sigApply_agrees (L : Link N sig) {I : String → Option N.Val} {σ : Cpc.Assignment N}
    (hI : SigFree sig I) {x : String} {ts : List Term} {t : Term}
    (h : sigApply sig x ts = some t) :
    Cpc.value N sig I σ t =
      (allSome (ts.map (Cpc.value N sig I σ))).bind fun vs => (L.op x).bind (· vs) := by
  simp only [sigApply, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨c, attr⟩, hhead, h⟩ := h
  split at h
  · rename_i hok
    obtain ⟨hdecl, hvar⟩ := sigHead_some hhead
    have hc : SigConst sig c attr := ⟨find_of_declHead hdecl, hvar, notBinder_of_sugarOk hok⟩
    rw [value_desugar hI hc h hok, sugarO_strict N c (by simpa using hok)]
    cases has : allSome (ts.map (Cpc.value N sig I σ)) with
    | none => rfl
    | some vs =>
      have hlen : vs.length = ts.length := by simpa using length_of_allSome has
      simp only [Option.bind_some]
      rw [L.op_eq x c attr vs hhead (by rw [hlen]; exact hok)]
  · simp at h

/-- A quantifier: the variables are bound to each value of their sorts in both definitions. -/
theorem quant_agrees (L : Link N sig) (q : String) (u : Bool)
    (hq : (Cpc.binderShape sig q).isSome → N.quantifier q = some u)
    {vars : List Sexp} {body : Sexp} {Δ : Locals} {ρ : SmtLib.Env L.smt}
    {I : String → Option N.Val} {σ : Cpc.Assignment N} {t : Term}
    (h : (do
      let vs ← sortedVars sig vars
      let t' ← readExpr sig (Δ.bindVars vs) body
      quantTerm sig q vs t') = some t)
    (hr : Rel L Δ ρ I σ)
    (ih : ∀ {Δ' : Locals} {ρ' : SmtLib.Env L.smt} {σ' : Cpc.Assignment N} {t' : Term},
      readExpr sig Δ' body = some t' → Rel L Δ' ρ' I σ' →
      SmtLib.denote L.smt ρ' body = Cpc.value N sig I σ' t') :
    SmtLib.quantify L.smt u (fun ρ' => SmtLib.denote L.smt ρ' body) ρ vars =
      Cpc.value N sig I σ t := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨vs, hvs, t', hbody, h⟩ := h
  simp only [quantTerm, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨cons, nil⟩, hshape, h⟩ := h
  split at h
  · rename_i hlist
    simp only [Option.some.injEq] at h
    subst h
    rw [Cpc.value.eq_8, hq (by simp [hshape]), hshape]
    simp only [hlist.2, Option.bind_eq_bind, Option.bind_some]
    exact quantify_agrees u _ _ vars hvs hr fun ρ' σ' hr' => ih hbody hr'
  · simp at h

mutual

/-- An expression has the value its term has: `readExpr_agrees`'s list form. -/
theorem readExprs_agrees (L : Link N sig) : ∀ (ss : List Sexp) {Δ : Locals}
    {ρ : SmtLib.Env L.smt} {I : String → Option N.Val} {σ : Cpc.Assignment N} {ts : List Term},
    readExprs sig Δ ss = some ts → Rel L Δ ρ I σ →
    SmtLib.denoteList L.smt ρ ss = allSome (ts.map (Cpc.value N sig I σ))
  | [], _, _, _, _, ts, h, _ => by
    simp only [readExprs, Option.some.injEq] at h
    subst h
    rfl
  | s :: ss, Δ, ρ, I, σ, ts, h, hr => by
    simp only [readExprs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t, ht, ts', hts, rfl⟩ := h
    simp only [SmtLib.denoteList, List.map_cons, allSome, readExpr_agrees L s ht hr,
      readExprs_agrees L ss hts hr]

/--
Under environments that agree, an expression the reader reads has the value, as
`SmtLib.denote` gives it, that its term has, as `Cpc.value` gives it.
-/
theorem readExpr_agrees (L : Link N sig) : ∀ (s : Sexp) {Δ : Locals}
    {ρ : SmtLib.Env L.smt} {I : String → Option N.Val} {σ : Cpc.Assignment N} {t : Term},
    readExpr sig Δ s = some t → Rel L Δ ρ I σ →
    SmtLib.denote L.smt ρ s = Cpc.value N sig I σ t
  | .atom a, Δ, ρ, I, σ, t, h, hr => by
    simp only [readExpr] at h
    simp only [SmtLib.denote, SmtLib.denoteAtom]
    cases hn : SmtLib.numeralValue a with
    | some n =>
      simp only [hn, Option.some.injEq] at h
      subst h
      rfl
    | none =>
      simp only [hn, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h⟩ := h
      simp only [hx, Option.bind_eq_bind, Option.bind_some]
      cases hΔ : Δ x with
      | none =>
        simp only [hΔ] at h
        rw [hr.unbound x hΔ, sigApply_agrees L hr.sigFree h]
        rfl
      | some l =>
        cases l with
        | const =>
          simp only [hΔ, Option.some.injEq] at h
          subst h
          obtain ⟨⟨v, hρ, hI⟩, -, -⟩ := hr.declared x hΔ
          simp [hρ, Cpc.value, Cpc.constValue, hI]
        | var ty =>
          simp only [hΔ, Option.some.injEq] at h
          subst h
          obtain ⟨v, hρ, hσ⟩ := hr.bound x ty hΔ
          simp [hρ, Cpc.value, hσ]
  | .expr (.atom f :: arg :: args), Δ, ρ, I, σ, t, h, hr => by
    by_cases hq : f = "forall" ∨ f = "exists"
    · rcases hq with rfl | rfl
      all_goals
        match arg, args with
        | .expr vars, [body] =>
          simp only [readExpr] at h
          simp only [SmtLib.denote]
          first
          | exact quant_agrees L "forall" true L.forall_eq h hr fun h' hr' => readExpr_agrees L body h' hr'
          | exact quant_agrees L "exists" false L.exists_eq h hr fun h' hr' => readExpr_agrees L body h' hr'
        | .atom _, _ => simp [readExpr, SmtLib.symbolName, SmtLib.reservedWords] at h
        | .expr _, [] => simp [readExpr, SmtLib.symbolName, SmtLib.reservedWords] at h
        | .expr _, _ :: _ :: _ => simp [readExpr, SmtLib.symbolName, SmtLib.reservedWords] at h
    · rw [readExpr.eq_4 _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, ts, hts, h⟩ := h
      rw [denote_app hx, readExprs_agrees L (arg :: args) hts hr]
      have hne : ts ≠ [] := by
        rintro rfl
        simp [readExprs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hts
      cases hΔ : Δ x with
      | none =>
        simp only [hΔ] at h
        have happ : SmtLib.applyName L.smt ρ f = fun vs => (L.op x).bind (· vs) := by
          funext vs
          simp [SmtLib.applyName, hx, hr.unbound x hΔ]
        rw [happ, sigApply_agrees L hr.sigFree h]
      | some l =>
        have spine_apply : ∀ (hd : Term) (v : N.Val), Spine sig hd →
            Cpc.value N sig I σ hd = some v →
            (allSome (ts.map (Cpc.value N sig I σ))).bind (L.apply v) =
              Cpc.value N sig I σ (applyAll hd ts) := by
          intro hd v hs hv
          rw [value_applyAll ts hs, hv, applyAllO_strict]
          cases has : allSome (ts.map (Cpc.value N sig I σ)) with
          | none => rfl
          | some vs =>
            have : vs ≠ [] := by
              intro hvs
              subst hvs
              have := length_of_allSome has
              simp at this
              exact hne (List.eq_nil_of_length_eq_zero this.symm)
            simp only [Option.bind_some, L.apply_eq v vs this, applyAllV]
        cases l with
        | const =>
          simp only [hΔ, Option.some.injEq] at h
          subst h
          obtain ⟨⟨v, hρ, hI⟩, hfind, hvar⟩ := hr.declared x hΔ
          have happ : SmtLib.applyName L.smt ρ f = L.apply v := by
            funext vs
            simp [SmtLib.applyName, hx, hρ]
          rw [happ]
          exact spine_apply _ v ⟨by simp [Cpc.binderShape, hfind], hvar⟩
            (by simp [Cpc.value, Cpc.constValue, hI])
        | var ty =>
          simp only [hΔ, Option.some.injEq] at h
          subst h
          obtain ⟨v, hρ, hσ⟩ := hr.bound x ty hΔ
          have happ : SmtLib.applyName L.smt ρ f = L.apply v := by
            funext vs
            simp [SmtLib.applyName, hx, hρ]
          rw [happ]
          exact spine_apply _ v trivial (by simp [Cpc.value, hσ])
  | .expr [], _, _, _, _, _, h, _ => by simp [readExpr] at h
  | .expr [.atom _], _, _, _, _, _, h, _ => by simp [readExpr] at h
  | .expr (.expr _ :: _), _, _, _, _, _, h, _ => by simp [readExpr] at h

end

/-! ## Problems -/

theorem Rel.bindConst {L : Link N sig} {Δ : Locals} {ρ : SmtLib.Env L.smt}
    {I : String → Option N.Val} {σ : Cpc.Assignment N} (h : Rel L Δ ρ I σ) {x : String}
    {v : N.Val} (hfind : sig.find x = none) (hvar : x ≠ "eo::var") (hI : I x = some v) :
    Rel L (Δ.bind x .const) (ρ.bind x (.val v)) I σ where
  unbound y hy := by
    by_cases hyx : y = x
    · simp [Locals.bind, hyx] at hy
    · simp only [Locals.bind, hyx, ite_false] at hy
      simp [SmtLib.Env.bind, hyx, h.unbound y hy]
  declared y hy := by
    by_cases hyx : y = x
    · subst hyx
      exact ⟨⟨v, by simp [SmtLib.Env.bind], hI⟩, hfind, hvar⟩
    · simp only [Locals.bind, hyx, ite_false] at hy
      simpa [SmtLib.Env.bind, hyx] using h.declared y hy
  bound y ty hy := by
    by_cases hyx : y = x
    · simp [Locals.bind, hyx] at hy
    · simp only [Locals.bind, hyx, ite_false] at hy
      simpa [SmtLib.Env.bind, hyx] using h.bound y ty hy
  sigFree := h.sigFree

theorem declared_some {Δ : Locals} {x : String} {s : Sexp} {name : String} {ty : Term}
    (h : declared sig Δ x s = some (name, ty)) :
    SmtLib.symbolName x = some name ∧ Δ name = none ∧ sig.find name = none ∧
      name ≠ "eo::var" ∧ readSort sig s = some ty := by
  simp only [declared, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, h⟩ := h
  split at h
  · simp at h
  · rename_i hc
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨t, ht, rfl, rfl⟩ := h
    simp only [Option.isSome_iff_ne_none, ne_eq, not_or, Decidable.not_not] at hc
    refine ⟨hn, hc.1, hc.2.1, ?_, ht⟩
    rintro rfl
    exact hc.2.2 (by simp)

theorem sorted_cons (J : String → N.Val) (c : String × Term) (cs : List (String × Term)) :
    Cpc.Sorted N (c :: cs) J ↔
      (∃ s, N.sort c.2 = some s ∧ N.inSort s (J c.1)) ∧ Cpc.Sorted N cs J := by
  simp [Cpc.Sorted]

/-- A declaration, as both definitions read it. -/
theorem declare_agrees (L : Link N sig) (J : String → N.Val) {I : String → Option N.Val}
    {ρ : SmtLib.Env L.smt} {name : String} {ty : Term} {s : Sexp} {p : Problem}
    {rest : List Sexp} (hs : readSort sig s = some ty)
    (ih : ((SmtLib.problemMeaning L.smt J (ρ.bind name (.val (J name))) rest).isSome ↔
        ∀ c ∈ p.consts, (N.sort c.2).isSome) ∧
      ∀ r, SmtLib.problemMeaning L.smt J (ρ.bind name (.val (J name))) rest = some r →
        (r.sorted ↔ Cpc.Sorted N p.consts J) ∧
        r.assertions = p.assertions.map (Cpc.value N sig I .empty))
    (m : Option (SmtLib.Reading L.smt))
    (hm : m = (do
      let ty ← L.sort s
      let r ← SmtLib.problemMeaning L.smt J (ρ.bind name (.val (J name))) rest
      some { r with sorted := N.inSort ty (J name) ∧ r.sorted })) :
    (m.isSome ↔ ∀ c ∈ (name, ty) :: p.consts, (N.sort c.2).isSome) ∧
      ∀ r, m = some r →
        (r.sorted ↔ Cpc.Sorted N ((name, ty) :: p.consts) J) ∧
        r.assertions = p.assertions.map (Cpc.value N sig I .empty) := by
  rw [L.sort_eq s ty hs] at hm
  subst hm
  have hiff : (∀ c ∈ (name, ty) :: p.consts, (N.sort c.2).isSome) ↔
      (N.sort ty).isSome ∧ ∀ c ∈ p.consts, (N.sort c.2).isSome := by
    simp
  refine ⟨?_, ?_⟩
  · rw [hiff, ← ih.1]
    cases N.sort ty <;>
      cases SmtLib.problemMeaning L.smt J (ρ.bind name (.val (J name))) rest <;> simp
  · intro r hr
    cases hsort : N.sort ty with
    | none => simp [hsort] at hr
    | some S =>
      cases hrest : SmtLib.problemMeaning L.smt J (ρ.bind name (.val (J name))) rest with
      | none => simp [hsort, hrest] at hr
      | some r' =>
        simp only [hsort, hrest, Option.bind_eq_bind, Option.bind_some,
          Option.some.injEq] at hr
        subst hr
        obtain ⟨hsorted, hass⟩ := ih.2 r' hrest
        refine ⟨?_, hass⟩
        rw [sorted_cons, ← hsorted, hsort]
        simp

/--
Under environments that agree, a problem the reader reads has a meaning exactly
when the sorts of its declarations denote, and then its symbols are sorted, and
its assertions have values, exactly as the reading's are.
-/
theorem readProblemIn_agrees (L : Link N sig) (J : String → N.Val) {I : String → Option N.Val} :
    ∀ (cmds : List Sexp) {Δ : Locals} {ρ : SmtLib.Env L.smt} {p : Problem},
      readProblemIn sig Δ cmds = some p → Rel L Δ ρ I .empty →
      (∀ c ∈ p.consts, I c.1 = some (J c.1)) →
      ((SmtLib.problemMeaning L.smt J ρ cmds).isSome ↔ ∀ c ∈ p.consts, (N.sort c.2).isSome) ∧
      ∀ r, SmtLib.problemMeaning L.smt J ρ cmds = some r →
        (r.sorted ↔ Cpc.Sorted N p.consts J) ∧
        r.assertions = p.assertions.map (Cpc.value N sig I .empty) := by
  intro cmds
  induction cmds with
  | nil => intro _ _ _ h; simp [readProblemIn] at h
  | cons cmd rest ih =>
    intro Δ ρ p h hr hJ
    unfold readProblemIn at h
    split at h
    · simp at h
    · rename_i heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, -⟩ := heq
      simp only [Option.some.injEq] at h
      subst h
      simp [SmtLib.problemMeaning, Cpc.Sorted]
    · rename_i x s rest' heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨name, ty⟩, hd, p', hp', h⟩ := h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hx, hΔ, hfind, hvar, hs⟩ := declared_some hd
      have hI : I name = some (J name) := hJ (name, ty) (by simp)
      exact declare_agrees L J hs
        (ih hp' (hr.bindConst hfind hvar hI) fun c hc => hJ c (by simp [hc])) _
        (by simp [SmtLib.problemMeaning, hx, hr.unbound name hΔ])
    · rename_i x s rest' heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨name, ty⟩, hd, p', hp', h⟩ := h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hx, hΔ, hfind, hvar, hs⟩ := declared_some hd
      have hI : I name = some (J name) := hJ (name, ty) (by simp)
      exact declare_agrees L J hs
        (ih hp' (hr.bindConst hfind hvar hI) fun c hc => hJ c (by simp [hc])) _
        (by simp [SmtLib.problemMeaning, SmtLib.sorts, hx, hr.unbound name hΔ])
    · rename_i F rest' heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨t, ht, p', hp', h⟩ := h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hsome, hr'⟩ := ih hp' hr hJ
      simp only [SmtLib.problemMeaning, Option.bind_eq_bind]
      refine ⟨?_, ?_⟩
      · rw [← hsome]
        cases SmtLib.problemMeaning L.smt J ρ rest <;> simp
      · intro r hr''
        cases hm : SmtLib.problemMeaning L.smt J ρ rest with
        | none => simp [hm] at hr''
        | some r' =>
          simp only [hm, Option.bind_some, Option.some.injEq] at hr''
          subst hr''
          obtain ⟨hsorted, hass⟩ := hr' r' hm
          exact ⟨hsorted, by simp [hass, readExpr_agrees L F ht hr]⟩
    · rename_i c tail rest' h1 h2 h3 h4 heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      split at h
      · rename_i hc
        have hmeaning : SmtLib.problemMeaning L.smt J ρ (.expr (.atom c :: tail) :: rest) =
            SmtLib.problemMeaning L.smt J ρ rest := by
          simp only [SmtLib.skippedCommands, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> simp [SmtLib.problemMeaning, SmtLib.skippedCommands]
        rw [hmeaning]
        exact ih h hr hJ
      · simp at h
    · simp at h

/-- The reader declares no symbol that the signature has. -/
theorem readProblemIn_fresh : ∀ (cmds : List Sexp) {Δ : Locals} {p : Problem},
    readProblemIn sig Δ cmds = some p → ∀ c ∈ p.consts, sig.find c.1 = none := by
  intro cmds
  induction cmds with
  | nil => intro _ _ h; simp [readProblemIn] at h
  | cons cmd rest ih =>
    intro Δ p h
    unfold readProblemIn at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h
      subst h
      simp
    all_goals
      first
      | (simp at h; done)
      | (rename_i heq
         simp only [List.cons.injEq] at heq
         obtain ⟨rfl, rfl⟩ := heq
         first
         | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨⟨name, ty⟩, hd, p', hp', rfl⟩ := h
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact (declared_some hd).2.2.1
            · exact ih hp' c hc)
         | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨_, _, p', hp', rfl⟩ := h
            exact fun c hc => ih hp' c hc)
         | (split at h
            · exact ih h
            · simp at h))

/-! ## The theorems -/

/--
Under every interpretation `J` of the problem's symbols, the problem has a
meaning exactly when the sorts of its declarations denote, and then `J` sorts
its symbols, and its assertions have values, exactly as the reading's terms
are sorted and valued.
-/
theorem readProblem_agrees (L : Link N sig) {problem : List Sexp} {p : Problem}
    (hp : readProblem sig problem = some p) (J : String → N.Val) :
    ((SmtLib.problemMeaning L.smt J .empty problem).isSome ↔
        ∀ c ∈ p.consts, (N.sort c.2).isSome) ∧
      ∀ r, SmtLib.problemMeaning L.smt J .empty problem = some r →
        (r.sorted ↔ Cpc.Sorted N p.consts J) ∧
        r.assertions = p.assertions.map (Cpc.value N sig (Cpc.interp N p.consts J) .empty) := by
  have hfresh := readProblemIn_fresh problem hp
  refine readProblemIn_agrees L J problem hp ⟨?_, ?_, ?_, ?_⟩ ?_
  · intro _ _
    rfl
  · intro _ h
    simp [Locals.empty] at h
  · intro _ _ h
    simp [Locals.empty] at h
  · intro c hc
    simp only [Cpc.interp, List.mem_map, Prod.exists, exists_and_right, exists_eq_right,
      ite_eq_right_iff, reduceCtorEq, imp_false]
    rintro ⟨ty, hmem⟩
    have := hfresh _ hmem
    simp_all
  · intro c hc
    have : c.1 ∈ p.consts.map (·.1) := List.mem_map_of_mem hc
    simp [Cpc.interp, this]

/--
**A problem the reader reads is satisfiable, as SMT-LIB defines it, exactly
when its terms are, as the signature's model values them.**
-/
theorem satisfiable_iff (L : Link N sig) {problem : List Sexp} {p : Problem}
    (hp : readProblem sig problem = some p) :
    SmtLib.Satisfiable L.smt problem ↔ Cpc.SatisfiableTerms N sig p.consts p.assertions := by
  constructor
  · rintro ⟨J, r, hm, hs, hall⟩
    obtain ⟨hsorted, hass⟩ := (readProblem_agrees L hp J).2 r hm
    refine ⟨J, hsorted.mp hs, fun t ht => hall _ ?_⟩
    rw [hass]
    exact List.mem_map_of_mem ht
  · rintro ⟨J, hs, hall⟩
    obtain ⟨h1, h2⟩ := readProblem_agrees L hp J
    obtain ⟨r, hm⟩ := Option.isSome_iff_exists.mp (h1.mpr fun c hc => by
      obtain ⟨S, hS, -⟩ := hs c hc
      simp [hS])
    obtain ⟨hsorted, hass⟩ := h2 r hm
    refine ⟨J, r, hm, hsorted.mpr hs, fun v hv => ?_⟩
    rw [hass] at hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    exact hall t ht

/--
**A problem the reader reads is unsatisfiable, as SMT-LIB defines it, exactly
when its terms are refuted, as `Noesis.Cpc` says of a proof's assumptions.**
This is the third fact of the theorem a checker given the problem should have.
-/
theorem unsatisfiable_iff (L : Link N sig) {problem : List Sexp} {p : Problem}
    (hp : readProblem sig problem = some p) :
    SmtLib.Unsatisfiable L.smt problem ↔ Cpc.RefutedTerms N sig p.consts p.assertions := by
  rw [SmtLib.Unsatisfiable, Cpc.RefutedTerms, satisfiable_iff L hp]
  constructor
  · rintro ⟨hall, hns⟩
    refine ⟨?_, ?_, hns⟩
    · obtain ⟨r, hm, -⟩ := hall fun _ => N.true
      exact (readProblem_agrees L hp fun _ => N.true).1.mp (by rw [hm]; rfl)
    · intro J hs t ht
      obtain ⟨r, hm, hdef⟩ := hall J
      obtain ⟨hsorted, hass⟩ := (readProblem_agrees L hp J).2 r hm
      exact hdef (hsorted.mpr hs) _ (by rw [hass]; exact List.mem_map_of_mem ht)
  · rintro ⟨hsorts, hdef, hns⟩
    refine ⟨fun J => ?_, hns⟩
    obtain ⟨h1, h2⟩ := readProblem_agrees L hp J
    obtain ⟨r, hm⟩ := Option.isSome_iff_exists.mp (h1.mpr hsorts)
    refine ⟨r, hm, fun hs v hv => ?_⟩
    obtain ⟨hsorted, hass⟩ := h2 r hm
    rw [hass] at hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    exact hdef J (hsorted.mp hs) t ht

end Noesis.Problem
