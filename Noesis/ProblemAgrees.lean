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

/-- A nil terminator this reader accepts mentions no parameter, so nothing is inferred for it. -/
theorem inferNil_of_assocOk {attr : Option Attr} {n : Nat} (h : assocOk sig attr n)
    (c : String) (ts : List Term) : sig.inferNil c ts attr = some attr := by
  match attr with
  | none | some .rightAssoc | some .leftAssoc => rfl
  | some (.rightAssocNil nil) | some (.leftAssocNil nil) =>
    simp only [assocOk, Bool.and_eq_true] at h
    have hg : nil.isGround = true := by cases nil <;> simp_all [atomNil, Term.isGround]
    simp [Scope.inferNil, Scope.nilFor, hg]
  | some (.chainable _) | some (.pairwise _) | some (.argList _) | some (.binder _) =>
    simp [assocOk] at h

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
        have hc' : SigConst sig c' a' :=
          ⟨find_of_declHead hhead, hok.resolve_left (by omega) |>.2.1,
            notBinder_of_assocOk (hok.resolve_left (by omega)).2.2⟩
        have hlen := (hok.resolve_left (by omega)).2.2
        rw [hhead] at h
        dsimp only at h
        rw [inferNil_of_assocOk hlen] at h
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

/-! ## Variables a term does not mention -/

/-- `σ` and `σ'` give the same value to every variable `t` mentions. -/
def Agree (t : Term) (σ σ' : Cpc.Assignment N) : Prop :=
  ∀ x ty, mentions x ty t = true → σ x ty = σ' x ty

theorem Agree.bind {t : Term} {σ σ' : Cpc.Assignment N} (h : Agree t σ σ') (x : String)
    (ty : Term) (v : N.Val) : Agree t (σ.bind x ty v) (σ'.bind x ty v) := by
  intro y ty' hm
  simp only [Cpc.Assignment.bind]
  split
  · rfl
  · exact h y ty' hm

theorem Agree.left {f a : Term} {σ σ' : Cpc.Assignment N} (h : Agree (.app f a) σ σ') :
    Agree f σ σ' := fun x ty hm => h x ty (by simp [mentions, hm])

theorem Agree.right {f a : Term} {σ σ' : Cpc.Assignment N} (h : Agree (.app f a) σ σ') :
    Agree a σ σ' := fun x ty hm => h x ty (by simp [mentions, hm])

/-- `σ` with `x` of type `ty` bound agrees with `σ` on a term that does not mention it. -/
theorem agree_bind_of_not_mentions {t : Term} {x : String} {ty : Term}
    (h : mentions x ty t = false) (σ : Cpc.Assignment N) (v : N.Val) :
    Agree t σ (σ.bind x ty v) := by
  intro y ty' hm
  simp only [Cpc.Assignment.bind]
  split
  · rename_i hy
    obtain ⟨rfl, rfl⟩ := hy
    simp [hm] at h
  · rfl

theorem quantify_congr (u : Bool) {B : Cpc.Assignment N → Option N.Val} {t : Term}
    (hB : ∀ σ σ', Agree t σ σ' → B σ = B σ') :
    ∀ (xs : List (String × Term)) {σ σ' : Cpc.Assignment N}, Agree t σ σ' →
      Cpc.quantify N u B σ xs = Cpc.quantify N u B σ' xs
  | [], σ, σ', h => hB σ σ' h
  | (x, ty) :: rest, σ, σ', h => by
    have hq : ∀ v, Cpc.quantify N u B (σ.bind x ty v) rest =
        Cpc.quantify N u B (σ'.bind x ty v) rest :=
      fun v => quantify_congr u hB rest (h.bind x ty v)
    simp only [Cpc.quantify, hq]

/-- A term has the same value under two assignments that agree on the variables it mentions. -/
theorem value_congr {I : String → Option N.Val} (σ : Cpc.Assignment N) (t : Term) :
    ∀ σ', Agree t σ σ' → Cpc.value N sig I σ t = Cpc.value N sig I σ' t := by
  refine Cpc.value.induct N sig
    (fun σ t => ∀ σ', Agree t σ σ' → Cpc.value N sig I σ t = Cpc.value N sig I σ' t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ σ t
  · intro σ x ty σ' h
    simpa [Cpc.value] using h x ty (by simp [mentions])
  all_goals try (intros; simp [Cpc.value]; done)
  · intro σ q vars body u cons nil hshape hq ih σ' h
    rw [Cpc.value.eq_8, Cpc.value.eq_8, hq, hshape]
    simp only [Option.bind_eq_bind]
    cases Cpc.binderList cons nil vars with
    | none => rfl
    | some xs =>
      simp only [Option.bind_some]
      exact quantify_congr u (fun σ1 σ2 h' => ih σ1 σ2 h') xs h.right
  · intro σ q vars body hnot ihv ihb σ' h
    have hcase : ∀ σ'', Cpc.value N sig I σ'' (.app (.app (.const q) vars) body) = (do
        let f ← Cpc.constValue N I q
        let g ← N.apply f (← Cpc.value N sig I σ'' vars)
        N.apply g (← Cpc.value N sig I σ'' body)) := by
      intro σ''
      rw [Cpc.value.eq_8]
      split
      · rename_i hq hshape
        exact (hnot _ _ _ hq hshape).elim
      · rfl
    rw [hcase, hcase, ihv σ' h.left.right, ihb σ' h.right]
  · intro σ f a hnot ihf iha σ' h
    rw [Cpc.value.eq_9 _ _ _ _ _ _ hnot, Cpc.value.eq_9 _ _ _ _ _ _ hnot, ihf σ' h.left,
      iha σ' h.right]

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
  /-- A name a `let` bound stands for the value its term has. -/
  letBound : ∀ x t, Δ x = some (.term t) →
    ∃ g, ρ x = some (.fn 0 g) ∧ g [] = Cpc.value N sig I σ t
  sigFree : SigFree sig I

/-- What another name stands for once a quantifier binds `x`. -/
theorem bindVar_cases {Δ : Locals} {x y : String} {ty : Term} (hyx : y ≠ x)
    {l : Option Local} (h : Δ.bindVar x ty y = l) :
    (l = none → Δ y = none) ∧ (l = some .const → Δ y = some .const) ∧
    (∀ ty', l = some (.var ty') → Δ y = some (.var ty')) ∧
    (∀ t, l = some (.term t) → Δ y = some (.term t) ∧ mentions x ty t = false) := by
  simp only [Locals.bindVar, hyx, ite_false] at h
  subst h
  cases hΔ : Δ y with
  | none => simp
  | some l =>
    cases l with
    | term t => cases hm : mentions x ty t <;> simp [hm]
    | _ => simp

theorem Rel.bindVar {L : Link N sig} {Δ : Locals} {ρ : SmtLib.Env L.smt}
    {I : String → Option N.Val} {σ : Cpc.Assignment N} (h : Rel L Δ ρ I σ)
    (x : String) (ty : Term) (v : N.Val) :
    Rel L (Δ.bindVar x ty) (ρ.bind x (.val v)) I (σ.bind x ty v) where
  unbound y hy := by
    by_cases hyx : y = x
    · simp [Locals.bindVar, hyx] at hy
    · simp [SmtLib.Env.bind, hyx, h.unbound y ((bindVar_cases hyx hy).1 rfl)]
  declared y hy := by
    by_cases hyx : y = x
    · simp [Locals.bindVar, hyx] at hy
    · simpa [SmtLib.Env.bind, hyx] using h.declared y ((bindVar_cases hyx hy).2.1 rfl)
  bound y ty' hy := by
    by_cases hyx : y = x
    · subst hyx
      simp only [Locals.bindVar, ite_true, Option.some.injEq, Local.var.injEq] at hy
      subst hy
      exact ⟨v, by simp [SmtLib.Env.bind], by simp [Cpc.Assignment.bind]⟩
    · obtain ⟨w, hρ, hσ⟩ := h.bound y ty' ((bindVar_cases hyx hy).2.2.1 ty' rfl)
      exact ⟨w, by simp [SmtLib.Env.bind, hyx, hρ], by simp [Cpc.Assignment.bind, hyx, hσ]⟩
  letBound y t hy := by
    by_cases hyx : y = x
    · simp [Locals.bindVar, hyx] at hy
    · obtain ⟨hΔ, hm⟩ := (bindVar_cases hyx hy).2.2.2 t rfl
      obtain ⟨g, hρ, hg⟩ := h.letBound y t hΔ
      refine ⟨g, by simp [SmtLib.Env.bind, hyx, hρ], ?_⟩
      rw [hg]
      exact value_congr σ t _ (agree_bind_of_not_mentions hm σ v)
  sigFree := h.sigFree

/-- A name a `let` binds stands for the value of its term in both. -/
theorem Rel.bindTerm {L : Link N sig} {Δ : Locals} {ρ : SmtLib.Env L.smt}
    {I : String → Option N.Val} {σ : Cpc.Assignment N} (h : Rel L Δ ρ I σ)
    (x : String) (t : Term) (g : List N.Val → Option N.Val)
    (hg : g [] = Cpc.value N sig I σ t) :
    Rel L (Δ.bind x (.term t)) (ρ.bind x (.fn 0 g)) I σ where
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
  bound y ty hy := by
    by_cases hyx : y = x
    · simp [Locals.bind, hyx] at hy
    · simp only [Locals.bind, hyx, ite_false] at hy
      simpa [SmtLib.Env.bind, hyx] using h.bound y ty hy
  letBound y t' hy := by
    by_cases hyx : y = x
    · subst hyx
      simp only [Locals.bind, ite_true, Option.some.injEq, Local.term.injEq] at hy
      subst hy
      exact ⟨g, by simp [SmtLib.Env.bind], hg⟩
    · simp only [Locals.bind, hyx, ite_false] at hy
      simpa [SmtLib.Env.bind, hyx] using h.letBound y t' hy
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
        | term t' =>
          simp only [hΔ, Option.some.injEq] at h
          subst h
          obtain ⟨g, hρ, hg⟩ := hr.letBound x t' hΔ
          simp [hρ, hg]
        | captured => simp [hΔ] at h
  | .expr (.atom f :: arg :: args), Δ, ρ, I, σ, t, h, hr => by
    by_cases hl : f = "let"
    · subst hl
      match arg, args with
      | .expr bindings, [body] =>
        simp only [readExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨tbs, hbs, hbody⟩ := h
        obtain ⟨es, hes, hrel⟩ := readBindings_agrees L bindings hbs hr
        simp only [SmtLib.denote, hes, Option.bind_eq_bind, Option.bind_some]
        exact readExpr_agrees L body hbody (hrel hr)
      | .atom _, _ => simp [readExpr, SmtLib.symbolName, SmtLib.reservedWords] at h
      | .expr _, [] => simp [readExpr, SmtLib.symbolName, SmtLib.reservedWords] at h
      | .expr _, _ :: _ :: _ => simp [readExpr, SmtLib.symbolName, SmtLib.reservedWords] at h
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
    · rw [readExpr.eq_5 _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)
        (by intros; simp_all)] at h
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
        | term _ => simp [hΔ] at h
        | captured => simp [hΔ] at h
  | .expr [], _, _, _, _, _, h, _ => by simp [readExpr] at h
  | .expr [.atom _], _, _, _, _, _, h, _ => by simp [readExpr] at h
  | .expr (.expr _ :: _), _, _, _, _, _, h, _ => by simp [readExpr] at h

/-- A `let`'s bindings: each name stands, in both, for the value of its term. -/
theorem readBindings_agrees (L : Link N sig) : ∀ (bs : List Sexp) {Δ : Locals}
    {ρ : SmtLib.Env L.smt} {I : String → Option N.Val} {σ : Cpc.Assignment N}
    {tbs : List (String × Term)},
    readBindings sig Δ bs = some tbs → Rel L Δ ρ I σ →
    ∃ es, SmtLib.letBindings L.smt ρ bs = some es ∧
      ∀ {Δ' : Locals} {ρ' : SmtLib.Env L.smt}, Rel L Δ' ρ' I σ →
        Rel L (Δ'.bindTerms tbs) (ρ'.bindEntries es) I σ
  | [], _, _, _, _, tbs, h, _ => by
    simp only [readBindings, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, fun hr' => hr'⟩
  | .expr [.atom y, e] :: rest, Δ, ρ, I, σ, tbs, h, hr => by
    simp only [readBindings, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨name, hy, t, ht, tbs', hrest, rfl⟩ := h
    obtain ⟨es, hes, hrel⟩ := readBindings_agrees L rest hrest hr
    refine ⟨(name, .fn 0 fun _ => SmtLib.denote L.smt ρ e) :: es, ?_, ?_⟩
    · simp [SmtLib.letBindings, hy, hes]
    · intro Δ' ρ' hr'
      exact hrel (hr'.bindTerm name t _ (readExpr_agrees L e ht hr))
  | .atom _ :: _, _, _, _, _, _, h, _ => by simp [readBindings] at h
  | .expr [] :: _, _, _, _, _, _, h, _ => by simp [readBindings] at h
  | .expr [_] :: _, _, _, _, _, _, h, _ => by simp [readBindings] at h
  | .expr [.expr _, _] :: _, _, _, _, _, _, h, _ => by simp [readBindings] at h
  | .expr (_ :: _ :: _ :: _) :: _, _, _, _, _, _, h, _ => by simp [readBindings] at h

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
  letBound y t hy := by
    by_cases hyx : y = x
    · simp [Locals.bind, hyx] at hy
    · simp only [Locals.bind, hyx, ite_false] at hy
      simpa [SmtLib.Env.bind, hyx] using h.letBound y t hy
  sigFree := h.sigFree

theorem declared_some {Δ : Locals} {x : String} {sort : Option Term} {name : String}
    {ty : Term} (h : declared sig Δ x sort = some (name, ty)) :
    SmtLib.symbolName x = some name ∧ Δ name = none ∧ sig.find name = none ∧
      name ≠ "eo::var" ∧ sort = some ty := by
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

/-! ## Function sorts -/

theorem rightNest_arrow (t : Term) (ts : List Term) (ty : Term) :
    rightNest "->" (t :: ts ++ [ty]) = app2 "->" t (rightNest "->" (ts ++ [ty])) := by
  cases ts <;> rfl

theorem allSome_cons_isSome {α : Type} (o : Option α) (os : List (Option α)) :
    (allSome (o :: os)).isSome ↔ o.isSome ∧ (allSome os).isSome := by
  cases o with
  | none => simp [allSome]
  | some v => cases h : allSome os <;> simp [allSome, h]

/-- Each sort of a `declare-fun`'s arguments is the sort its term denotes. -/
theorem sorts_eq (L : Link N sig) : ∀ {args : List Sexp} {tys : List Term},
    readSorts sig args = some tys → SmtLib.sorts L.smt args = allSome (tys.map N.sort)
  | [], tys, h => by
    simp only [readSorts, Option.some.injEq] at h
    subst h
    rfl
  | a :: as, tys, h => by
    simp only [readSorts, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨t, ht, ts, hts, rfl⟩ := h
    simp only [SmtLib.sorts, Link.smt, L.sort_eq a t ht, sorts_eq L hts, List.map_cons, allSome]

/-- `(-> S1 (-> … S))` denotes a sort exactly when each of its sorts does. -/
theorem arrow_isSome (L : Link N sig) (ty : Term) : ∀ tys : List Term,
    (N.sort (rightNest "->" (tys ++ [ty]))).isSome ↔
      (allSome (tys.map N.sort)).isSome ∧ (N.sort ty).isSome
  | [] => by simp [rightNest, allSome]
  | t :: ts => by
    rw [rightNest_arrow, L.arrow_sort, arrow_isSome L ty ts, List.map_cons, allSome_cons_isSome,
      and_assoc]

/-- `f`, applied one at a time to values of the sorts `ss`, gives a value of sort `s`. -/
def Curried (f : N.Val) (ss : List N.Ty) (s : N.Ty) : Prop :=
  ∀ vs : List N.Val, vs.length = ss.length → (∀ p ∈ ss.zip vs, N.inSort p.1 p.2) →
    ∃ w, applyAllV N f vs = some w ∧ N.inSort s w

theorem applyAllV_cons (f v : N.Val) (vs : List N.Val) :
    applyAllV N f (v :: vs) = (N.apply f v).bind fun g => applyAllV N g vs := by
  have h : applyAllV N f (v :: vs) = applyAllO N (N.apply f v) (vs.map some) := rfl
  rw [h]
  cases N.apply f v with
  | none => exact applyAllO_none N _
  | some g => rfl

theorem curried_nil (f : N.Val) (s : N.Ty) : Curried f [] s ↔ N.inSort s f := by
  constructor
  · intro h
    obtain ⟨w, hw, hs⟩ := h [] rfl (by simp)
    simp only [applyAllV, List.map_nil, applyAllO, List.foldl_nil, Option.some.injEq] at hw
    subst hw
    exact hs
  · intro h vs hl _
    have : vs = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    exact ⟨f, rfl, h⟩

theorem allSome_sorts {ts : List Term} {ss : List N.Ty} (h : allSome (ts.map N.sort) = some ss) :
    ∀ s ∈ ss, ∃ t, N.sort t = some s := by
  intro s hs
  have hmem : some s ∈ ts.map N.sort := by
    rw [allSome_some h]
    exact List.mem_map_of_mem hs
  obtain ⟨t, -, ht⟩ := List.mem_map.mp hmem
  exact ⟨t, ht⟩

/-- A value of each sort, which `nonempty` gives. -/
theorem witnesses (L : Link N sig) : ∀ ss : List N.Ty, (∀ s ∈ ss, ∃ t, N.sort t = some s) →
    ∃ vs : List N.Val, vs.length = ss.length ∧ ∀ p ∈ ss.zip vs, N.inSort p.1 p.2
  | [], _ => ⟨[], rfl, by simp⟩
  | s :: ss, h => by
    obtain ⟨t, ht⟩ := h s (by simp)
    obtain ⟨v, hv⟩ := L.nonempty t s ht
    obtain ⟨vs, hl, hvs⟩ := witnesses L ss fun s' hs' => h s' (by simp [hs'])
    refine ⟨v :: vs, by simp [hl], ?_⟩
    intro p hp
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hv
    · exact hvs p hp

theorem zip_cons_sorted {st : N.Ty} {ss : List N.Ty} {v : N.Val} {vs : List N.Val}
    (hv : N.inSort st v) (hvs : ∀ p ∈ ss.zip vs, N.inSort p.1 p.2) :
    ∀ p ∈ (st :: ss).zip (v :: vs), N.inSort p.1 p.2 := by
  intro p hp
  simp only [List.zip_cons_cons, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact hv
  · exact hvs p hp

/--
A function of several arguments is a function of the first whose values are
functions of the rest. This needs a value of each later sort.
-/
theorem curried_cons (L : Link N sig) (f : N.Val) (st : N.Ty) (ss : List N.Ty) (s : N.Ty)
    (hss : ∀ s' ∈ ss, ∃ t, N.sort t = some s') :
    Curried f (st :: ss) s ↔ ∀ v, N.inSort st v → ∃ g, N.apply f v = some g ∧ Curried g ss s := by
  constructor
  · intro h v hv
    obtain ⟨vs, hl, hvs⟩ := witnesses L ss hss
    obtain ⟨w, hw, -⟩ := h (v :: vs) (by simp [hl]) (zip_cons_sorted hv hvs)
    rw [applyAllV_cons] at hw
    cases hg : N.apply f v with
    | none => simp [hg] at hw
    | some g =>
      refine ⟨g, rfl, fun vs' hl' hvs' => ?_⟩
      obtain ⟨w', hw', hs'⟩ := h (v :: vs') (by simp [hl']) (zip_cons_sorted hv hvs')
      rw [applyAllV_cons, hg, Option.bind_some] at hw'
      exact ⟨w', hw', hs'⟩
  · intro h vs hl hvs
    match vs, hl with
    | [], hl => simp at hl
    | v :: vs, hl =>
      have hv : N.inSort st v := hvs (st, v) (by simp)
      obtain ⟨g, hg, hc⟩ := h v hv
      obtain ⟨w, hw, hs⟩ := hc vs (by simpa using hl) (fun p hp => hvs p (by simp [hp]))
      exact ⟨w, by rw [applyAllV_cons, hg, Option.bind_some]; exact hw, hs⟩

/-- A value of `(-> S1 (-> … (-> Sn S)))` is a function from `S1 … Sn` to `S`. -/
theorem arrow_curried (L : Link N sig) {ty : Term} {sty : N.Ty} (hty : N.sort ty = some sty) :
    ∀ (tys : List Term) {ss : List N.Ty} {S : N.Ty} (f : N.Val),
      allSome (tys.map N.sort) = some ss → N.sort (rightNest "->" (tys ++ [ty])) = some S →
      (N.inSort S f ↔ Curried f ss sty)
  | [], ss, S, f, hss, hS => by
    simp only [List.map_nil, allSome, Option.some.injEq] at hss
    subst hss
    simp only [List.nil_append, rightNest, hty, Option.some.injEq] at hS
    subst hS
    exact (curried_nil f sty).symm
  | t :: ts, ss, S, f, hss, hS => by
    cases ht : N.sort t with
    | none => simp [allSome, ht] at hss
    | some st =>
      cases hts : allSome (ts.map N.sort) with
      | none => simp [allSome, ht, hts] at hss
      | some ss' =>
        simp only [List.map_cons, allSome, ht, hts, Option.bind_eq_bind, Option.bind_some,
          Option.some.injEq] at hss
        subst hss
        rw [rightNest_arrow] at hS
        obtain ⟨S', hS'⟩ : ∃ S', N.sort (rightNest "->" (ts ++ [ty])) = some S' :=
          Option.isSome_iff_exists.mp ((arrow_isSome L ty ts).mpr ⟨by simp [hts], by simp [hty]⟩)
        have ih : ∀ g, N.inSort S' g ↔ Curried g ss' sty := fun g =>
          arrow_curried L hty ts g hts hS'
        rw [L.arrow_inSort t _ st S' S f ht hS' hS, curried_cons L f st ss' sty (allSome_sorts hts)]
        simp only [ih]

/-- SMT-LIB's function of several arguments, applied at once, is the curried one. -/
theorem hasFunctionSort_iff (L : Link N sig) {f : N.Val} {ss : List N.Ty} {s : N.Ty}
    (hne : ss ≠ []) : SmtLib.hasFunctionSort L.smt f ss s ↔ Curried f ss s := by
  have hvne : ∀ vs : List N.Val, vs.length = ss.length → vs ≠ [] := by
    rintro vs hl rfl
    exact hne (List.eq_nil_of_length_eq_zero (by simpa using hl.symm))
  constructor
  · intro h vs hl hvs
    obtain ⟨w, hw, hs⟩ := h vs hl hvs
    exact ⟨w, by rw [← L.apply_eq f vs (hvne vs hl)]; exact hw, hs⟩
  · intro h vs hl hvs
    obtain ⟨w, hw, hs⟩ := h vs hl hvs
    exact ⟨w, (L.apply_eq f vs (hvne vs hl)).trans hw, hs⟩

/-! ## Declarations -/

/--
A declaration, as both definitions read it. `K` is what SMT-LIB reads of its
sorts, and `P k` says that the symbol has them.
-/
theorem declare_agrees (L : Link N sig) (J : String → N.Val) {I : String → Option N.Val}
    {ρ : SmtLib.Env L.smt} {name : String} {ty : Term} {p : Problem} {rest : List Sexp}
    {α : Type} (K : Option α) (P : α → Prop)
    (hK : K.isSome ↔ (N.sort ty).isSome)
    (hP : ∀ k S, K = some k → N.sort ty = some S → (P k ↔ N.inSort S (J name)))
    (ih : ((SmtLib.problemMeaning L.smt J (ρ.bind name (.val (J name))) rest).isSome ↔
        ∀ c ∈ p.consts, (N.sort c.2).isSome) ∧
      ∀ r, SmtLib.problemMeaning L.smt J (ρ.bind name (.val (J name))) rest = some r →
        (r.sorted ↔ Cpc.Sorted N p.consts J) ∧
        r.assertions = p.assertions.map (Cpc.value N sig I .empty))
    (m : Option (SmtLib.Reading L.smt))
    (hm : m = (do
      let k ← K
      let r ← SmtLib.problemMeaning L.smt J (ρ.bind name (.val (J name))) rest
      some { r with sorted := P k ∧ r.sorted })) :
    (m.isSome ↔ ∀ c ∈ (name, ty) :: p.consts, (N.sort c.2).isSome) ∧
      ∀ r, m = some r →
        (r.sorted ↔ Cpc.Sorted N ((name, ty) :: p.consts) J) ∧
        r.assertions = p.assertions.map (Cpc.value N sig I .empty) := by
  subst hm
  have hiff : (∀ c ∈ (name, ty) :: p.consts, (N.sort c.2).isSome) ↔
      (N.sort ty).isSome ∧ ∀ c ∈ p.consts, (N.sort c.2).isSome := by
    simp
  refine ⟨?_, ?_⟩
  · rw [hiff, ← ih.1, ← hK]
    cases K <;>
      cases SmtLib.problemMeaning L.smt J (ρ.bind name (.val (J name))) rest <;> simp
  · intro r hr
    cases hk : K with
    | none => simp [hk] at hr
    | some k =>
      cases hrest : SmtLib.problemMeaning L.smt J (ρ.bind name (.val (J name))) rest with
      | none => simp [hk, hrest] at hr
      | some r' =>
        simp only [hk, hrest, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hr
        subst hr
        obtain ⟨hsorted, hass⟩ := ih.2 r' hrest
        obtain ⟨S, hS⟩ : ∃ S, N.sort ty = some S :=
          Option.isSome_iff_exists.mp (hK.mp (by simp [hk]))
        refine ⟨?_, hass⟩
        rw [sorted_cons, ← hsorted, hP k S hk hS]
        simp [hS]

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
      exact declare_agrees L J (L.sort s) (fun k => N.inSort k (J name))
        (by rw [L.sort_eq s ty hs])
        (fun k S hk hS => by
          rw [L.sort_eq s ty hs, hS, Option.some.injEq] at hk
          subst hk
          rfl)
        (ih hp' (hr.bindConst hfind hvar hI) fun c hc => hJ c (by simp [hc])) _
        (by simp [SmtLib.problemMeaning, hx, hr.unbound name hΔ])
    · rename_i x args s rest' heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨name, ty⟩, hd, p', hp', h⟩ := h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hx, hΔ, hfind, hvar, hs⟩ := declared_some hd
      have hI : I name = some (J name) := hJ (name, ty) (by simp)
      simp only [funSort, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at hs
      obtain ⟨tys, htys, ty0, hty0, rfl⟩ := hs
      refine declare_agrees L J
        (do let ss ← SmtLib.sorts L.smt args; let st ← L.sort s; some (ss, st))
        (fun k => if k.1 = [] then N.inSort k.2 (J name)
          else SmtLib.hasFunctionSort L.smt (J name) k.1 k.2)
        ?_ ?_ (ih hp' (hr.bindConst hfind hvar hI) fun c hc => hJ c (by simp [hc])) _ ?_
      · rw [sorts_eq L htys, L.sort_eq s ty0 hty0, arrow_isSome L ty0 tys]
        cases allSome (tys.map N.sort) <;> cases N.sort ty0 <;> simp
      · rintro ⟨ss, st⟩ S hk hS
        rw [sorts_eq L htys, L.sort_eq s ty0 hty0] at hk
        cases hss : allSome (tys.map N.sort) with
        | none => simp [hss] at hk
        | some ss' =>
          cases hst : N.sort ty0 with
          | none => simp [hss, hst] at hk
          | some st' =>
            simp only [hss, hst, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
              Prod.mk.injEq] at hk
            obtain ⟨h1, h2⟩ := hk
            subst h1 h2
            show (if ss' = [] then _ else _) ↔ _
            rw [arrow_curried L hst tys (J name) hss hS]
            by_cases hnil : ss' = []
            · subst hnil
              simp [curried_nil]
            · simp only [hnil, ite_false]
              exact hasFunctionSort_iff L hnil
      · simp only [SmtLib.problemMeaning, hx, hr.unbound name hΔ, Option.bind_eq_bind,
          Option.bind_some, Option.isSome_none, Bool.false_eq_true, ite_false]
        cases SmtLib.sorts L.smt args <;> cases L.sort s <;> rfl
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
  refine readProblemIn_agrees L J problem hp ⟨?_, ?_, ?_, ?_, ?_⟩ ?_
  · intro _ _
    rfl
  · intro _ h
    simp [Locals.empty] at h
  · intro _ _ h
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

/-- Refuting a subset of the assertions refutes the original problem, provided
every assertion is defined in each sorted interpretation of its declarations. -/
theorem unsatisfiable_of_refuted_assumptions (L : Link N sig)
    {problem : List Sexp} {p : Problem} {assumptions : List Term}
    (hp : readProblem sig problem = some p)
    (hsubset : ∀ t ∈ assumptions, t ∈ p.assertions)
    (hdefined : ∀ J, Cpc.Sorted N p.consts J → ∀ t ∈ p.assertions,
      (Cpc.value N sig (Cpc.interp N p.consts J) .empty t).isSome)
    (hrefuted : Cpc.RefutedTerms N sig p.consts assumptions) :
    SmtLib.Unsatisfiable L.smt problem := by
  apply (unsatisfiable_iff L hp).mpr
  refine ⟨hrefuted.1, hdefined, ?_⟩
  rintro ⟨J, hJ, htrue⟩
  exact hrefuted.2.2 ⟨J, hJ, fun t ht => htrue t (hsubset t ht)⟩

end Noesis.Problem
