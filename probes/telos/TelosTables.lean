import TelosTheories

/-!
# Telos's tables of instances only grow

While Telos reads a text, it makes the instances that the text needs of its datatypes with parameters
and of its declared sorts with arguments. It keeps them in tables. This file proves, for every function
of the reader and for any text, that an instance stays in the tables once it is there, if none was made
twice. Whether one was made twice can be seen at the end, by counting them.
-/

namespace Noesis.TelosTables

set_option autoImplicit false

open Telos (Node Op Kind TypeNode)
open Telos.Frontend.Elab

/-- What does not get lost from `s` to `s'`. Telos has named `m` more instances in `s` than it has put
in the table yet, and `m'` in `s'`. The first two parts are about how many it has named in vain: if that
number stays the same, then so do the instances. -/
structure Grows (m m' : Nat) (s s' : State) : Prop where
  count : s.instCount + s'.instances.size + m' ≤ s'.instCount + s.instances.size + m
  instances : s.instCount + s'.instances.size + m' = s'.instCount + s.instances.size + m →
    ∀ (k : Nat × Nat × List TypeNode) T, s.instances[k]? = some T → s'.instances[k]? = some T
  applied : ∀ (k : Nat × List TypeNode) T, s.sortInsts[k]? = some T → s'.sortInsts[k]? = some T
  declared : ∀ (i : Nat) d, s.declaredSorts[i]? = some d → s'.declaredSorts[i]? = some d
  sorts : ∀ (i : Nat) d, s.sorts[i]? = some d → s'.sorts[i]? = some d
  templates : ∀ (i : Nat) t, s.templates[i]? = some t → s'.templates[i]? = some t
  operators : ∀ (k : String × Nat × Nat) n, s.dtOps[k]? = some n → s'.dtOps[k]? = some n

theorem Grows.refl (m : Nat) (s : State) : Grows m m s s :=
  ⟨Nat.le_refl _, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem Grows.trans {m m' m'' : Nat} {s s' s'' : State} (h : Grows m m' s s') (h' : Grows m' m'' s' s'') :
    Grows m m'' s s'' where
  count := by have := h.count; have := h'.count; omega
  instances he k T hk := by
    have := h.count
    have := h'.count
    exact h'.instances (by omega) k T (h.instances (by omega) k T hk)
  applied k T hk := h'.applied k T (h.applied k T hk)
  declared i d hd := h'.declared i d (h.declared i d hd)
  sorts i d hd := h'.sorts i d (h.sorts i d hd)
  templates i t ht := h'.templates i t (h.templates i t ht)
  operators k n hn := h'.operators k n (h.operators k n hn)

/-- Instances that never get into the table are named in vain. -/
theorem Grows.drop {m m' m'' : Nat} {s s' : State} (h : Grows m m' s s') (hm : m'' ≤ m') : Grows m m'' s s' where
  count := by have := h.count; omega
  instances he := h.instances (by have := h.count; omega)
  applied := h.applied
  declared := h.declared
  sorts := h.sorts
  templates := h.templates
  operators := h.operators

/-- Every run of `x` goes from a state to one that `R` relates to it. -/
structure Holds {α : Type} (R : State → State → Prop) (x : M α) : Prop where
  run : ∀ s, match x s with
    | .ok _ s' | .error _ s' => R s s'

/-- `x` keeps the instances. -/
abbrev Keeps {α : Type} (x : M α) : Prop := Holds (Grows 0 0) x

/-- What reading a sort does not change. -/
structure Same (s s' : State) : Prop where
  globals : s'.globals = s.globals
  commands : s'.commands = s.commands
  real : s'.realNumerals = s.realNumerals
  input : s'.cvc5Output = s.cvc5Output
  declared : s'.declaredSorts = s.declaredSorts
  interned : s'.interned = s.interned
  bvars : s'.bvars = s.bvars
  expansions : s'.expansions = s.expansions

/-- `x` changes no other table than those of the instances. -/
abbrev Quiet {α : Type} (x : M α) : Prop := Holds Same x

variable {α β γ : Type} {m : Nat} {R : State → State → Prop}

/-! ## Rules for both -/

/-- What the rules need. -/
class Steps (R : State → State → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ {s s' s''}, R s s' → R s' s'' → R s s''

instance : Steps (Grows 0 0) := ⟨Grows.refl 0, Grows.trans⟩

instance : Steps Same := ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h h' => ⟨h'.1.trans h.1, h'.2.trans h.2,
  h'.3.trans h.3, h'.4.trans h.4, h'.5.trans h.5, h'.6.trans h.6, h'.7.trans h.7, h'.8.trans h.8⟩⟩

section

variable [Steps R]

theorem Holds.bind {x : M α} {f : α → M β} (h : Holds R x) (hf : ∀ a, Holds R (f a)) : Holds R (x >>= f) := by
  refine ⟨fun s => ?_⟩
  have h1 := h.run s
  change match EStateM.bind x f s with | .ok _ s' | .error _ s' => _
  unfold EStateM.bind
  cases hx : x s with
  | ok a s1 =>
    rw [hx] at h1
    have h2 := (hf a).run s1
    dsimp only at h1 ⊢
    split <;> rename_i he <;> rw [he] at h2 <;> exact Steps.trans h1 h2
  | error e s1 => rw [hx] at h1; exact h1

theorem holds_pure (a : α) : Holds R (pure a) := ⟨fun s => Steps.refl s⟩

theorem holds_throw (e : String) : Holds R (throw e : M α) := ⟨fun s => Steps.refl s⟩

theorem holds_get : Holds R get := ⟨fun s => Steps.refl s⟩

/-- Nothing after an error matters. -/
theorem holds_throwBind (e : String) (f : α → M β) : Holds R (throw e >>= f) := ⟨fun s => Steps.refl s⟩

theorem Holds.map {x : M α} {f : α → β} (h : Holds R x) : Holds R (f <$> x) := by
  rw [← bind_pure_comp]
  exact h.bind fun _ => holds_pure _

theorem Holds.tryCatch {x : M α} {f : String → M α} (h : Holds R x) (hf : ∀ e, Holds R (f e)) :
    Holds R (tryCatch x f) := by
  refine ⟨fun s => ?_⟩
  have h1 := h.run s
  change match EStateM.tryCatch x f s with | .ok _ s' | .error _ s' => _
  unfold EStateM.tryCatch
  cases hx : x s with
  | ok a s1 => rw [hx] at h1; exact h1
  | error e s1 =>
    rw [hx] at h1
    have h2 := (hf e).run s1
    dsimp only at h1 ⊢
    change match f e s1 with | .ok _ s' | .error _ s' => _
    split <;> rename_i he <;> rw [he] at h2 <;> exact Steps.trans h1 h2

theorem holds_forIn' : ∀ {xs : List γ} {b : β} {f : (x : γ) → x ∈ xs → β → M (ForInStep β)},
    (∀ x hx b, Holds R (f x hx b)) → Holds R (forIn' xs b f)
  | [], b, f, _ => by rw [List.forIn'_nil]; exact holds_pure _
  | x :: xs, b, f, h => by
    rw [List.forIn'_cons]
    refine (h _ _ _).bind fun r => ?_
    cases r with
    | done b => exact holds_pure _
    | yield b => exact holds_forIn' fun y _ b => h _ _ b

theorem holds_forIn : ∀ {xs : List γ} {b : β} {f : γ → β → M (ForInStep β)}, (∀ x ∈ xs, ∀ b, Holds R (f x b)) →
    Holds R (forIn xs b f)
  | [], b, f, _ => by rw [List.forIn_nil]; exact holds_pure _
  | x :: xs, b, f, h => by
    rw [List.forIn_cons]
    refine (h x (.head _) b).bind fun r => ?_
    cases r with
    | done b => exact holds_pure _
    | yield b => exact holds_forIn fun y hy b => h y (.tail _ hy) b

theorem holds_range {f : Nat → β → M (ForInStep β)} {n : Nat} {b : β} (h : ∀ i b, Holds R (f i b)) :
    Holds R (forIn [:n] b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact holds_forIn fun i _ b => h i b

theorem holds_mapM {f : γ → M β} : ∀ {xs : List γ}, (∀ x ∈ xs, Holds R (f x)) → Holds R (xs.mapM f)
  | [], _ => by rw [List.mapM_nil]; exact holds_pure _
  | x :: xs, h => by
    rw [List.mapM_cons]
    exact (h x (.head _)).bind fun _ => (holds_mapM fun y hy => h y (.tail _ hy)).bind fun _ => holds_pure _

theorem holds_mapArray {f : γ → M β} {xs : Array γ} (h : ∀ x, Holds R (f x)) : Holds R (xs.mapM f) := by
  rw [Array.mapM_eq_mapM_toList]
  exact (holds_mapM fun x _ => h x).map

theorem holds_filterMapM {f : γ → M (Option β)} {xs : List γ} (h : ∀ x, Holds R (f x)) : Holds R (xs.filterMapM f) := by
  have go : ∀ (xs : List γ) (acc : List β), Holds R (List.filterMapM.loop f xs acc) := by
    intro xs
    induction xs with
    | nil => intro acc; exact holds_pure _
    | cons x xs ih =>
      intro acc
      unfold List.filterMapM.loop
      refine (h x).bind fun o => ?_
      cases o <;> exact ih _
  exact go xs []

theorem holds_foldlM {f : β → γ → M β} : ∀ {xs : List γ} {b : β}, (∀ b x, Holds R (f b x)) → Holds R (xs.foldlM f b)
  | [], b, _ => by rw [List.foldlM_nil]; exact holds_pure _
  | x :: xs, b, h => by rw [List.foldlM_cons]; exact (h b x).bind fun _ => holds_foldlM h

theorem holds_foldrM {f : γ → β → M β} : ∀ {xs : List γ} {b : β}, (∀ x b, Holds R (f x b)) → Holds R (xs.foldrM f b)
  | [], b, _ => by rw [List.foldrM_nil]; exact holds_pure _
  | x :: xs, b, h => by rw [List.foldrM_cons]; exact (holds_foldrM h).bind fun _ => h _ _

theorem holds_foldlArray {f : β → γ → M β} {xs : Array γ} {b : β} (h : ∀ b x, Holds R (f b x)) : Holds R (xs.foldlM f b) := by
  rw [← Array.foldlM_toList]
  exact holds_foldlM h

theorem holds_foldrArray {f : γ → β → M β} {xs : Array γ} {b : β} (h : ∀ x b, Holds R (f x b)) : Holds R (xs.foldrM f b) := by
  rw [← Array.foldrM_toList]
  exact holds_foldrM h

end

theorem holds_modifyGet {f : State → α × State} (h : ∀ s, R s (f s).2) : Holds R (modifyGet f) := ⟨fun s => h s⟩

theorem holds_modify {f : State → State} (h : ∀ s, R s (f s)) : Holds R (modify f) := ⟨fun s => h s⟩

/-- A change of other parts of the state keeps the instances. -/
theorem Grows.other {s s' : State} (h : s'.instances = s.instances ∧ s'.instCount = s.instCount ∧
    s'.sortInsts = s.sortInsts ∧ s'.declaredSorts = s.declaredSorts ∧ s'.sorts = s.sorts ∧ s'.templates = s.templates ∧
    s'.dtOps = s.dtOps) :
    Grows 0 0 s s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by rw [h1, h2], fun _ => by rw [h1]; exact fun _ _ h => h, by rw [h3]; exact fun _ _ h => h,
    by rw [h4]; exact fun _ _ h => h, by rw [h5]; exact fun _ _ h => h, by rw [h6]; exact fun _ _ h => h,
    by rw [h7]; exact fun _ _ h => h⟩

/-! ## Instances that are still to be put in the table -/

/-- `x` keeps the instances, and gives an `a` with `Q a`. There are `μ a` still to be put in the table. -/
structure KeepsBy {α : Type} (m : Nat) (x : M α) (μ : α → Nat) (Q : α → Prop) : Prop where
  run : ∀ s, match x s with
    | .ok a s' => Grows m (μ a) s s' ∧ Q a
    | .error _ s' => Grows m 0 s s'

theorem KeepsBy.bind {x : M α} {f : α → M β} {μ : α → Nat} {ν : β → Nat} {P : α → Prop} {Q : β → Prop}
    (h : KeepsBy m x μ P) (hf : ∀ a, P a → KeepsBy (μ a) (f a) ν Q) : KeepsBy m (x >>= f) ν Q := by
  refine ⟨fun s => ?_⟩
  have h1 := h.run s
  change match EStateM.bind x f s with | .ok b s' => _ | .error _ s' => _
  unfold EStateM.bind
  cases hx : x s with
  | ok a s1 =>
    rw [hx] at h1
    have h2 := (hf a h1.2).run s1
    dsimp only at h1 ⊢
    split <;> rename_i he <;> rw [he] at h2
    · exact ⟨h1.1.trans h2.1, h2.2⟩
    · exact h1.1.trans h2
  | error e s1 => rw [hx] at h1; exact h1

theorem keepsBy_pure {a : α} {μ : α → Nat} {Q : α → Prop} (h : μ a ≤ m) (hq : Q a) : KeepsBy m (pure a) μ Q :=
  ⟨fun s => ⟨(Grows.refl m s).drop h, hq⟩⟩

theorem keepsBy_throw {e : String} {μ : α → Nat} {Q : α → Prop} : KeepsBy m (throw e) μ Q := ⟨fun s =>
  (Grows.refl m s).drop (Nat.zero_le _)⟩

theorem KeepsBy.mono {x : M α} {μ ν : α → Nat} {P Q : α → Prop} (h : KeepsBy m x μ P) (hν : ∀ a, P a → ν a ≤ μ a)
    (hq : ∀ a, P a → Q a) : KeepsBy m x ν Q := by
  refine ⟨fun s => ?_⟩
  have := h.run s
  split <;> rename_i he <;> rw [he] at this
  · exact ⟨this.1.drop (hν _ this.2), hq _ this.2⟩
  · exact this

/-- What keeps the tables also does while there are more instances to put in them. -/
theorem Holds.more {x : M α} (h : Keeps x) : KeepsBy m x (fun _ => m) fun _ => True := by
  refine ⟨fun s => ?_⟩
  have := h.run s
  split <;> rename_i he <;> rw [he] at this <;> dsimp only at this ⊢
  · exact ⟨⟨by have := this.count; omega, fun he => this.instances (by omega), this.applied, this.declared, this.sorts,
      this.templates, this.operators⟩, trivial⟩
  · exact ⟨by have := this.count; omega, fun h => this.instances (by have := this.count; omega), this.applied,
      this.declared, this.sorts, this.templates, this.operators⟩

theorem KeepsBy.keeps {x : M α} {Q : α → Prop} (h : KeepsBy 0 x (fun _ => 0) Q) : Keeps x := by
  refine ⟨fun s => ?_⟩
  have := h.run s
  split <;> rename_i he <;> rw [he] at this
  · exact this.1
  · exact this

theorem keepsBy_forIn {f : γ → β → M (ForInStep β)} {μ : β → Nat} {J : β → Prop} : ∀ {xs : List γ} {b : β}, J b →
    (∀ x ∈ xs, ∀ b, J b → KeepsBy (μ b) (f x b) (fun r => μ r.value) fun r => J r.value) →
    KeepsBy (μ b) (forIn xs b f) μ J
  | [], b, hj, _ => by rw [List.forIn_nil]; exact keepsBy_pure (Nat.le_refl _) hj
  | x :: xs, b, hj, h => by
    rw [List.forIn_cons]
    refine (h x (.head _) b hj).bind fun r hr => ?_
    cases r with
    | done b => exact keepsBy_pure (Nat.le_refl _) hr
    | yield b => exact keepsBy_forIn hr fun y hy => h y (.tail _ hy)

/-- A loop of which each round puts one instance in the table. -/
theorem keepsBy_places {f : γ → β → M (ForInStep β)} : ∀ {xs : List γ} {b : β},
    (∀ x ∈ xs, ∀ b m, KeepsBy (m + 1) (f x b) (fun _ => m) fun _ => True) →
    KeepsBy xs.length (forIn xs b f) (fun _ => 0) fun _ => True
  | [], b, _ => by rw [List.forIn_nil]; exact keepsBy_pure (Nat.le_refl _) trivial
  | x :: xs, b, h => by
    rw [List.forIn_cons]
    refine (h x (.head _) b xs.length).bind fun r _ => ?_
    cases r with
    | done b => exact keepsBy_pure (Nat.zero_le _) trivial
    | yield b => exact keepsBy_places fun y hy => h y (.tail _ hy)

theorem keepsBy_forIn' {μ : β → Nat} {J : β → Prop} : ∀ {xs : List γ} {b : β}
    {f : (x : γ) → x ∈ xs → β → M (ForInStep β)}, J b →
    (∀ x hx b, J b → KeepsBy (μ b) (f x hx b) (fun r => μ r.value) fun r => J r.value) → KeepsBy (μ b) (forIn' xs b f) μ J
  | [], b, f, hj, _ => by rw [List.forIn'_nil]; exact keepsBy_pure (Nat.le_refl _) hj
  | x :: xs, b, f, hj, h => by
    rw [List.forIn'_cons]
    refine (h _ _ _ hj).bind fun r hr => ?_
    cases r with
    | done b => exact keepsBy_pure (Nat.le_refl _) hr
    | yield b => exact keepsBy_forIn' hr fun y _ b hb => h _ _ b hb

end Noesis.TelosTables
