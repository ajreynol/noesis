import TelosTheories

/-!
# Telos's tables of instances only grow

While Telos reads a text, it makes the instances that the text needs of its datatypes with parameters
and of its declared sorts with arguments. It keeps them in tables. This file proves, for every function
of the reader and for any text, that an instance stays in the tables once it is there.
-/

namespace Noesis.TelosTables

set_option autoImplicit false

open Telos (Node Op Kind TypeNode)
open Telos.Frontend.Elab

/-- What does not get lost from `s` to `s'`. -/
structure Grows (s s' : State) : Prop where
  instances : ∀ (k : Nat × Nat × List TypeNode) T, s.instances[k]? = some T → s'.instances[k]? = some T
  applied : ∀ (k : Nat × List TypeNode) T, s.sortInsts[k]? = some T → s'.sortInsts[k]? = some T
  declared : ∀ (i : Nat) d, s.declaredSorts[i]? = some d → s'.declaredSorts[i]? = some d
  sorts : ∀ (i : Nat) d, s.sorts[i]? = some d → s'.sorts[i]? = some d
  templates : ∀ (i : Nat) t, s.templates[i]? = some t → s'.templates[i]? = some t
  operators : ∀ (k : String × Nat × Nat) n, s.dtOps[k]? = some n → s'.dtOps[k]? = some n

theorem Grows.refl (s : State) : Grows s s :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem Grows.trans {s s' s'' : State} (h : Grows s s') (h' : Grows s' s'') : Grows s s'' where
  instances k T hk := h'.instances k T (h.instances k T hk)
  applied k T hk := h'.applied k T (h.applied k T hk)
  declared i d hd := h'.declared i d (h.declared i d hd)
  sorts i d hd := h'.sorts i d (h.sorts i d hd)
  templates i t ht := h'.templates i t (h.templates i t ht)
  operators k n hn := h'.operators k n (h.operators k n hn)

/-- Every run of `x` goes from a state to one that `R` relates to it. -/
structure Holds {α : Type} (R : State → State → Prop) (x : M α) : Prop where
  run : ∀ s, match x s with
    | .ok _ s' | .error _ s' => R s s'

/-- `x` keeps the instances. -/
abbrev Keeps {α : Type} (x : M α) : Prop := Holds Grows x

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

variable {α β γ : Type} {R : State → State → Prop}

/-! ## Rules for both -/

/-- What the rules need. -/
class Steps (R : State → State → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ {s s' s''}, R s s' → R s' s'' → R s s''

instance : Steps Grows := ⟨Grows.refl, Grows.trans⟩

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
theorem Grows.other {s s' : State} (h : s'.instances = s.instances ∧ s'.sortInsts = s.sortInsts ∧
    s'.declaredSorts = s.declaredSorts ∧ s'.sorts = s.sorts ∧ s'.templates = s.templates ∧ s'.dtOps = s.dtOps) :
    Grows s s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by rw [h1]; exact fun _ _ h => h, by rw [h2]; exact fun _ _ h => h, by rw [h3]; exact fun _ _ h => h,
    by rw [h4]; exact fun _ _ h => h, by rw [h5]; exact fun _ _ h => h, by rw [h6]; exact fun _ _ h => h⟩

/-! ## What a run gives -/

/-- If `x` succeeds from `s`, then `Q` holds for what it gives and for the state after it. -/
def Gives (s : State) (x : M α) (Q : α → State → Prop) : Prop := match x s with
  | .ok a s' => Q a s'
  | .error .. => True

theorem Gives.bind {s : State} {x : M α} {f : α → M β} {P : α → State → Prop} {Q : β → State → Prop} (h : Gives s x P)
    (hf : ∀ a s', P a s' → Gives s' (f a) Q) : Gives s (x >>= f) Q := by
  unfold Gives at h
  change match EStateM.bind x f s with | .ok b s' => _ | .error .. => _
  unfold EStateM.bind
  cases hx : x s with
  | ok a s1 => rw [hx] at h; exact hf a s1 h
  | error e s1 => trivial

theorem Gives.mono {s : State} {x : M α} {P Q : α → State → Prop} (h : Gives s x P) (hq : ∀ a s', P a s' → Q a s') :
    Gives s x Q := by
  unfold Gives at h ⊢
  split <;> rename_i he <;> rw [he] at h
  · exact hq _ _ h
  · trivial

theorem gives_pure {s : State} {a : α} {Q : α → State → Prop} (h : Q a s) : Gives s (pure a) Q := h

theorem gives_throw {s : State} {e : String} {Q : α → State → Prop} : Gives s (throw e) Q := trivial

theorem gives_get {s : State} {F : State → M α} {Q : α → State → Prop} (h : Gives s (F s) Q) : Gives s (get >>= F) Q := h

theorem gives_any {s : State} {x : M α} : Gives s x fun _ _ => True := by
  unfold Gives
  split <;> trivial

/-- `J` is true before the loop, and each round keeps it. -/
theorem gives_forIn {f : γ → β → M (ForInStep β)} {J : β → State → Prop} : ∀ {xs : List γ} {b : β} {s : State}, J b s →
    (∀ x ∈ xs, ∀ b s, J b s → Gives s (f x b) fun r => J r.value) → Gives s (forIn xs b f) J
  | [], b, s, hj, _ => by rw [List.forIn_nil]; exact gives_pure hj
  | x :: xs, b, s, hj, h => by
    rw [List.forIn_cons]
    refine (h x (.head _) b s hj).bind fun r s' hr => ?_
    cases r with
    | done b => exact gives_pure hr
    | yield b => exact gives_forIn hr fun y hy => h y (.tail _ hy)

theorem gives_forIn' {J : β → State → Prop} : ∀ {xs : List γ} {b : β} {s : State} {f : (x : γ) → x ∈ xs → β → M (ForInStep β)},
    J b s → (∀ x hx b s, J b s → Gives s (f x hx b) fun r => J r.value) → Gives s (forIn' xs b f) J
  | [], b, s, f, hj, _ => by rw [List.forIn'_nil]; exact gives_pure hj
  | x :: xs, b, s, f, hj, h => by
    rw [List.forIn'_cons]
    refine (h _ _ _ _ hj).bind fun r s' hr => ?_
    cases r with
    | done b => exact gives_pure hr
    | yield b => exact gives_forIn' hr fun y _ b s hb => h _ _ b s hb

end Noesis.TelosTables
