import TelosTables

/-!
# Reading a sort keeps the instances

`keeps` proves this for a function by following its text. The functions that make instances need more:
one that names some first and puts them in the table later has to put each of them there.
-/

namespace Noesis.TelosTables

set_option autoImplicit false

open Telos (Node Op Kind TypeNode)
open Telos.Frontend.Elab

variable {α β γ : Type} {R : State → State → Prop} [Steps R]

/-- The functions for which this is proved already. -/
syntax "keeps_known" : tactic

macro_rules | `(tactic| keeps_known) => `(tactic| assumption)

/-- One step into the text of a function. -/
macro "keeps_step" : tactic => `(tactic| first
  | with_reducible exact holds_pure _
  | with_reducible exact holds_throw _
  | with_reducible exact holds_get
  | keeps_known
  | with_reducible exact holds_modify fun _ => Grows.other ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | with_reducible exact holds_modifyGet fun _ => Grows.other ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | with_reducible exact holds_modify fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | with_reducible exact holds_modifyGet fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | with_reducible exact holds_throwBind _ _
  | with_reducible refine Holds.bind ?_ fun _ => ?_
  | with_reducible refine Holds.map ?_
  | with_reducible refine holds_range fun _ _ => ?_
  | with_reducible refine Holds.tryCatch ?_ fun _ => ?_
  | with_reducible refine holds_forIn fun _ _ _ => ?_
  | with_reducible refine holds_forIn' fun _ _ _ => ?_
  | with_reducible refine holds_mapM fun _ _ => ?_
  | with_reducible refine holds_mapArray fun _ => ?_
  | with_reducible refine holds_filterMapM fun _ => ?_
  | with_reducible refine holds_foldlM fun _ _ => ?_
  | with_reducible refine holds_foldrM fun _ _ => ?_
  | with_reducible refine holds_foldlArray fun _ _ => ?_
  | with_reducible refine holds_foldrArray fun _ _ => ?_
  | intro _
  | split
  | dsimp only
  | with_reducible solve_by_elim (maxDepth := 2) only [*])

/-- Follow the text of a function to the end. It may use these theorems about the functions in it. -/
syntax "keeps" ("[" term,* "]")? : tactic

macro_rules
  | `(tactic| keeps) => `(tactic| repeat' keeps_step)
  | `(tactic| keeps [$ts,*]) => do
    let ts := ts.getElems
    `(tactic| repeat' first $[| with_reducible exact $ts]* | keeps_step)

theorem holds_unsupported (e : String) : Holds R (unsupported e : M α) := holds_throw _
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact holds_unsupported _)

theorem keeps_intern (n : Node) : Keeps (intern n) := by unfold intern; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_intern _)

theorem keeps_toReal (n : Node) : Keeps (Telos.Frontend.toReal intern n) := by unfold Telos.Frontend.toReal; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_toReal _)

theorem keeps_castArgs (Ts : List TypeNode) (cs : Array Node) : Keeps (Telos.Frontend.castArgs intern Ts cs) := by
  unfold Telos.Frontend.castArgs; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_castArgs _ _)

theorem keeps_castApp (op : Op) (cs : Array Node) : Keeps (Telos.Frontend.castApp intern op cs) := by
  unfold Telos.Frontend.castApp
  keeps
  obtain ⟨l⟩ := cs
  rcases l with _ | ⟨c, _ | ⟨t, _ | ⟨e, _ | _⟩⟩⟩
  case cons.cons.cons.nil =>
    change Keeps (if _ then _ else _)
    keeps
  all_goals exact keeps_intern _
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_castApp _ _)

theorem keeps_mkApp (op : Op) (cs : Array Node) : Keeps (mkApp op cs) := by unfold mkApp; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_mkApp _ _)

theorem holds_symbol (a : String) : Holds R (symbol a) := by unfold symbol; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact holds_symbol _)

theorem holds_globalEntries (upto : Nat) (a : String) : Holds R (globalEntries upto a) := by unfold globalEntries; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact holds_globalEntries _ _)

theorem holds_lookup (upto : Nat) (l : Scope) (a : String) : Holds R (lookup upto l a) := by unfold lookup; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact holds_lookup _ _ _)

theorem holds_sortEntry (upto : Nat) (l : Scope) (a : String) : Holds R (sortEntry upto l a) := by unfold sortEntry; keeps
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact holds_sortEntry _ _ _)

theorem keeps_warnFresh (x : String) : Keeps (warnFresh x) := by
  unfold warnFresh
  exact holds_modify fun s => by dsimp only; split <;> exact Grows.other ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_warnFresh _)

/-! ## Instances -/

theorem get_push {xs : Array α} {i : Nat} {d : α} (h : xs[i]? = some d) (y : α) : (xs.push y)[i]? = some d := by
  have := (Array.getElem?_eq_some_iff.mp h).1
  rw [Array.getElem?_push, ite_eq_right (by omega)]
  exact h

theorem sortInstance_run (id : Nat) (args : List TypeNode) (s : State) : match sortInstance id args s with
    | .ok T s' => Grows 0 0 s s' ∧ s'.sortInsts[(id, args)]? = some T ∧
        ∃ sorts applied, s' = { s with sorts := sorts, sortInsts := applied }
    | .error _ s' => s' = s := by
  unfold sortInstance
  change match (match s.sortInsts[(id, args)]? with
    | some T => pure T
    | _ => do
      let some (name, _) := (← get).sorts[id - 1]? | throw "unknown sort constructor"
      let i := (← get).sorts.size + 1
      modify fun st => { st with
        sorts := st.sorts.push (name, args),
        sortInsts := st.sortInsts.insert (id, args) (.sort i) }
      return .sort i : M TypeNode) s with | .ok T s' => _ | .error _ s' => _
  cases h : s.sortInsts[(id, args)]? with
  | some T => exact ⟨Grows.refl 0 s, h, s.sorts, s.sortInsts, rfl⟩
  | none =>
    dsimp only
    change match (match s.sorts[id - 1]? with
      | some (name, _) => do
        let i := (← get).sorts.size + 1
        modify fun st => { st with
          sorts := st.sorts.push (name, args),
          sortInsts := st.sortInsts.insert (id, args) (.sort i) }
        return .sort i
      | _ => throw "unknown sort constructor" : M TypeNode) s with | .ok T s' => _ | .error _ s' => _
    cases s.sorts[id - 1]? with
    | none => rfl
    | some d =>
      refine ⟨⟨Nat.le_refl _, fun _ _ _ h => h, fun k T hk => ?_, fun _ _ h => h, fun i d hd => ?_, fun _ _ h => h, fun _ _ h => h⟩, ?_, _,
        _, rfl⟩
      · change (s.sortInsts.insert (id, args) _)[k]? = _
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i he
          obtain rfl := eq_of_beq he
          rw [h] at hk
          cases hk
        · exact hk
      · exact get_push hd _
      · change (s.sortInsts.insert (id, args) _)[_]? = _
        simp

theorem keeps_sortInstance (id : Nat) (args : List TypeNode) : Keeps (sortInstance id args) := by
  refine ⟨fun s => ?_⟩
  have := sortInstance_run id args s
  split <;> rename_i he <;> rw [he] at this
  · exact this.1
  · dsimp only at this
    rw [this]
    exact Grows.refl 0 s
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_sortInstance _ _)

/-- The instances that are named in `ex` are so in `ex'`, with the same numbers. -/
def Names (key : Nat × List TypeNode) (ex : Explore) : Prop := ex.keys[0]? = some key

theorem quiet_reference (t : Nat) (tpl : Template) (ex : Explore) (src : Option Nat) (k : Nat) (args : List TypeNode) :
    Quiet (refInstance t tpl ex src k args) := by unfold refInstance; keeps

theorem quiet_replace {σ : Type} {member : String → Option Nat} {place : σ → Nat → List Telos.Sexp → M (σ × Telos.Sexp)}
    (hp : ∀ st k args, Quiet (place st k args)) : ∀ (s : Telos.Sexp) (st : σ), Quiet (replaceMembers member place st s)
  | .atom a, st => by
    unfold replaceMembers
    split
    · exact hp _ _ _
    · exact holds_pure _
  | .expr xs, st => by
    have h : ∀ x ∈ xs, ∀ st, Quiet (replaceMembers member place st x) := fun x _ st => quiet_replace hp x st
    have loop : Quiet (do
        let r ← forIn' xs (st, (#[] : Array Telos.Sexp)) fun x _ r => do
          let (st', x') ← replaceMembers member place r.1 x
          pure (ForInStep.yield (st', r.2.push x'))
        pure (r.1, Telos.Sexp.expr r.2.toList)) :=
      (holds_forIn' fun x hx (r : σ × Array Telos.Sexp) => (h x hx r.1).bind fun r => holds_pure _).bind fun r => holds_pure _
    unfold replaceMembers
    split
    · split
      · exact hp _ _ _
      · exact loop
    · exact loop

theorem keepsBy_reference (t : Nat) (tpl : Template) (ex : Explore) (src : Option Nat) (k : Nat) (args : List TypeNode)
    {key : Nat × List TypeNode} (h : Names key ex) :
    KeepsBy ex.keys.size (refInstance t tpl ex src k args) (fun r => r.1.keys.size) fun r => Names key r.1 := by
  unfold refInstance
  refine KeepsBy.bind (holds_get.more) fun s _ => ?_
  dsimp only
  split
  · exact keepsBy_pure (Nat.le_refl _) h
  · split
    · cases src <;> exact keepsBy_pure (Nat.le_refl _) h
    · refine KeepsBy.bind (μ := fun _ => ex.keys.size + 1) (P := fun _ => True) ⟨fun s => ?_⟩ fun id _ => ?_
      · exact ⟨⟨by change s.instCount + s.instances.size + _ ≤ s.instCount + 1 + s.instances.size + _; omega, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h,
          fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩, trivial⟩
      · have h2 : (ex.keys.push (k, args))[0]? = some key := by
          rw [Array.getElem?_push]
          have := (Array.getElem?_eq_some_iff.mp h).1
          rw [ite_eq_right (by omega)]
          exact h
        cases src <;> exact keepsBy_pure (by simp) h2

theorem keepsBy_replace {σ : Type} {μ : σ → Nat} {J : σ → Prop} {member : String → Option Nat}
    {place : σ → Nat → List Telos.Sexp → M (σ × Telos.Sexp)}
    (hp : ∀ st k args, J st → KeepsBy (μ st) (place st k args) (fun r => μ r.1) fun r => J r.1) : ∀ (s : Telos.Sexp) (st : σ),
    J st → KeepsBy (μ st) (replaceMembers member place st s) (fun r => μ r.1) fun r => J r.1
  | .atom a, st, h => by
    unfold replaceMembers
    split
    · exact hp _ _ _ h
    · exact keepsBy_pure (Nat.le_refl _) h
  | .expr xs, st, h => by
    have loop : KeepsBy (μ st) (do
        let r ← forIn' xs (st, (#[] : Array Telos.Sexp)) fun x _ r => do
          let (st', x') ← replaceMembers member place r.1 x
          pure (ForInStep.yield (st', r.2.push x'))
        pure (r.1, Telos.Sexp.expr r.2.toList)) (fun r => μ r.1) fun r => J r.1 := by
      refine (keepsBy_forIn' (μ := fun r : σ × Array Telos.Sexp => μ r.1) (J := fun r => J r.1) (b := (st, #[])) h fun x hx r hr => ?_).bind fun r hr =>
        keepsBy_pure (Nat.le_refl _) hr
      exact (keepsBy_replace hp x r.1 hr).bind fun r hr => keepsBy_pure (Nat.le_refl _) hr
    unfold replaceMembers
    split
    · split
      · exact hp _ _ _ h
      · exact loop
    · exact loop

/-- What is needed of the sorts of a field: to read the arguments of an instance keeps the instances. -/
theorem keepsBy_field {t : Nat} {tpl : Template} {nest i : Nat} {env : Scope} {member : String → Option Nat}
    {key : Nat × List TypeNode} (hr : ∀ upto l s, Keeps (readSortIn nest upto l s)) (ty : Telos.Sexp) (ex : Explore)
    (h : Names key ex) :
    KeepsBy ex.keys.size (replaceMembers member (fun ((ex, bindings, n) : Explore × Telos.Frontend.NameMap Entry × Nat)
      (k : Nat) (args : List Telos.Sexp) => do
        let args ← args.mapM fun x => readSortIn nest tpl.upto env x
        let (ex, T) ← refInstance t tpl ex (some i) k args
        let x := s!" ref{n}"
        return ((ex, bindings.insert x (.sort T), n + 1), Telos.Sexp.atom x)) (ex, env.bindings, 0) ty)
      (fun r => r.1.1.keys.size) fun r => Names key r.1.1 := by
  refine keepsBy_replace (σ := Explore × Telos.Frontend.NameMap Entry × Nat) (μ := fun r => r.1.keys.size) (J := fun r => Names key r.1) (fun st k args hst => ?_) ty
    (ex, env.bindings, 0) h
  refine KeepsBy.bind (holds_mapM fun x _ => hr _ _ _).more fun args _ => ?_
  exact (keepsBy_reference t tpl st.1 (some i) k args hst).bind fun r h => keepsBy_pure (Nat.le_refl _) h

/-- The first instance that is named is the one that is asked for. -/
theorem reference_first (t : Nat) (tpl : Template) (k : Nat) (args : List TypeNode) {s : State}
    (h : s.instances[(t, k, args)]? = none) : match refInstance t tpl {} none k args s with
    | .ok r s' => Grows 0 r.1.keys.size s s' ∧ Names (k, args) r.1
    | .error _ s' => Grows 0 0 s s' := by
  unfold refInstance
  change match (match s.instances[(t, k, args)]? with | some T => _ | _ => _ : M (Explore × TypeNode)) s with
    | .ok r s' => _ | .error _ s' => _
  rw [h]
  dsimp only
  rw [Array.findIdx?_empty]
  change Grows 0 1 s _ ∧ _
  refine ⟨⟨by change s.instCount + s.instances.size + 1 ≤ s.instCount + 1 + s.instances.size + _; omega, fun _ _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩, rfl⟩

theorem holds_readSortIn {nest : Nat} (hi : ∀ t k args, Holds R (instanceOf nest t k args))
    (ha : ∀ id args, Holds R (sortInstance id args)) (upto : Nat) (l : Scope) : ∀ s, Holds R (readSortIn nest upto l s)
  | .atom a => by
    unfold readSortIn
    keeps
  | .expr xs => by
    have h : ∀ x ∈ xs, Holds R (readSortIn nest upto l x) := fun x _ => holds_readSortIn hi ha upto l x
    unfold readSortIn
    split
    · keeps
    · keeps
    · rename_i f a as _ he
      obtain rfl := Telos.Sexp.expr.inj he
      keeps [hi _ _ _, ha _ _, h _ (List.mem_cons_of_mem _ (by exact Subtype.property _))]
    · exact holds_unsupported _

/-! ### Building the instances that were named -/

/-- What `x` gives is in the table for `key`, if no instance is named in vain from now on. -/
def Places (m : Nat) (x : M TypeNode) (key : Nat × Nat × List TypeNode) : Prop := ∀ s, match x s with
  | .ok T s' => s.instCount + s'.instances.size = s'.instCount + s.instances.size + m → s'.instances[key]? = some T
  | .error .. => True

theorem KeepsBy.places {m : Nat} {x : M α} {f : α → M TypeNode} {μ : α → Nat} {P : α → Prop} {key : Nat × Nat × List TypeNode}
    (h : KeepsBy m x μ P) (hf : ∀ a, P a → KeepsBy (μ a) (f a) (fun _ => 0) fun _ => True)
    (hp : ∀ a, P a → Places (μ a) (f a) key) : Places m (x >>= f) key := by
  intro s
  have h1 := h.run s
  change match EStateM.bind x f s with | .ok b s' => _ | .error .. => _
  unfold EStateM.bind
  cases hx : x s with
  | ok a s1 =>
    rw [hx] at h1
    have h2 := (hf a h1.2).run s1
    have h3 := hp a h1.2 s1
    dsimp only at h1 ⊢
    split <;> rename_i he <;> rw [he] at h2 h3
    · intro heq
      have h4 := h1.1.count
      have h5 := h2.1.count
      exact h3 (by omega)
    · trivial
  | error e s1 => trivial

/-- What puts the `j`th instance in the table. -/
def place (t : Nat) (ex : Explore) (built : Array (Option TypeNode)) (name : Nat → String) (j : Nat) (_ : PUnit) :
    M (ForInStep PUnit) :=
  match ex.keys[j]? with
  | some (k', as) => match built.getD j none with
    | some T => do
      modify fun st => { st with
        instances := st.instances.insert (t, k', as) T,
        instOf := st.instOf.insert (name j) (t, k', as) }
      pure (ForInStep.yield PUnit.unit)
    | _ => pure (ForInStep.yield PUnit.unit)
  | _ => pure (ForInStep.done PUnit.unit)

variable {t : Nat} {ex : Explore} {built : Array (Option TypeNode)} {name : Nat → String}

theorem keepsBy_insert (key : Nat × Nat × List TypeNode) (T : TypeNode) (x : String) (m : Nat) :
    KeepsBy (m + 1) (modify fun st => { st with instances := st.instances.insert key T, instOf := st.instOf.insert x key })
      (fun _ => m) fun _ => True := by
  refine ⟨fun s => ?_⟩
  have hs := Std.HashMap.size_insert (m := s.instances) (k := key) (v := T)
  refine ⟨⟨?_, fun he k U hk => ?_, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h⟩, trivial⟩
  · change s.instCount + (s.instances.insert key T).size + m ≤ s.instCount + s.instances.size + (m + 1)
    split at hs <;> omega
  · change s.instCount + (s.instances.insert key T).size + m = s.instCount + s.instances.size + (m + 1) at he
    change (s.instances.insert key T)[k]? = some U
    split at hs
    · omega
    · rename_i hn
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i hk'
        obtain rfl := eq_of_beq hk'
        exact absurd (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)) hn
      · exact hk

theorem keepsBy_place (j : Nat) (b : PUnit) (m : Nat) :
    KeepsBy (m + 1) (place t ex built name j b) (fun _ => m) fun _ => True := by
  unfold place
  split
  · split
    · exact (keepsBy_insert _ _ _ m).bind fun _ _ => keepsBy_pure (Nat.le_refl _) trivial
    · exact keepsBy_pure (Nat.le_succ _) trivial
  · exact keepsBy_pure (Nat.le_succ _) trivial

/-- The loop that puts the instances in the table. -/
theorem keepsBy_loop : KeepsBy ex.keys.size (forIn [:ex.keys.size] PUnit.unit (place t ex built name)) (fun _ => 0)
    fun _ => True := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have := keepsBy_places (xs := List.range' 0 [:ex.keys.size].size 1) (b := PUnit.unit) (f := place t ex built name)
    fun j _ b m => keepsBy_place j b m
  simpa using this

/-- The first instance is in the table after it. -/
theorem places_loop {k : Nat} {args : List TypeNode} (h : Names (k, args) ex) : Places ex.keys.size (do
    forIn [:ex.keys.size] PUnit.unit (place t ex built name)
    match built.getD 0 none with
      | some T => pure T
      | _ => throw "internal error: an instance was not built") (t, k, args) := by
  have hn : ex.keys.size = ex.keys.size - 1 + 1 := by
    have := (Array.getElem?_eq_some_iff.mp h).1
    omega
  cases hT : built.getD 0 none with
  | none => exact KeepsBy.places keepsBy_loop (fun _ _ => keepsBy_throw) fun _ _ _ => trivial
  | some T =>
    have hl : List.range' 0 [:ex.keys.size].size 1 = 0 :: List.range' 1 (ex.keys.size - 1) 1 := by
      have : [:ex.keys.size].size = ex.keys.size - 1 + 1 := by simp; omega
      rw [this, List.range'_succ]
    intro s
    let s1 : State := { s with
      instances := s.instances.insert (t, k, args) T, instOf := s.instOf.insert (name 0) (t, k, args) }
    have h1 : (forIn [:ex.keys.size] PUnit.unit (place t ex built name) >>= fun _ => (pure T : M TypeNode)) s =
        (forIn (List.range' 1 (ex.keys.size - 1) 1) PUnit.unit (place t ex built name) >>= fun _ => (pure T : M TypeNode)) s1 := by
      rw [Std.Legacy.Range.forIn_eq_forIn_range', hl, List.forIn_cons]
      have h0 : place t ex built name 0 PUnit.unit s = .ok (.yield PUnit.unit) s1 := by
        unfold place
        rw [h, hT]
        rfl
      change EStateM.bind (EStateM.bind (place t ex built name 0 PUnit.unit) _) _ s = _
      unfold EStateM.bind
      rw [h0]
      rfl
    have h2 := (keepsBy_places (xs := List.range' 1 (ex.keys.size - 1) 1) (b := PUnit.unit) (f := place t ex built name)
      fun j _ b m => keepsBy_place j b m).run s1
    have h3 := (keepsBy_insert (t, k, args) T (name 0) (ex.keys.size - 1)).run s
    replace h3 : Grows (ex.keys.size - 1 + 1) (ex.keys.size - 1) s s1 := h3.1
    dsimp only
    change match (forIn [:ex.keys.size] PUnit.unit (place t ex built name) >>= fun _ => (pure T : M TypeNode)) s with
      | .ok T s' => _ | .error .. => _
    rw [h1]
    change match EStateM.bind (forIn (List.range' 1 (ex.keys.size - 1) 1) PUnit.unit (place t ex built name))
      (fun _ => (pure T : M TypeNode)) s1 with | .ok T s' => _ | .error .. => _
    unfold EStateM.bind
    cases hx : (forIn (List.range' 1 (ex.keys.size - 1) 1) PUnit.unit (place t ex built name) : M PUnit) s1 with
    | error => trivial
    | ok b s2 =>
      rw [hx] at h2
      intro he
      change s.instCount + s2.instances.size = s2.instCount + s.instances.size + ex.keys.size at he
      have h4 := h2.1.count
      have h5 := h3.count
      rw [List.length_range'] at h4
      refine h2.1.instances (by rw [List.length_range']; omega) _ _ ?_
      change (s.instances.insert (t, k, args) T)[_]? = _
      simp

/-- `x` keeps the instances, and what it gives is in the table for `key`. -/
structure Makes (m : Nat) (x : M TypeNode) (key : Nat × Nat × List TypeNode) : Prop where
  keeps : KeepsBy m x (fun _ => 0) fun _ => True
  places : Places m x key

theorem KeepsBy.makes {m : Nat} {x : M α} {f : α → M TypeNode} {μ : α → Nat} {P : α → Prop} {key : Nat × Nat × List TypeNode}
    (h : KeepsBy m x μ P) (hf : ∀ a, P a → Makes (μ a) (f a) key) : Makes m (x >>= f) key :=
  ⟨h.bind fun a ha => (hf a ha).keeps, h.places (fun a ha => (hf a ha).keeps) fun a ha => (hf a ha).places⟩

/-- What `Makes 0 x key` says of one state. -/
def MakesAt (s : State) (x : M TypeNode) (key : Nat × Nat × List TypeNode) : Prop := match x s with
  | .ok T s' => Grows 0 0 s s' ∧
      (s.instCount + s'.instances.size = s'.instCount + s.instances.size → s'.instances[key]? = some T)
  | .error _ s' => Grows 0 0 s s'

theorem makesAt_get {s : State} {F : State → M TypeNode} {key : Nat × Nat × List TypeNode} (h : MakesAt s (F s) key) :
    MakesAt s (get >>= F) key := h

theorem makes_reference {tpl : Template} {k : Nat} {args : List TypeNode} {s : State}
    (h : s.instances[(t, k, args)]? = none) {F : Explore × TypeNode → M TypeNode}
    (hF : ∀ r, Names (k, args) r.1 → Makes r.1.keys.size (F r) (t, k, args)) :
    MakesAt s (refInstance t tpl {} none k args >>= F) (t, k, args) := by
  have h1 := reference_first t tpl k args h
  unfold MakesAt
  change match EStateM.bind (refInstance t tpl {} none k args) F s with | .ok b s' => _ | .error _ s' => _
  unfold EStateM.bind
  cases hx : refInstance t tpl {} none k args s with
  | error e s1 => rw [hx] at h1; exact h1
  | ok r s1 =>
    rw [hx] at h1
    obtain ⟨h1, h2⟩ := h1
    have h3 := (hF r h2).keeps.run s1
    have h4 := (hF r h2).places s1
    dsimp only at h3 h4 ⊢
    split <;> rename_i he <;> rw [he] at h3 h4
    · refine ⟨h1.trans h3.1, fun heq => h4 ?_⟩
      have h5 := h1.count
      have h6 := h3.1.count
      omega
    · exact h1.trans h3

theorem makes_instanceOf {nest : Nat} (hr : ∀ upto l s, Keeps (readSortIn nest upto l s)) (t k : Nat) (args : List TypeNode)
    (s : State) : MakesAt s (instanceOf (nest + 1) t k args) (t, k, args) := by
  unfold instanceOf
  refine makesAt_get ?_
  cases h : s.instances[(t, k, args)]? with
  | some T => exact ⟨Grows.refl 0 s, fun _ => h⟩
  | none =>
    refine makesAt_get ?_
    cases s.templates[t]? with
    | none => exact Grows.refl 0 s
    | some tpl =>
      refine makes_reference h fun ⟨ex, T0⟩ h1 => ?_
      dsimp only at h1 ⊢
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      refine KeepsBy.makes (keepsBy_forIn (β := Explore × Array (List (List TypeNode))) (μ := fun r => r.1.keys.size)
        (J := fun r => Names (k, args) r.1) (b := (ex, #[])) h1 fun i _ ⟨ex, fields⟩ h1 => ?_) fun ⟨ex, fields⟩ h1 => ?_
      · dsimp only at h1 ⊢
        split
        · split
          · refine KeepsBy.bind (keepsBy_forIn (β := Explore × List (List TypeNode)) (μ := fun r => r.1.keys.size)
              (J := fun r => Names (k, args) r.1) (b := (ex, [])) h1 fun c _ ⟨ex, cs⟩ h1 => ?_) fun ⟨ex, cs⟩ h1 =>
              keepsBy_pure (Nat.le_refl _) h1
            refine KeepsBy.bind (keepsBy_forIn (β := Explore × List TypeNode) (μ := fun r => r.1.keys.size)
              (J := fun r => Names (k, args) r.1) (b := (ex, [])) h1 fun f _ ⟨ex, fs⟩ h1 => ?_) fun ⟨ex, fs⟩ h1 =>
              keepsBy_pure (Nat.le_refl _) h1
            refine KeepsBy.bind (keepsBy_field hr _ ex h1) fun r h1 => ?_
            exact (hr _ _ _).more.bind fun T _ => keepsBy_pure (Nat.le_refl _) h1
          · exact KeepsBy.bind (P := fun _ => False) (μ := fun _ => 0) keepsBy_throw fun _ h => h.elim
        · exact keepsBy_pure (Nat.le_refl _) h1
      · dsimp only at h1 ⊢
        split
        · exact KeepsBy.makes (P := fun _ => False) (μ := fun _ => 0) keepsBy_throw fun _ h => h.elim
        · refine KeepsBy.makes (Holds.more (by keeps)) fun built _ => ?_
          refine ⟨keepsBy_loop.bind fun _ _ => ?_, places_loop h1⟩
          split
          · exact keepsBy_pure (Nat.le_refl _) trivial
          · exact keepsBy_throw

theorem makes_zero (t k : Nat) (args : List TypeNode) (s : State) : MakesAt s (instanceOf 0 t k args) (t, k, args) := by
  unfold instanceOf
  refine makesAt_get ?_
  cases h : s.instances[(t, k, args)]? with
  | some T => exact ⟨Grows.refl 0 s, fun _ => h⟩
  | none => exact Grows.refl 0 s

theorem keeps_makesAt {x : M TypeNode} {key : Nat × Nat × List TypeNode} (h : ∀ s, MakesAt s x key) : Keeps x := by
  refine ⟨fun s => ?_⟩
  have := h s
  unfold MakesAt at this
  split <;> rename_i he <;> rw [he] at this
  · exact this.1
  · exact this

theorem keeps_nested : ∀ nest, (∀ upto l s, Keeps (readSortIn nest upto l s)) ∧
    ∀ t k args s, MakesAt s (instanceOf nest t k args) (t, k, args)
  | 0 => ⟨holds_readSortIn (fun t k args => keeps_makesAt (makes_zero t k args)) keeps_sortInstance, makes_zero⟩
  | nest + 1 =>
    have h := makes_instanceOf (keeps_nested nest).1
    ⟨holds_readSortIn (fun t k args => keeps_makesAt (h t k args)) keeps_sortInstance, h⟩

theorem makes_instance (nest t k : Nat) (args : List TypeNode) (s : State) :
    MakesAt s (instanceOf nest t k args) (t, k, args) := (keeps_nested nest).2 t k args s

theorem keeps_instanceOf (nest t k : Nat) (args : List TypeNode) : Keeps (instanceOf nest t k args) :=
  keeps_makesAt (makes_instance nest t k args)
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_instanceOf _ _ _ _)

theorem keeps_sortIn (nest upto : Nat) (l : Scope) (s : Telos.Sexp) : Keeps (readSortIn nest upto l s) :=
  (keeps_nested nest).1 upto l s
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_sortIn _ _ _ _)

theorem keeps_readSort (upto : Nat) (l : Scope) (s : Telos.Sexp) : Keeps (readSort upto l s) := keeps_sortIn _ _ _ _
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_readSort _ _ _)

/-! ### The other parts of the state -/

theorem quiet_sortInstance (id : Nat) (args : List TypeNode) : Quiet (sortInstance id args) := by
  refine ⟨fun s => ?_⟩
  have := sortInstance_run id args s
  split <;> rename_i he <;> rw [he] at this
  · obtain ⟨-, -, _, _, rfl⟩ := this
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only at this
    rw [this]
    exact Steps.refl s

theorem quiet_nested : ∀ nest, (∀ upto l s, Quiet (readSortIn nest upto l s)) ∧
    ∀ t k args, Quiet (instanceOf nest t k args)
  | 0 => by
    have h : ∀ t k args, Quiet (instanceOf 0 t k args) := fun t k args => by unfold instanceOf; keeps
    exact ⟨holds_readSortIn h quiet_sortInstance, h⟩
  | nest + 1 => by
    have hr := (quiet_nested nest).1
    have h : ∀ t k args, Quiet (instanceOf (nest + 1) t k args) := by
      intro t k args
      unfold instanceOf
      have place : ∀ (tpl : Template) (i : Nat) (env : Scope) (st : Explore × Telos.Frontend.NameMap Entry × Nat) (k : Nat)
          (args : List Telos.Sexp), Quiet (match st with
            | (ex, bindings, n) => do
              let args ← args.mapM fun x => readSortIn nest tpl.upto env x
              let (ex, T) ← refInstance t tpl ex (some i) k args
              let x := s!" ref{n}"
              return ((ex, bindings.insert x (.sort T), n + 1), Telos.Sexp.atom x)) := fun tpl i env st k args =>
        (holds_mapM fun x _ => hr _ _ _).bind fun _ => (quiet_reference _ _ _ _ _ _).bind fun _ => holds_pure _
      keeps [hr _ _ _, quiet_reference _ _ _ _ _ _, quiet_replace (place _ _ _) _ _]
    exact ⟨holds_readSortIn h quiet_sortInstance, h⟩

end Noesis.TelosTables
