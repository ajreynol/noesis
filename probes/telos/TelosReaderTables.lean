import TelosTables

/-!
# Reading a sort keeps the instances

`keeps` proves this for a function by following its text. The function that makes an instance needs more: it
puts instances in the table that are not there yet, and what it gives is in the table then.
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
  | with_reducible exact holds_modify fun _ => Grows.other ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | with_reducible exact holds_modifyGet fun _ => Grows.other ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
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
  exact holds_modify fun s => by dsimp only; split <;> exact Grows.other ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_warnFresh _)

/-! ## Instances -/

theorem get_push {xs : Array α} {i : Nat} {d : α} (h : xs[i]? = some d) (y : α) : (xs.push y)[i]? = some d := by
  have := (Array.getElem?_eq_some_iff.mp h).1
  rw [Array.getElem?_push, ite_eq_right (by omega)]
  exact h

theorem sortInstance_run (id : Nat) (args : List TypeNode) (s : State) : match sortInstance id args s with
    | .ok T s' => Grows s s' ∧ s'.sortInsts[(id, args)]? = some T ∧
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
  | some T => exact ⟨Grows.refl s, h, s.sorts, s.sortInsts, rfl⟩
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
      refine ⟨⟨fun _ _ h => h, fun k T hk => ?_, fun _ _ h => h, fun i d hd => ?_, fun _ _ h => h, fun _ _ h => h⟩, ?_, _,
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
    exact Grows.refl s
macro_rules | `(tactic| keeps_known) => `(tactic| with_reducible exact keeps_sortInstance _ _)

theorem keeps_reference (t : Nat) (tpl : Template) (ex : Explore) (src : Option Nat) (k : Nat) (args : List TypeNode) :
    Keeps (refInstance t tpl ex src k args) := by unfold refInstance; keeps

theorem quiet_reference (t : Nat) (tpl : Template) (ex : Explore) (src : Option Nat) (k : Nat) (args : List TypeNode) :
    Quiet (refInstance t tpl ex src k args) := by unfold refInstance; keeps

theorem holds_replace {σ : Type} {member : String → Option Nat} {place : σ → Nat → List Telos.Sexp → M (σ × Telos.Sexp)}
    (hp : ∀ st k args, Holds R (place st k args)) : ∀ (s : Telos.Sexp) (st : σ), Holds R (replaceMembers member place st s)
  | .atom a, st => by
    unfold replaceMembers
    split
    · exact hp _ _ _
    · exact holds_pure _
  | .expr xs, st => by
    have h : ∀ x ∈ xs, ∀ st, Holds R (replaceMembers member place st x) := fun x _ st => holds_replace hp x st
    have loop : Holds R (do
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

/-! ### The instance that is asked for is the first one -/

/-- The first instance that Telos has named in `ex` is the one for `key`. -/
def Names (key : Nat × List TypeNode) (ex : Explore) : Prop := ex.keys[0]? = some key

theorem gives_reference {t : Nat} {tpl : Template} {ex : Explore} {src : Option Nat} {k : Nat} {args : List TypeNode}
    {key : Nat × List TypeNode} (h : Names key ex) (s : State) :
    Gives s (refInstance t tpl ex src k args) fun r _ => Names key r.1 := by
  unfold refInstance
  refine gives_any.bind fun s1 _ _ => ?_
  dsimp only
  split
  · exact gives_pure h
  · split
    · cases src <;> exact gives_pure h
    · refine gives_any.bind fun id _ _ => ?_
      have h2 : (ex.keys.push (k, args))[0]? = some key := get_push h _
      cases src <;> exact gives_pure h2

theorem gives_replace {σ : Type} {J : σ → Prop} {member : String → Option Nat}
    {place : σ → Nat → List Telos.Sexp → M (σ × Telos.Sexp)}
    (hp : ∀ st k args s, J st → Gives s (place st k args) fun r _ => J r.1) : ∀ (x : Telos.Sexp) (st : σ) (s : State),
    J st → Gives s (replaceMembers member place st x) fun r _ => J r.1
  | .atom a, st, s, h => by
    unfold replaceMembers
    split
    · exact hp _ _ _ _ h
    · exact gives_pure h
  | .expr xs, st, s, h => by
    have loop : Gives s (do
        let r ← forIn' xs (st, (#[] : Array Telos.Sexp)) fun x _ r => do
          let (st', x') ← replaceMembers member place r.1 x
          pure (ForInStep.yield (st', r.2.push x'))
        pure (r.1, Telos.Sexp.expr r.2.toList)) fun r _ => J r.1 := by
      refine (gives_forIn' (J := fun (r : σ × Array Telos.Sexp) _ => J r.1) (b := (st, #[])) h fun x hx r s hr => ?_).bind
        fun r _ hr => gives_pure hr
      exact (gives_replace hp x r.1 s hr).bind fun r _ hr => gives_pure hr
    unfold replaceMembers
    split
    · split
      · exact hp _ _ _ _ h
      · exact loop
    · exact loop

/-- How Telos replaces an instance in the sort of a field. -/
def putRef (nest t : Nat) (tpl : Template) (i : Nat) (env : Scope) : Explore × Telos.Frontend.NameMap Entry × Nat → Nat →
    List Telos.Sexp → M ((Explore × Telos.Frontend.NameMap Entry × Nat) × Telos.Sexp) :=
  fun (ex, bindings, n) k args => do
    let args ← args.mapM fun x => readSortIn nest tpl.upto env x
    let (ex, T) ← refInstance t tpl ex (some i) k args
    let x := s!" ref{n}"
    return ((ex, bindings.insert x (.sort T), n + 1), Telos.Sexp.atom x)

theorem gives_field {t : Nat} {tpl : Template} {nest i : Nat} {env : Scope} {member : String → Option Nat}
    {key : Nat × List TypeNode} (ty : Telos.Sexp) (ex : Explore) (h : Names key ex) (s : State) :
    Gives s (replaceMembers member (putRef nest t tpl i env) (ex, env.bindings, 0) ty) fun r _ => Names key r.1.1 := by
  refine gives_replace (J := fun r : Explore × Telos.Frontend.NameMap Entry × Nat => Names key r.1) (fun st k args s hst => ?_) ty _ s h
  exact gives_any.bind fun args _ _ => (gives_reference hst _).bind fun r _ h => gives_pure h

/-- The first instance that is named is the one that is asked for. -/
theorem reference_first (t : Nat) (tpl : Template) (k : Nat) (args : List TypeNode) {s : State}
    (h : s.instances[(t, k, args)]? = none) : Gives s (refInstance t tpl {} none k args) fun r _ => Names (k, args) r.1 := by
  unfold refInstance
  refine gives_get ?_
  rw [h]
  dsimp only
  rw [Array.findIdx?_empty]
  exact gives_any.bind fun id _ _ => gives_pure rfl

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

/-! ### The table of the instances -/

/-- What puts the `j`th instance in the table, unless it is there. -/
def place (t : Nat) (ex : Explore) (built : Array (Option TypeNode)) (name : Nat → String) (j : Nat) (_ : PUnit) :
    M (ForInStep PUnit) :=
  match ex.keys[j]? with
  | some (k', as) => do
    if (← get).instances.contains (t, k', as) then pure (ForInStep.yield PUnit.unit)
    else match built.getD j none with
      | some T => do
        modify fun st => { st with
          instances := st.instances.insert (t, k', as) T,
          instOf := st.instOf.insert (name j) (t, k', as) }
        pure (ForInStep.yield PUnit.unit)
      | _ => pure (ForInStep.yield PUnit.unit)
  | _ => pure (ForInStep.done PUnit.unit)

variable {t : Nat} {ex : Explore} {built : Array (Option TypeNode)} {name : Nat → String}

theorem grows_insert {s : State} {key : Nat × Nat × List TypeNode} (h : s.instances.contains key = false) (T : TypeNode)
    (x : String) : Grows s { s with instances := s.instances.insert key T, instOf := s.instOf.insert x key } := by
  refine ⟨fun k U hk => ?_, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  change (s.instances.insert key T)[k]? = some U
  rw [Std.HashMap.getElem?_insert]
  split
  · rename_i he
    obtain rfl := eq_of_beq he
    rw [Std.HashMap.contains_eq_isSome_getElem?, hk] at h
    contradiction
  · exact hk

/-- What the round for `key` does in the state `s`. -/
theorem place_run {j k : Nat} {args : List TypeNode} (h : ex.keys[j]? = some (k, args)) (b : PUnit) (s : State) :
    place t ex built name j b s = .ok (.yield PUnit.unit) (match s.instances.contains (t, k, args), built.getD j none with
      | false, some T => { s with
          instances := s.instances.insert (t, k, args) T, instOf := s.instOf.insert (name j) (t, k, args) }
      | _, _ => s) := by
  unfold place
  rw [h]
  dsimp only
  change (if s.instances.contains (t, k, args) = true then (pure (ForInStep.yield PUnit.unit) : M (ForInStep PUnit)) else _) s = _
  cases s.instances.contains (t, k, args) with
  | true => rfl
  | false => cases built.getD j none <;> rfl

theorem keeps_place (j : Nat) (b : PUnit) : Keeps (place t ex built name j b) := by
  refine ⟨fun s => ?_⟩
  cases h : ex.keys[j]? with
  | none =>
    unfold place
    rw [h]
    exact Grows.refl s
  | some key =>
    rw [place_run h]
    dsimp only
    cases hc : s.instances.contains (t, key.1, key.2) with
    | true => exact Grows.refl s
    | false =>
      cases built.getD j none with
      | none => exact Grows.refl s
      | some T => exact grows_insert hc T _

theorem keeps_places {n : Nat} : Keeps (forIn [:n] PUnit.unit (place t ex built name)) := holds_range fun _ _ => keeps_place _ _

/-- Telos gives the first instance, which is in the table then. If it was there before, Telos has not built another. -/
theorem gives_places {k : Nat} {args : List TypeNode} (h : Names (k, args) ex) {s : State}
    (hb : ∀ T, s.instances[(t, k, args)]? = some T → built.getD 0 none = some T) : Gives s (do
      forIn [:ex.keys.size] PUnit.unit (place t ex built name)
      match built.getD 0 none with
        | some T => pure T
        | _ => throw "internal error: an instance was not built") fun T s' => s'.instances[(t, k, args)]? = some T := by
  cases hT : built.getD 0 none with
  | none => exact gives_any.bind fun _ _ _ => gives_throw
  | some T =>
    refine Gives.bind (P := fun _ s' => s'.instances[(t, k, args)]? = some T) ?_ fun _ _ h => gives_pure h
    have hl : List.range' 0 [:ex.keys.size].size 1 = 0 :: List.range' 1 (ex.keys.size - 1) 1 := by
      have := (Array.getElem?_eq_some_iff.mp h).1
      have : [:ex.keys.size].size = ex.keys.size - 1 + 1 := by simp; omega
      rw [this, List.range'_succ]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', hl, List.forIn_cons]
    refine Gives.bind (P := fun r s' => r = .yield PUnit.unit ∧ s'.instances[(t, k, args)]? = some T) ?_ fun r s1 hr => ?_
    · unfold Gives
      rw [place_run h]
      simp only [hT]
      cases hc : s.instances.contains (t, k, args) with
      | true =>
        obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp (Std.HashMap.contains_eq_isSome_getElem?.symm.trans hc)
        exact ⟨trivial, by rw [← hT, hb U hU]; exact hU⟩
      | false =>
        refine ⟨trivial, ?_⟩
        change (s.instances.insert (t, k, args) T)[_]? = _
        simp
    · obtain ⟨rfl, h1⟩ := hr
      refine gives_forIn (J := fun _ s' => s'.instances[(t, k, args)]? = some T) h1 fun j _ b s2 h2 => ?_
      have := (keeps_place (t := t) (ex := ex) (built := built) (name := name) j b).run s2
      unfold Gives
      split <;> rename_i he <;> rw [he] at this
      · exact this.instances _ _ h2
      · trivial

/-- What Telos has already of the instances `keys`. -/
theorem gives_known {γ : Type} {f : γ → State → Option TypeNode} {xs : Array γ} (s : State) :
    Gives s (xs.mapM fun x => do return f x (← get)) fun ys s' => s' = s ∧ ys = xs.map (f · s) := by
  have : ∀ (xs : List γ), Gives s (xs.mapM fun x => do return f x (← get)) fun ys s' => s' = s ∧ ys = xs.map (f · s) := by
    intro xs
    induction xs with
    | nil => rw [List.mapM_nil]; exact gives_pure ⟨rfl, rfl⟩
    | cons x xs ih =>
      rw [List.mapM_cons]
      refine Gives.bind (P := fun y s' => s' = s ∧ y = f x s) ⟨rfl, rfl⟩ fun y s' hy => ?_
      obtain ⟨rfl, rfl⟩ := hy
      refine ih.bind fun ys s' hys => ?_
      obtain ⟨rfl, rfl⟩ := hys
      exact gives_pure ⟨rfl, rfl⟩
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp]
  refine (this xs.toList).bind fun ys s' hys => ?_
  obtain ⟨rfl, rfl⟩ := hys
  exact gives_pure ⟨rfl, by cases xs; simp⟩

theorem keeps_instanceSucc {nest : Nat} (hr : ∀ upto l s, Keeps (readSortIn nest upto l s)) (t k : Nat) (args : List TypeNode) :
    Keeps (instanceOf (nest + 1) t k args) := by
  unfold instanceOf
  have field : ∀ (tpl : Template) (i : Nat) (env : Scope) (st : Explore × Telos.Frontend.NameMap Entry × Nat) (k : Nat)
      (args : List Telos.Sexp), Keeps (putRef nest t tpl i env st k args) := fun tpl i env st k args =>
    (holds_mapM fun x _ => hr _ _ _).bind fun _ => (keeps_reference _ _ _ _ _ _).bind fun _ => holds_pure _
  repeat' first
    | with_reducible exact hr _ _ _
    | with_reducible exact keeps_reference _ _ _ _ _ _
    | exact holds_replace (field _ _ _) _ _
    | exact keeps_places
    | keeps_step

theorem gives_instanceSucc {nest : Nat} (t k : Nat) (args : List TypeNode) (s : State) :
    Gives s (instanceOf (nest + 1) t k args) fun T s' => s'.instances[(t, k, args)]? = some T := by
  unfold instanceOf
  refine gives_get ?_
  cases h : s.instances[(t, k, args)]? with
  | some T => exact h
  | none =>
    refine gives_get ?_
    cases s.templates[t]? with
    | none => trivial
    | some tpl =>
      refine Gives.bind (reference_first t tpl k args h) fun ⟨ex, T0⟩ s1 h1 => ?_
      dsimp only at h1 ⊢
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      refine Gives.bind (gives_forIn (β := Explore × Array (List (List TypeNode))) (J := fun r _ => Names (k, args) r.1)
        (b := (ex, #[])) h1 fun i _ ⟨ex, fields⟩ s2 h1 => ?_) fun ⟨ex, fields⟩ s2 h1 => ?_
      · dsimp only at h1 ⊢
        split
        · split
          · refine Gives.bind (gives_forIn (β := Explore × List (List TypeNode)) (J := fun r _ => Names (k, args) r.1)
              (b := (ex, [])) h1 fun c _ ⟨ex, cs⟩ s3 h1 => ?_) fun ⟨ex, cs⟩ _ h1 => gives_pure h1
            refine Gives.bind (gives_forIn (β := Explore × List TypeNode) (J := fun r _ => Names (k, args) r.1)
              (b := (ex, [])) h1 fun f _ ⟨ex, fs⟩ s4 h1 => ?_) fun ⟨ex, fs⟩ _ h1 => gives_pure h1
            refine Gives.bind (gives_field _ ex h1 _) fun r _ h1 => ?_
            exact gives_any.bind fun T _ _ => gives_pure h1
          · exact gives_throw
        · exact gives_pure h1
      · dsimp only at h1 ⊢
        split
        · exact gives_throw
        · refine Gives.bind (gives_known s2) fun built s3 h2 => ?_
          obtain ⟨rfl, rfl⟩ := h2
          -- What was built before stays.
          have h3 : ∀ T, s3.instances[(t, k, args)]? = some T →
              (ex.keys.map fun x => s3.instances[(t, x.1, x.2)]?).getD 0 none = some T := by
            intro T hT
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, h1]
            exact hT
          generalize (ex.keys.map fun x => s3.instances[(t, x.1, x.2)]?) = known at h3 ⊢
          let J : Array (Option TypeNode) → State → Prop := fun b s =>
            ∀ T, s.instances[(t, k, args)]? = some T → b.getD 0 none = some T
          rw [Std.Legacy.Range.forIn_eq_forIn_range']
          refine Gives.bind (gives_forIn (J := J) h3 fun _ _ b s4 h4 => ?_) fun b s4 h4 => gives_places h1 h4
          rw [Std.Legacy.Range.forIn_eq_forIn_range']
          refine Gives.bind (gives_forIn (J := J) h4 fun i _ b s5 h5 => ?_) fun b s5 h5 => gives_pure h5
          split
          · rename_i hc
            -- What is built now was not there.
            refine Gives.bind (gives_forIn (J := fun b' s => s = s5 ∧ J b' s) ⟨rfl, h5⟩ fun m hm b' s6 ⟨h6, h7⟩ =>
              gives_pure ⟨h6, fun T hT => ?_⟩) fun b s6 h6 => gives_pure h6.2
            subst h6
            have h8 := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1 m hm
            have h9 : m ≠ 0 := by
              rintro rfl
              rw [h5 T hT] at h8
              contradiction
            have h10 := h7 T hT
            simp only [ForInStep.value, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
              Array.getElem?_setIfInBounds_ne h9] at h10 ⊢
            exact h10
          · exact gives_pure h5

theorem gives_zero (t k : Nat) (args : List TypeNode) (s : State) :
    Gives s (instanceOf 0 t k args) fun T s' => s'.instances[(t, k, args)]? = some T := by
  unfold instanceOf
  refine gives_get ?_
  cases h : s.instances[(t, k, args)]? with
  | some T => exact h
  | none => trivial

/-- **The instance that Telos gives is in its table.** -/
theorem gives_instanceOf : ∀ (nest t k : Nat) (args : List TypeNode) (s : State),
    Gives s (instanceOf nest t k args) fun T s' => s'.instances[(t, k, args)]? = some T
  | 0 => gives_zero
  | _ + 1 => gives_instanceSucc

theorem keeps_nested : ∀ nest, (∀ upto l s, Keeps (readSortIn nest upto l s)) ∧ ∀ t k args, Keeps (instanceOf nest t k args)
  | 0 => by
    have h : ∀ t k args, Keeps (instanceOf 0 t k args) := fun t k args => by unfold instanceOf; keeps
    exact ⟨holds_readSortIn h keeps_sortInstance, h⟩
  | nest + 1 =>
    have h := keeps_instanceSucc (keeps_nested nest).1
    ⟨holds_readSortIn h keeps_sortInstance, h⟩

theorem keeps_instanceOf (nest t k : Nat) (args : List TypeNode) : Keeps (instanceOf nest t k args) :=
  (keeps_nested nest).2 t k args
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
      keeps [hr _ _ _, quiet_reference _ _ _ _ _ _, holds_replace (place _ _ _) _ _]
    exact ⟨holds_readSortIn h quiet_sortInstance, h⟩

end Noesis.TelosTables
