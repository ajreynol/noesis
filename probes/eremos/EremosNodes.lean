import Init.Internal.Order.While
import Eremos.Reader
import EremosProofs.Meaning
import EremosProofs.Problem

/-!
# The nodes that Eremos builds

Eremos stores a term as a node, which names its arguments by their indices. Here we prove what
its store of nodes does: `mk` returns a node for the term it is asked for and changes no other term
(`mk_ok`), and `Reader.problem`, which drops the nodes that no assertion uses and numbers the others
again, changes no assertion (`problem_terms`).
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder Problem ReadM)

/-! ## The term of a node -/

/-- The term of node `i`. -/
def term (nodes : Array Node) (i : Nat) : SmtTerm := Problem.term { nodes } i

theorem term_eq {nodes : Array Node} {i : Nat} {n : Node} (hn : nodes[i]? = some n)
    (ha : ∀ a ∈ n.args, a < i) : term nodes i = n.op.toSmt (n.args.map (term nodes)) := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hn
  rw [term, Problem.term, Problem.terms, Problem.fold_getD _ _ _ hi]
  congr 1
  exact List.map_congr_left fun a h => by rw [ite_eq_left (ha a h)]; rfl

/-- The nodes `new` are the nodes `old` and maybe more. -/
def Grows {α : Type} (old new : Array α) : Prop := ∀ (i : Nat) (n : α), old[i]? = some n → new[i]? = some n

theorem Grows.refl {α : Type} (a : Array α) : Grows a a := fun _ _ h => h

theorem Grows.trans {α : Type} {a b c : Array α} (h : Grows a b) (h' : Grows b c) : Grows a c :=
  fun i n hi => h' i n (h i n hi)

theorem Grows.push {α : Type} (a : Array α) (x : α) : Grows a (a.push x) := by
  intro i n h
  have := (Array.getElem?_eq_some_iff.mp h).1
  rw [Array.getElem?_push_lt this]
  rw [← h, Array.getElem?_eq_getElem this]

theorem Grows.size {α : Type} {a b : Array α} (h : Grows a b) : a.size ≤ b.size := by
  apply Classical.byContradiction
  intro hlt
  have hlt : b.size < a.size := Nat.not_le.mp hlt
  have := h b.size a[b.size] (Array.getElem?_eq_getElem hlt)
  simp at this

/-- Every node refers to earlier ones only. -/
def Ordered (nodes : Array Node) : Prop :=
  ∀ (i : Nat) (n : Node), nodes[i]? = some n → ∀ a ∈ n.args, a < i

theorem term_grows {old new : Array Node} (h : Grows old new) (ho : Ordered old) :
    ∀ i < old.size, term new i = term old i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hn := Array.getElem?_eq_getElem hi
    have ha := ho i _ hn
    rw [term_eq hn ha, term_eq (h _ _ hn) ha]
    congr 1
    exact List.map_congr_left fun a hm => ih a (ha a hm) (Nat.lt_trans (ha a hm) hi)

/-! ## Steps of the reader -/

section steps

variable {α β : Type} {a a' : α} {b b' : Builder}

theorem bind_ok {x : ReadM α} {f : α → ReadM β} {r : β × Builder} :
    (x >>= f) b = .ok r ↔ ∃ a b', x b = .ok (a, b') ∧ f a b' = .ok r := by
  change (x b >>= fun p => f p.1 p.2) = _ ↔ _
  cases x b with
  | error e => simp [bind, Except.bind]
  | ok p =>
    obtain ⟨a, b⟩ := p
    simp only [bind, Except.bind, Except.ok.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨a, b, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨rfl, rfl⟩, h⟩ => h⟩

theorem pure_ok : (pure a : ReadM α) b = .ok (a', b') ↔ a = a' ∧ b = b' := by
  simp [pure, StateT.pure, Except.pure]

theorem get_ok {c : Builder} : (get : ReadM Builder) b = .ok (c, b') ↔ b = c ∧ b = b' := by
  simp [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure]

theorem modify_ok {f : Builder → Builder} {u : Unit} :
    (modify f : ReadM Unit) b = .ok (u, b') ↔ f b = b' := by
  simp [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure]

theorem malformed_ok {m : String} {r : α × Builder} :
    (Eremos.Reader.malformed m : ReadM α) b = .ok r ↔ False := by
  simp [Eremos.Reader.malformed, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind,
    Except.bind]

theorem unsupported_ok {m : String} {r : α × Builder} :
    (Eremos.Reader.unsupported m : ReadM α) b = .ok r ↔ False := by
  simp [Eremos.Reader.unsupported, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind,
    Except.bind]

end steps

/-! ## Adding a node -/

/-- The sorts of some nodes. -/
def sortsOf (sorts : Array Srt) (args : List Nat) : Option (List Srt) := args.mapM (sorts[·]?)

/-- What holds of every store of nodes. -/
structure Good (b : Builder) : Prop where
  ordered : Ordered b.nodes
  size : b.sorts.size = b.nodes.size
  sorts : ∀ (i : Nat) (n : Node), b.nodes[i]? = some n → (sortsOf b.sorts n.args).bind n.op.sort = b.sorts[i]?
  index : ∀ (n : Node) (i : Nat), b.index[n]? = some i → b.nodes[i]? = some n
  patterns : ∀ p ∈ b.patterns, ∀ t ∈ p.2, t < b.nodes.size

/-- `new` has the nodes of `old` and maybe more. -/
structure Adds (old new : Builder) : Prop where
  nodes : Grows old.nodes new.nodes
  sorts : Grows old.sorts new.sorts
  scopes : new.scopes = old.scopes

/-- `new` is `old` but for the nodes and their patterns, so names stand for what they did. -/
def SameNames (old new : Builder) : Prop :=
  new = { old with nodes := new.nodes, sorts := new.sorts, index := new.index, patterns := new.patterns }

/-- Node `i` has the sort `s` and the term `t`. -/
structure Has (b : Builder) (i : Nat) (s : Srt) (t : SmtTerm) : Prop where
  sort : b.sorts[i]? = some s
  term : term b.nodes i = t

theorem sortsOf_cons {sorts : Array Srt} {a : Nat} {args : List Nat} :
    sortsOf sorts (a :: args) = (sorts[a]?).bind fun s => (sortsOf sorts args).map (s :: ·) := by
  simp only [sortsOf, List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
  cases sorts[a]? with
  | none => rfl
  | some s => cases List.mapM (fun x => sorts[x]?) args <;> rfl

theorem sortsOf_lt {sorts : Array Srt} : ∀ {args : List Nat} {ss : List Srt},
    sortsOf sorts args = some ss → ∀ a ∈ args, a < sorts.size
  | [], _, _, _, h => by simp at h
  | b :: args, ss, h, a, ha => by
    rw [sortsOf_cons, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, h⟩ := h
    obtain ⟨ss', hss, -⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (Array.getElem?_eq_some_iff.mp hs).1
    · exact sortsOf_lt hss a ha

theorem sortsOf_grows {old new : Array Srt} (h : Grows old new) : ∀ {args : List Nat}
    {ss : List Srt}, sortsOf old args = some ss → sortsOf new args = some ss
  | [], _, h' => h'
  | a :: args, ss, h' => by
    rw [sortsOf_cons, Option.bind_eq_some_iff] at h' ⊢
    obtain ⟨s, hs, h'⟩ := h'
    obtain ⟨ss', hss, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact ⟨s, h _ _ hs, by rw [sortsOf_grows h hss]; rfl⟩

theorem Adds.refl (b : Builder) : Adds b b := ⟨.refl _, .refl _, rfl⟩

theorem Adds.trans {a b c : Builder} (h : Adds a b) (h' : Adds b c) : Adds a c :=
  ⟨h.nodes.trans h'.nodes, h.sorts.trans h'.sorts, h'.scopes.trans h.scopes⟩

theorem SameNames.refl (b : Builder) : SameNames b b := rfl

theorem SameNames.trans {a b c : Builder} (h : SameNames a b) (h' : SameNames b c) :
    SameNames a c := by
  rw [SameNames] at *
  rw [h', h]

theorem Has.lt {b : Builder} {i : Nat} {s : Srt} {t : SmtTerm} (h : Has b i s t) :
    i < b.sorts.size := (Array.getElem?_eq_some_iff.mp h.sort).1

theorem Has.adds {b b' : Builder} {i : Nat} {s : Srt} {t : SmtTerm} (h : Has b i s t)
    (hb : Good b) (ha : Adds b b') : Has b' i s t :=
  ⟨ha.sorts _ _ h.sort, (term_grows ha.nodes hb.ordered i (hb.size ▸ h.lt)).trans h.term⟩

/-- What a step of the reader does that only builds nodes: it returns a node of the sort `s` for
the term `t`. -/
structure Makes (b b' : Builder) (i : Nat) (s : Srt) (t : SmtTerm) : Prop where
  good : Good b'
  adds : Adds b b'
  names : SameNames b b'
  has : Has b' i s t

theorem Good.push {b : Builder} (hb : Good b) {op : Op} {args : List Nat} {ss : List Srt} {s : Srt}
    (ha : sortsOf b.sorts args = some ss) (hs : op.sort ss = some s) :
    Good { b with
      nodes := b.nodes.push ⟨op, args⟩, sorts := b.sorts.push s
      index := b.index.insert ⟨op, args⟩ b.nodes.size } where
  ordered i n hn a h := by
    rw [Array.getElem?_push] at hn
    split at hn
    · obtain rfl := Option.some.inj hn
      have := sortsOf_lt ha a h
      have := hb.size
      omega
    · exact hb.ordered i n hn a h
  size := by simp [hb.size]
  sorts i n hn := by
    rw [Array.getElem?_push] at hn
    split at hn
    · rename_i hi
      obtain rfl := Option.some.inj hn
      rw [sortsOf_grows (.push _ _) ha, hi, ← hb.size, Array.getElem?_push_size]
      exact hs
    · have hi := (Array.getElem?_eq_some_iff.mp hn).1
      have h := hb.sorts i n hn
      have hss : ∃ ss, sortsOf b.sorts n.args = some ss := by
        cases hss : sortsOf b.sorts n.args with
        | some ss => exact ⟨ss, rfl⟩
        | none =>
          rw [hss, Array.getElem?_eq_getElem (hb.size ▸ hi)] at h
          contradiction
      obtain ⟨ss, hss⟩ := hss
      rw [sortsOf_grows (.push _ _) hss, Array.getElem?_push_lt (hb.size ▸ hi),
        ← Array.getElem?_eq_getElem, ← h, hss]
  index n i h := by
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · rename_i he
      obtain rfl := Option.some.inj h
      rw [← eq_of_beq he, Array.getElem?_push_size]
    · exact Grows.push _ _ _ _ (hb.index n i h)
  patterns p hp t ht := by
    have := hb.patterns p hp t ht
    rw [Array.size_push]
    omega

/-- **`mk` returns a node for the term that it is asked for**, and changes no other. -/
theorem mk_ok {op : Op} {args : List Nat} {name : String} {b b' : Builder} {i : Nat} (hb : Good b)
    (h : Eremos.Reader.mk op args name b = .ok (i, b')) :
    ∃ ss s, sortsOf b.sorts args = some ss ∧ op.sort ss = some s ∧
      Makes b b' i s (op.toSmt (args.map (term b.nodes))) := by
  simp only [Eremos.Reader.mk, bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  cases hj : b.index[(⟨op, args⟩ : Node)]? with
  | some j =>
    simp only [hj, pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    have hn := hb.index _ _ hj
    have hs := hb.sorts _ _ hn
    have hi := (Array.getElem?_eq_some_iff.mp hn).1
    rw [Array.getElem?_eq_getElem (hb.size ▸ hi)] at hs
    obtain ⟨ss, hss, hs⟩ := Option.bind_eq_some_iff.mp hs
    exact ⟨ss, _, hss, hs, hb, .refl _, .refl _, Array.getElem?_eq_getElem _,
      term_eq hn (hb.ordered _ _ hn)⟩
  | none =>
    simp only [hj] at h
    cases hs : (args.mapM (b.sorts[·]?)).bind op.sort with
    | none => simp only [hs, malformed_ok] at h
    | some s =>
      simp only [hs] at h
      obtain ⟨ss, hss, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      have hg := hb.push hss hs
      refine ⟨ss, s, hss, hs, hg, ⟨.push _ _, .push _ _, rfl⟩, rfl, ?_, ?_⟩
      · rw [← hb.size]; exact Array.getElem?_push_size
      · have hn : (b.nodes.push ⟨op, args⟩)[b.nodes.size]? = some ⟨op, args⟩ :=
          Array.getElem?_push_size
        refine (term_eq hn (hg.ordered _ _ hn)).trans ?_
        congr 1
        exact List.map_congr_left fun a ha =>
          term_grows (.push _ _) hb.ordered a (hg.ordered _ _ hn a ha)

/-! ## Dropping the nodes that no assertion uses -/

/-- Mark the nodes `l` as used. -/
def mark (used : Array Bool) (l : List Nat) : Array Bool :=
  l.foldl (fun used a => used.setIfInBounds a true) used

def Used (used : Array Bool) (i : Nat) : Prop := used.getD i false = true

instance (used : Array Bool) (i : Nat) : Decidable (Used used i) :=
  inferInstanceAs (Decidable (_ = _))

/-- How many nodes are not used. -/
def unused (used : Array Bool) : Nat := used.toList.countP (! ·)

theorem used_set (used : Array Bool) (a i : Nat) :
    Used (used.setIfInBounds a true) i ↔ Used used i ∨ i = a ∧ a < used.size := by
  simp only [Used, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : a = i
  · subst h
    by_cases ha : a < used.size <;> simp [ha]
  · have : ¬i = a := fun e => h e.symm
    simp [h, this]

theorem used_mark {l : List Nat} : ∀ {used : Array Bool} {i : Nat},
    Used (mark used l) i ↔ Used used i ∨ i ∈ l ∧ i < used.size := by
  induction l with
  | nil => intro used i; simp [mark]
  | cons a l ih =>
    intro used i
    have := ih (used := used.setIfInBounds a true) (i := i)
    rw [mark, List.foldl_cons]
    rw [mark] at this
    rw [this, used_set, Array.size_setIfInBounds, List.mem_cons]
    constructor
    · rintro ((h | ⟨rfl, h⟩) | ⟨h, h'⟩)
      · exact .inl h
      · exact .inr ⟨.inl rfl, h⟩
      · exact .inr ⟨.inr h, h'⟩
    · rintro (h | ⟨rfl | h, h'⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨rfl, h'⟩)
      · exact .inr ⟨h, h'⟩

theorem size_mark {l : List Nat} : ∀ {used : Array Bool}, (mark used l).size = used.size := by
  induction l with
  | nil => intro used; rfl
  | cons a l ih => intro used; rw [mark, List.foldl_cons]; exact ih.trans (by simp)

/-- Marking a node that is not used leaves fewer that are not. -/
theorem unused_set (used : Array Bool) (a : Nat) (h : a < used.size) (hu : ¬Used used a) :
    unused (used.setIfInBounds a true) < unused used := by
  have hf : used[a] = false := by
    simpa [Used, Array.getD_eq_getD_getElem?, h] using hu
  have ha : a < used.toList.length := by simpa using h
  simp only [unused, Array.toList_setIfInBounds]
  rw [List.countP_set ha]
  have hp : 0 < used.toList.countP (! ·) :=
    List.countP_pos_iff.mpr ⟨used[a], by simp, by simp [hf]⟩
  simp only [Array.getElem_toList, hf, Bool.not_false, Bool.not_true, ite_true, ite_false,
    Bool.false_eq_true]
  omega

theorem unused_set_le (used : Array Bool) (a : Nat) :
    unused (used.setIfInBounds a true) ≤ unused used := by
  by_cases h : a < used.size
  · by_cases hu : Used used a
    · have : used.setIfInBounds a true = used := by
        apply Array.ext (by simp)
        intro i h1 h2
        rw [Array.getElem_setIfInBounds h2]
        split
        · subst_vars
          simpa [Used, Array.getD_eq_getD_getElem?, h] using hu.symm
        · rfl
      rw [this]
    · exact Nat.le_of_lt (unused_set used a h hu)
  · rw [Array.setIfInBounds_eq_of_size_le (Nat.not_lt.mp h)]

theorem unused_mark_le {l : List Nat} : ∀ (used : Array Bool), unused (mark used l) ≤ unused used := by
  induction l with
  | nil => intro used; exact Nat.le_refl _
  | cons a l ih =>
    intro used
    rw [mark, List.foldl_cons]
    exact Nat.le_trans (ih _) (unused_set_le used a)

/-- The arguments of used nodes are used. -/
def Closed (nodes : Array Node) (used : Array Bool) : Prop :=
  ∀ (i : Nat) (n : Node), nodes[i]? = some n → Used used i → ∀ a ∈ n.args, Used used a

/-- Go through the nodes, the last one first, and mark the arguments of used ones. -/
def pass (nodes : Array Node) (used : Array Bool) : Array Bool :=
  Nat.foldRev nodes.size (init := used) fun i _ used =>
    if used.getD i false then nodes[i].args.foldl (·.setIfInBounds · true) used else used

/-- What a loop over marks keeps: nothing is unmarked. -/
structure Marks (old new : Array Bool) : Prop where
  size : new.size = old.size
  used : ∀ i, Used old i → Used new i
  unused : unused new ≤ unused old

theorem Marks.refl (used : Array Bool) : Marks used used := ⟨rfl, fun _ h => h, Nat.le_refl _⟩

theorem Marks.trans {a b c : Array Bool} (h : Marks a b) (h' : Marks b c) : Marks a c :=
  ⟨h'.size.trans h.size, fun i hi => h'.used i (h.used i hi), Nat.le_trans h'.unused h.unused⟩

theorem Marks.mark (used : Array Bool) (l : List Nat) : Marks used (mark used l) :=
  ⟨size_mark, fun _ h => used_mark.mpr (.inl h), unused_mark_le used⟩

theorem foldRev_closed {nodes : Array Node} (ho : Ordered nodes) : ∀ (k : Nat) (hk : k ≤ nodes.size)
    (used : Array Bool), used.size = nodes.size →
    let new := Nat.foldRev k (init := used) fun i (h : i < k) used =>
      if used.getD i false then EremosNodes.mark used (nodes[i]'(Nat.lt_of_lt_of_le h hk)).args else used
    Marks used new ∧ (∀ i, k ≤ i → Used new i → Used used i) ∧
      ∀ (i : Nat) (n : Node), i < k → nodes[i]? = some n → Used new i → ∀ a ∈ n.args, Used new a
  | 0, _, used, _ => ⟨.refl _, fun _ _ h => h, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk, used, hs => by
    intro new
    have hn := Array.getElem?_eq_getElem (xs := nodes) (i := k) hk
    have hargs := ho k _ hn
    -- The marks after node `k`.
    let first := if used.getD k false then EremosNodes.mark used (nodes[k]'hk).args else used
    have h1 : Marks used first := by
      simp only [first]; split
      · exact .mark _ _
      · exact .refl _
    have h2 : ∀ i, k ≤ i → Used first i → Used used i := by
      intro i hi h
      simp only [first] at h
      split at h
      · rcases used_mark.mp h with h | ⟨h, -⟩
        · exact h
        · exact absurd (hargs i h) (Nat.not_lt.mpr hi)
      · exact h
    have h3 : Used first k → ∀ a ∈ (nodes[k]'hk).args, Used first a := by
      intro h a ha
      have hu : used.getD k false = true := h2 k (Nat.le_refl _) h
      have hak := hargs a ha
      simp only [first, hu, ite_true]
      exact used_mark.mpr (.inr ⟨ha, by omega⟩)
    obtain ⟨i1, i2, i3⟩ := foldRev_closed ho k (by omega) first (h1.size.trans hs)
    have hnew : new = Nat.foldRev k (init := first) fun i (h : i < k) used =>
      if used.getD i false then EremosNodes.mark used (nodes[i]'(by omega)).args else used :=
      Nat.foldRev_succ ..
    rw [← hnew] at i1 i2 i3
    refine ⟨h1.trans i1, fun i hi h => h2 i (by omega) (i2 i (by omega) h), ?_⟩
    intro i n hi hin h a ha
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact i3 i n hi hin h a ha
    · obtain rfl := Option.some.inj (hn.symm.trans hin)
      exact i1.used a (h3 (i2 i (Nat.le_refl _) h) a ha)

theorem pass_ok {nodes : Array Node} (ho : Ordered nodes) {used : Array Bool}
    (hs : used.size = nodes.size) : Marks used (pass nodes used) ∧ Closed nodes (pass nodes used) := by
  obtain ⟨h1, -, h3⟩ := foldRev_closed ho nodes.size (Nat.le_refl _) used hs
  exact ⟨h1, fun i n hn => h3 i n (Array.getElem?_eq_some_iff.mp hn).1 hn⟩

/-- A loop ends if a number gets smaller each time, and what it keeps holds at the end. -/
theorem loop_ok {β : Type} (f : Unit → β → Id (ForInStep β)) (I Q : β → Prop) (m : β → Nat)
    (h : ∀ s, I s → match (f () s).run with
      | .done t => Q t
      | .yield t => I t ∧ m t < m s) (l : Lean.Loop) (s : β) (hs : I s) :
    Q (forIn l s f : Id β).run := by
  induction hk : m s using Nat.strongRecOn generalizing s with
  | ind k ih =>
    change Q (Lean.Loop.forIn l s f).run
    rw [Lean.Loop.forIn_eq_of_monadTail]
    have := h s hs
    change Q (Id.run (match (f () s).run with
      | .done t => pure t
      | .yield t => Lean.Loop.forIn l t f))
    cases hf : (f () s).run with
    | done t => rw [hf] at this; exact this
    | yield t =>
      rw [hf] at this
      exact ih (m t) (hk ▸ this.2) t this.1 rfl

theorem forIn_rel {α β : Type} (R : β → β → Prop) (hr : ∀ s, R s s)
    (ht : ∀ {a b c}, R a b → R b c → R a c) (f : α → β → Id (ForInStep β)) : ∀ (l : List α) (s : β),
    (∀ a ∈ l, ∀ s, ∃ t, (f a s).run = .yield t ∧ R s t) → R s (forIn l s f : Id β).run
  | [], s, _ => hr s
  | a :: l, s, h => by
    obtain ⟨t, hf, hst⟩ := h a (by simp) s
    rw [List.forIn_cons]
    change R s (Id.run (match (f a s).run with
      | .done t => pure t
      | .yield t => forIn l t f))
    rw [hf]
    exact ht hst (forIn_rel R hr ht f l t fun a ha => h a (by simp [ha]))

theorem forIn_range {β : Type} (P : Nat → β → Prop) (f : Nat → β → Id (ForInStep β)) (n : Nat) (s : β)
    (h0 : P 0 s) (h : ∀ k < n, ∀ s, P k s → ∃ t, (f k s).run = .yield t ∧ P (k + 1) t) :
    P n (forIn [:n] s f : Id β).run := by
  have key : ∀ (m k : Nat) (s : β), k + m = n → P k s →
      P n (forIn (List.range' k m) s f : Id β).run := by
    intro m
    induction m with
    | zero => intro k s hk hs; obtain rfl : k = n := by omega
              exact hs
    | succ m ih =>
      intro k s hk hs
      obtain ⟨t, hf, ht⟩ := h k (by omega) s hs
      rw [List.range'_succ, List.forIn_cons]
      change P n (Id.run (match (f k s).run with
        | .done t => pure t
        | .yield t => forIn (List.range' (k + 1) m) t f))
      rw [hf]
      exact ih (k + 1) t (by omega) ht
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size] using key n 0 s (by omega) h0

theorem run_bind {α β : Type} {x : Id α} {f : α → Id β} {P : β → Prop} (Q : α → Prop)
    (hx : Q x.run) (h : ∀ a, Q a → P (f a).run) : P (x >>= f).run := h _ hx

/-- What the loop over the patterns does to the marks, and to the flag that says that it did. -/
def Changes (s t : Array Bool × Bool) : Prop :=
  Marks s.1 t.1 ∧ (t.2 = false → s.2 = false ∧ t.1 = s.1) ∧
    (t.2 = true → s.2 = true ∨ unused t.1 < unused s.1)

theorem Changes.refl (s : Array Bool × Bool) : Changes s s := ⟨.refl _, fun h => ⟨h, rfl⟩, .inl⟩

theorem Changes.trans {a b c : Array Bool × Bool} (h : Changes a b) (h' : Changes b c) :
    Changes a c := by
  refine ⟨h.1.trans h'.1, fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨hb, he⟩ := h'.2.1 hc
    obtain ⟨ha, he'⟩ := h.2.1 hb
    exact ⟨ha, he.trans he'⟩
  · rcases h'.2.2 hc with hb | hlt
    · rcases h.2.2 hb with ha | hlt
      · exact .inl ha
      · exact .inr (Nat.lt_of_le_of_lt h'.1.unused hlt)
    · exact .inr (Nat.lt_of_lt_of_le hlt h.1.unused)

/-- Marking one more node, if it is not marked yet. -/
theorem Changes.one {s : Array Bool × Bool} {t : Nat} (ht : t < s.1.size) (hu : ¬Used s.1 t) :
    Changes s (s.1.setIfInBounds t true, true) :=
  ⟨.mark s.1 [t], by simp, fun _ => .inr (unused_set s.1 t ht hu)⟩

/-- What is known of the new numbers and nodes after the first `k` nodes. -/
structure Renamed (nodes : Array Node) (used : Array Bool) (k : Nat) (s : Array Nat × Array Node) :
    Prop where
  size : s.1.size = nodes.size
  node : ∀ (i : Nat) (n : Node), i < k → nodes[i]? = some n → Used used i →
    (∀ a ∈ n.args, s.1.getD a 0 < s.1.getD i 0) ∧
      s.2[s.1.getD i 0]? = some ⟨n.op, n.args.map (s.1.getD · 0)⟩

theorem Renamed.term {nodes : Array Node} (ho : Ordered nodes) {used : Array Bool}
    (hc : Closed nodes used) {s : Array Nat × Array Node} (h : Renamed nodes used nodes.size s) :
    ∀ i < nodes.size, Used used i → EremosNodes.term s.2 (s.1.getD i 0) = EremosNodes.term nodes i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hu
    have hn := Array.getElem?_eq_getElem hi
    have ha := ho i _ hn
    obtain ⟨hlt, hn'⟩ := h.node i _ hi hn hu
    rw [term_eq hn ha, term_eq hn' (by simpa using hlt)]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun a hm =>
      ih a (ha a hm) (Nat.lt_trans (ha a hm) hi) (hc i _ hn hu a hm)

theorem Renamed.step {nodes : Array Node} (ho : Ordered nodes) {used : Array Bool}
    (hc : Closed nodes used) {k : Nat} (hk : k < nodes.size) {s : Array Nat × Array Node}
    (h : Renamed nodes used k s) (hu : Used used k) :
    Renamed nodes used (k + 1) (s.1.setIfInBounds k s.2.size, s.2.push
      ⟨(nodes.getD k default).op,
        (nodes.getD k default).args.map ((s.1.setIfInBounds k s.2.size).getD · 0)⟩) := by
  have hother : ∀ a, a ≠ k → (s.1.setIfInBounds k s.2.size).getD a 0 = s.1.getD a 0 := by
    intro a ha
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    rw [ite_eq_right (fun e => ha e.symm)]
  have hself : (s.1.setIfInBounds k s.2.size).getD k 0 = s.2.size := by
    simp [Array.getD_eq_getD_getElem?, h.size, hk]
  have hkn := Array.getElem?_eq_getElem hk
  refine ⟨by simp [h.size], ?_⟩
  intro i n hi hn hui
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · have ha := ho i n hn
    obtain ⟨h1, h2⟩ := h.node i n hi hn hui
    simp only
    rw [hother i (by omega)]
    refine ⟨fun a hm => ?_, ?_⟩
    · have := ha a hm
      rw [hother a (by omega)]
      exact h1 a hm
    · rw [Grows.push _ _ _ _ h2]
      congr 2
      exact List.map_congr_left fun a hm => by
        have := ha a hm
        rw [hother a (by omega)]
  · obtain rfl := Option.some.inj (hkn.symm.trans hn)
    have ha := ho i _ hn
    simp only
    rw [hself]
    refine ⟨fun a hm => ?_, ?_⟩
    · have hlt := ha a hm
      rw [hother a (by omega)]
      have := (h.node a _ hlt (Array.getElem?_eq_getElem (Nat.lt_trans hlt hk))
        (hc i _ hn hu a hm)).2
      exact (Array.getElem?_eq_some_iff.mp this).1
    · rw [Array.getElem?_push_size]
      simp [Array.getD_eq_getD_getElem?, hk]

/-- `q` is `b` without unused nodes, and with the others numbered again. -/
def Cleaned (b : Builder) (asserts : Array Nat) (q : Problem) : Prop :=
  ∃ (used : Array Bool) (s : Array Nat × Array Node),
    (∀ a ∈ asserts, Used used a) ∧ Closed b.nodes used ∧ Renamed b.nodes used b.nodes.size s ∧
    q.nodes = s.2 ∧ q.asserts = asserts.map (s.1.getD · 0)

theorem problem_cleaned {b : Builder} (hb : Good b) {asserts : Array Nat}
    (ha : ∀ a ∈ asserts, a < b.nodes.size) : Cleaned b asserts (Eremos.Reader.problem b asserts) := by
  unfold Eremos.Reader.problem
  -- The assertions are used.
  refine run_bind (P := Cleaned b asserts)
    (fun used => used.size = b.nodes.size ∧ ∀ a ∈ asserts, Used used a) ?_ ?_
  · have he : (forIn asserts (Array.replicate b.nodes.size false) fun a used =>
        (pure (ForInStep.yield (used.setIfInBounds a true)) : Id _)) =
        mark (Array.replicate b.nodes.size false) asserts.toList := by
      rw [← Array.forIn_toList, List.forIn_pure_yield_eq_foldl]
      rfl
    refine (congrArg (fun used : Id (Array Bool) => used.run.size = b.nodes.size ∧
      ∀ a ∈ asserts, Used used.run a) he).mpr ?_
    refine ⟨size_mark.trans (by simp), fun a hm => used_mark.mpr (.inr ⟨by simpa using hm, ?_⟩)⟩
    simpa using ha a hm
  rintro first ⟨hsize, hfirst⟩
  -- So is what used nodes need.
  refine run_bind (P := Cleaned b asserts)
    (fun s => s.1.size = b.nodes.size ∧ Marks first s.1 ∧ Closed b.nodes s.1) ?_ ?_
  · refine loop_ok _
      (fun s => s.1.size = b.nodes.size ∧ Marks first s.1 ∧ (s.2 = false → Closed b.nodes s.1))
      (fun s => s.1.size = b.nodes.size ∧ Marks first s.1 ∧ Closed b.nodes s.1)
      (fun s => unused s.1 + s.2.toNat) ?_ _ (first, true) ⟨hsize, .refl _, by simp⟩
    rintro ⟨used, changed⟩ ⟨h1, h2, h3⟩
    cases changed with
    | false => exact ⟨h1, h2, h3 rfl⟩
    | true =>
      obtain ⟨p1, p2⟩ := pass_ok hb.ordered h1
      have key : Changes (pass b.nodes used, false) (Id.run (forIn b.patterns (pass b.nodes used, false)
          fun x s => match x with
            | (q, terms) =>
              if s.1.getD q false = true then do
                let s ← forIn terms (s.1, s.2) fun t s =>
                  if s.1.getD t false = true then (pure (ForInStep.yield (s.1, s.2)) : Id _)
                  else pure (ForInStep.yield (s.1.setIfInBounds t true, true))
                pure (ForInStep.yield (s.1, s.2))
              else pure (ForInStep.yield (s.1, s.2)))) := by
        let R (s t : Array Bool × Bool) : Prop := s.1.size = b.nodes.size → Changes s t
        have hr : ∀ s, R s s := fun s _ => .refl s
        have ht : ∀ {a b c}, R a b → R b c → R a c := fun h h' hs =>
          (h hs).trans (h' ((h hs).1.size.trans hs))
        rw [← Array.forIn_toList]
        refine forIn_rel R hr ht _ _ _ ?_ (p1.size.trans h1)
        rintro ⟨q, terms⟩ hq s
        have hterms := hb.patterns _ (Array.mem_toList_iff.mp hq)
        dsimp only
        split
        · refine ⟨_, rfl, ?_⟩
          refine forIn_rel R hr ht _ _ _ ?_
          intro t htm s
          split
          · exact ⟨_, rfl, hr _⟩
          · rename_i hu
            exact ⟨_, rfl, fun hs => .one (hs ▸ hterms t htm) hu⟩
        · exact ⟨_, rfl, hr _⟩
      -- The marks after this round.
      have done : ∀ r : Array Bool × Bool, Changes (pass b.nodes used, false) r →
          (r.1.size = b.nodes.size ∧ Marks first r.1 ∧ (r.2 = false → Closed b.nodes r.1)) ∧
            unused r.1 + r.2.toNat < unused used + 1 := by
        rintro ⟨new, again⟩ ⟨k1, k2, k3⟩
        refine ⟨⟨(k1.size.trans p1.size).trans h1, h2.trans (p1.trans k1), fun hf => ?_⟩, ?_⟩
        · rw [(k2 hf).2]; exact p2
        · have hle := Nat.le_trans k1.unused p1.unused
          have hle' := p1.unused
          cases again with
          | false => exact Nat.lt_succ_of_le hle
          | true =>
            rcases k3 rfl with h | h
            · contradiction
            · exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le h hle')
      exact done _ key
  rintro ⟨used, changed⟩ ⟨h1, h2, h3⟩
  -- The new numbers.
  refine run_bind (P := Cleaned b asserts) (Renamed b.nodes used b.nodes.size) ?_ ?_
  · refine forIn_range (Renamed b.nodes used) _ _ _ ⟨by simp, by simp⟩ ?_
    intro k hk s hs
    by_cases hu : Used used k
    · refine ⟨_, congrArg Id.run (ite_eq_left hu), hs.step hb.ordered h3 hk hu⟩
    · refine ⟨_, congrArg Id.run (ite_eq_right hu), hs.size, ?_⟩
      intro i n hi hn hui
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hs.node i n hi hn hui
      · exact absurd hui hu
  intro s hs
  exact ⟨used, s, fun a hm => h2.used a (hfirst a hm), h3, hs, rfl, rfl⟩

/-- **Dropping and renumbering nodes changes no assertion.** -/
theorem problem_terms {b : Builder} (hb : Good b) {asserts : Array Nat}
    (ha : ∀ a ∈ asserts, a < b.nodes.size) :
    (Eremos.Reader.problem b asserts).asserts.toList.map (Eremos.Reader.problem b asserts).term =
      asserts.toList.map (term b.nodes) := by
  obtain ⟨used, s, h1, h2, h3, h4, h5⟩ := problem_cleaned hb ha
  rw [h5, Array.toList_map, List.map_map]
  refine List.map_congr_left fun a hm => ?_
  have hm := Array.mem_toList_iff.mp hm
  have := h3.term hb.ordered h2 a (ha a hm) (h1 a hm)
  rw [← this, ← h4]
  rfl

end Noesis.EremosNodes
