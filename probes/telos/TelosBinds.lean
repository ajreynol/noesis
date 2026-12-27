import TelosCommands
import TelosBlocks

/-!
# What Telos declares for a block of datatypes

For each datatype, in the order of the block, Telos declares its sort, and then each constructor and
its selectors.
-/

namespace Noesis.TelosBinds

set_option autoImplicit false

open Smtm SmtEval Eo
open SmtLib.Syntax (SortScope)
open Telos (Node Op Kind TypeNode DtDecl)
open Telos.Frontend (unquote sexpText)
open Telos.Frontend.Elab (M Entry Globals canon sourceName mkDt)
open TelosState TelosNodes TelosNames TelosVariables TelosDeclarations TelosCommands TelosBlocks
open TelosTables (Keeps)

variable {W : Whole} {α β : Type} {E : Env W}

/-! ## Entries that are added one by one -/

/-- `E` with the entries `es`, before the command ends. -/
def pushes (E : Env W) (es : List (String × Entry)) : Env W := { E with globals := es.foldl (push E.now) E.globals }

/-- If `x` succeeds, then it has added the entries `es`. -/
def Binds (E : Env W) (x : M α) (es : List (String × Entry)) (P : α → Prop) : Prop :=
  ∀ es0, Moves (pushes E es0) (pushes E (es0 ++ es)) x P

theorem find_push {now : Nat} : ∀ (es : List (String × Entry)) (g : Globals), (es.map (·.1)).Nodup →
    (∀ d ∈ es, (es.foldl (push now) g).find? d.1 =
      some ((now, d.2 :: (((g.find? d.1).getD []).head?.map (·.2)).getD []) :: (g.find? d.1).getD [])) ∧
      ∀ k ∉ es.map (·.1), (es.foldl (push now) g).find? k = g.find? k
  | [], _, _ => ⟨fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl⟩
  | d :: es, g, h => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨h1, h2⟩ := find_push es (push now g d) h.2
    rw [List.foldl_cons]
    refine ⟨fun c hc => ?_, fun k hk => ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · rw [h2 _ h.1]
        unfold push
        rw [find_insert, ite_eq_left rfl]
      · have h3 : d.1 ≠ c.1 := fun h3 => h.1 (h3 ▸ List.mem_map.mpr ⟨c, hc, rfl⟩)
        rw [h1 c hc, show (push now g d).find? c.1 = g.find? c.1 by unfold push; rw [find_insert, ite_eq_right h3]]
    · rw [List.map_cons, List.mem_cons, not_or] at hk
      rw [h2 k hk.2]
      unfold push
      rw [find_insert, ite_eq_right fun h => hk.1 h.symm]

/-- The same if all names are new and different. -/
def adds (E : Env W) (es : List (String × Entry)) : Env W :=
  { E with globals := es.foldl (fun g d => g.insert d.1 [(E.now, [d.2])]) E.globals }

/-- The entries have new names, all different. -/
def Unused (E : Env W) (es : List (String × Entry)) : Prop :=
  (es.map (·.1)).Nodup ∧ ∀ d ∈ es, E.globals.find? d.1 = none

theorem push_all {now : Nat} : ∀ {es : List (String × Entry)} {g : Globals}, (es.map (·.1)).Nodup → (∀ d ∈ es, g.find? d.1 = none) →
    es.foldl (push now) g = es.foldl (fun g d => g.insert d.1 [(now, [d.2])]) g
  | [], _, _, _ => rfl
  | d :: es, g, h, hn => by
    rw [List.map_cons, List.nodup_cons] at h
    have h1 : push now g d = g.insert d.1 [(now, [d.2])] := by unfold push; rw [hn d (.head _)]; rfl
    rw [List.foldl_cons, List.foldl_cons, h1]
    refine push_all h.2 fun c hc => ?_
    rw [find_insert, ite_eq_right fun h3 : d.1 = c.1 => h.1 (h3 ▸ List.mem_map.mpr ⟨c, hc, rfl⟩)]
    exact hn c (.tail _ hc)

theorem Unused.pushes {es : List (String × Entry)} (h : Unused E es) : pushes E es = adds E es := by
  unfold TelosBinds.pushes adds
  rw [push_all h.1 h.2]

theorem Binds.bind {x : M α} {f : α → M β} {es es' : List (String × Entry)} {P : α → Prop} {Q : β → Prop}
    (h : Binds E x es P) (hf : ∀ a, P a → Binds E (f a) es' Q) (hk : ∀ a, Keeps (f a) := by keeps) : Binds E (x >>= f) (es ++ es') Q := by
  intro es0
  rw [← List.append_assoc]
  exact (h es0).bind fun a ha => hf a ha _

theorem binds_yields {x : M α} {f : α → M β} {es : List (String × Entry)} {P : α → Prop} {Q : β → Prop}
    (h : ∀ E : Env W, Yields E x P) (hf : ∀ a, P a → Binds E (f a) es Q) (hk : ∀ a, Keeps (f a) := by keeps) : Binds E (x >>= f) es Q :=
  fun es0 => (h _).moves.bind fun a ha => hf a ha es0

theorem binds_pure {a : α} {P : α → Prop} (h : P a) : Binds E (pure a) [] P := by
  intro es0
  rw [List.append_nil]
  exact (yields_pure h).moves

theorem Binds.mono {x : M α} {es : List (String × Entry)} {P Q : α → Prop} (h : Binds E x es P)
    (hq : ∀ a, P a → Q a) : Binds E x es Q := fun es0 => (h es0).mono hq

theorem Binds.last {x : M α} {es : List (String × Entry)} {P : α → Prop} (h : Binds E x (es ++ []) P) :
    Binds E x es P := by rwa [List.append_nil] at h

theorem binds_bind (name : String) (e : Entry) :
    Binds E (Telos.Frontend.Elab.bind name e) [(canon name, e)] fun _ => True := by
  intro es0
  have key := moves_push (E := pushes E es0) (name := name) (e := e)
  have : pushes E (es0 ++ [(canon name, e)]) =
      { pushes E es0 with globals := push (pushes E es0).now (pushes E es0).globals (canon name, e) } := by
    unfold pushes
    rw [List.foldl_append]
    rfl
  rw [this]
  exact key

/-- The same for a loop. `C` is what is known of each element after its round. -/
theorem binds_each {g : α → List (String × Entry)} {C : α → Prop} : ∀ {xs : List α} {f : α → PUnit → M (ForInStep PUnit)},
    (∀ a ∈ xs, Binds E (f a ⟨⟩) (g a) fun r => r = .yield ⟨⟩ ∧ C a) → (hk : ∀ a b, Keeps (f a b) := by keeps) →
      Binds E (forIn xs PUnit.unit f) (xs.flatMap g) fun _ => ∀ a ∈ xs, C a
  | [], f, _, _ => by
    rw [List.forIn_nil]
    exact binds_pure fun _ h => (List.not_mem_nil h).elim
  | x :: xs, f, h, hk => by
    rw [List.forIn_cons, List.flatMap_cons]
    refine (h x (.head _)).bind fun r ⟨hr, hx⟩ => ?_
    subst hr
    refine (binds_each (fun a ha => h a (.tail _ ha)) hk).mono fun _ hxs a ha => ?_
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hx
    · exact hxs a ha

theorem binds_forIn {g : α → List (String × Entry)} {xs : List α} {f : α → PUnit → M (ForInStep PUnit)}
    (h : ∀ a ∈ xs, Binds E (f a ⟨⟩) (g a) (· = .yield ⟨⟩)) (hk : ∀ a b, Keeps (f a b) := by keeps) :
    Binds E (forIn xs PUnit.unit f) (xs.flatMap g) fun _ => True :=
  (binds_each (C := fun _ => True) (fun a ha => (h a ha).mono fun _ hr => ⟨hr, trivial⟩) hk).mono fun _ _ => trivial

/-! ## A block -/

/-- The entries of the datatype `T`. -/
def entriesOf (name : String) (cs : Constructors) (T : TypeNode) : List (String × Entry) :=
  (canon name, .sort T) :: cs.zipIdx.flatMap fun c =>
    (canon c.1.1, .cons T c.2 (.const (.dtCons T c.2))) ::
      c.1.2.zipIdx.map fun s => (canon s.1.1, .sel T c.2 s.2 (.const (.dtSel T c.2 s.2)))

/-- The sort of the datatype at `i`. -/
def sortAt (names : List String) (fields : List (List (List TypeNode))) (order : List Nat) (i : Nat) : TypeNode :=
  .datatype (sourceName (names.getD i "")) (blockOf sourceName names fields order)

/-- The entries of a block. -/
def blockEntries (names : List String) (ctors : List Constructors) (fields : List (List (List TypeNode))) :
    List (String × Entry) :=
  (orderOf names ctors).flatMap fun i =>
    entriesOf (names.getD i "") (ctors.getD i []) (sortAt names fields (orderOf names ctors) i)

/-- A declaration of constructors, as Telos reads it. -/
def bodySexp (cs : Constructors) : Telos.Sexp :=
  .expr (cs.map fun c => .expr (.atom c.1 :: c.2.map fun f => .expr [.atom f.1, f.2]))

theorem yields_all_same {γ : Type} {f : γ → M β} {g : γ → β} {xs : List γ} (h : ∀ x ∈ xs, Yields E (f x) (· = g x))
    (hk : ∀ x, Keeps (f x) := by keeps) : Yields E (xs.mapM f) (· = xs.map g) := by
  induction xs with
  | nil => exact yields_pure rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (h x (.head _)).bind fun y hy => (ih fun a ha => h a (.tail _ ha)).bind fun ys hys => ?_
    subst hy hys
    exact yields_pure rfl

/-- The part of `constructors` after the parameters. -/
theorem yields_list (cs : Constructors) : Yields E ((cs.map fun c => Telos.Sexp.expr (.atom c.1 :: c.2.map fun f => .expr [.atom f.1, f.2])).mapM
      (fun x => match x with
        | .atom c => pure (c, [])
        | .expr (.atom c :: sels) => do
          let sels ← sels.mapM fun
            | .expr [.atom s, ty] => pure (s, ty)
            | s => throw s!"bad selector {sexpText s}"
          pure (c, sels)
        | c => throw s!"bad constructor {sexpText c}" : Telos.Sexp → M (String × List (String × Telos.Sexp)))) (· = cs) := by
  rw [List.mapM_map]
  refine (yields_all_same (g := id) (fun c _ => ?_) fun c => by dsimp only [Function.comp]; keeps).mono fun a ha =>
    by rw [ha, List.map_id]
  change Yields E ((c.2.map fun f => Telos.Sexp.expr [.atom f.1, f.2]).mapM _ >>= _) _
  rw [List.mapM_map]
  refine (yields_all_same (g := id) (fun f _ => yields_pure rfl) fun f => by keeps).bind fun ss hs => ?_
  rw [hs, List.map_id]
  exact yields_pure rfl

theorem yields_constructors (cs : Constructors) :
    Yields E (Telos.Frontend.Elab.constructors (bodySexp cs)) (· = ([], cs)) := by
  unfold Telos.Frontend.Elab.constructors bodySexp
  dsimp only
  split
  · rename_i heq
    cases cs <;> simp at heq
  · rename_i heq
    cases cs <;> simp at heq
  · refine (yields_pure (P := (· = ([], _))) rfl).bind fun x hx => ?_
    subst hx
    dsimp only
    refine yields_ite (fun h => absurd h (by simp)) fun _ => ?_
    refine Yields.bind (P := (· = cs)) (yields_list cs) fun a ha => ?_
    subst ha
    exact yields_pure rfl

/-- The scope in which Telos reads the fields: the datatypes of the block are references. -/
def refsIn (names : List String) : Telos.Frontend.Elab.Scope :=
  names.foldl (fun m n => m.insert (canon n) (.sort (.typeRef (sourceName n)))) {}

/-- How Telos reads the sorts of all fields. -/
def readFields (upto : Nat) (names : List String) (ctors : List Constructors) : M (List (List (List TypeNode))) :=
  ctors.mapM fun cs => cs.mapM fun c => c.2.mapM fun f => Telos.Frontend.Elab.readSort upto (refsIn names) f.2

theorem order_eq (names : List String) (ctors : List Constructors) (f : Constructors → List (List String))
    (h : ∀ cs, f cs = refsOf names cs) :
    Telos.Frontend.Elab.productiveOrder (names.zip (ctors.map f)) = orderOf names ctors := by
  rw [show f = refsOf names from funext h]
  rfl

theorem binds_entries (name : String) (cs : Constructors) (T : TypeNode) : Binds E (do
    Telos.Frontend.Elab.bind name (.sort T)
    for ((c, sels), i) in cs.zipIdx do
      Telos.Frontend.Elab.bind c (.cons T i (← Telos.Frontend.Elab.intern (.const (.dtCons T i))))
      for ((sel, _), j) in sels.zipIdx do
        Telos.Frontend.Elab.bind sel (.sel T i j (← Telos.Frontend.Elab.intern (.const (.dtSel T i j))))
    : M PUnit) (entriesOf name cs T) fun _ => True := by
  refine Binds.bind (es := [_]) (binds_bind _ _) fun _ _ => ?_
  have loop := binds_forIn (E := E) (xs := cs.zipIdx) (g := fun c =>
    (canon c.1.1, .cons T c.2 (.const (.dtCons T c.2))) ::
      c.1.2.zipIdx.map fun s => (canon s.1.1, .sel T c.2 s.2 (.const (.dtSel T c.2 s.2))))
    (f := fun x _ => match x with
      | ((c, sels), i) => do
        Telos.Frontend.Elab.bind c (.cons T i (← Telos.Frontend.Elab.intern (.const (.dtCons T i))))
        for ((sel, _), j) in sels.zipIdx do
          Telos.Frontend.Elab.bind sel (.sel T i j (← Telos.Frontend.Elab.intern (.const (.dtSel T i j))))
        pure (.yield ⟨⟩)) ?_
  · exact Binds.last (loop.bind fun _ _ => binds_pure trivial)
  · rintro ⟨⟨c, sels⟩, i⟩ -
    dsimp only
    refine binds_yields (fun _ => yields_intern _) fun n hn => ?_
    subst hn
    refine Binds.bind (es := [_]) (binds_bind _ _) fun _ _ => ?_
    rw [← List.append_nil (List.map _ _), ← List.flatMap_singleton' (List.map _ _), List.flatMap_map]
    refine Binds.bind (P := fun _ => True) (binds_forIn ?_) fun _ _ => binds_pure rfl
    rintro ⟨⟨s, _⟩, j⟩ -
    dsimp only
    refine binds_yields (fun _ => yields_intern _) fun n hn => ?_
    subst hn
    exact Binds.bind (es := [_]) (es' := []) (binds_bind _ _) fun _ _ => binds_pure rfl

/-- **What Telos does with a block of datatypes** that have no parameters. -/
theorem steps_block {names : List String} {ctors : List Constructors} {P : List (List (List TypeNode)) → Prop}
    (hc : E.now = E.commands) (hf : Yields E (readFields E.commands names ctors) P)
    (hu : ∀ fields, Unused E (blockEntries names ctors fields)) :
    Steps E (fun E' => ∃ fields, P fields ∧ E' = adds E (blockEntries names ctors fields))
      (Telos.Frontend.Elab.declareDatatypes (names.map (·, 0)) (ctors.map bodySexp)) fun _ => True := by
  have hn : (names.map fun n => (n, 0)).map (fun x : String × Nat => x.1) = names := by
    rw [List.map_map]
    exact List.map_id names
  unfold Telos.Frontend.Elab.declareDatatypes
  dsimp only
  rw [hn]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans hc).moves.bindSteps fun s hs => ?_
  rw [hs]
  refine (Yields.moves (P := (· = ctors.map fun cs => (([] : List String), cs))) ?_).bindSteps fun bodies hb => ?_
  · rw [List.mapM_map]
    exact yields_all_same (fun cs _ => yields_constructors cs) fun cs => TelosTables.keeps_constructors _
  subst hb
  refine (Yields.moves (P := fun _ => True) (Yields.mono (yields_forIn (I := fun (rest : List ((String × Nat) × List String × Constructors)) _ =>
    ∀ x ∈ rest, x.1.2 = 0 ∧ x.2.1 = []) ?_ ?_) fun _ _ => trivial)).bindSteps
    fun _ _ => ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := List.of_mem_zip (a := x.1) (b := x.2) hx
    obtain ⟨_, -, h1⟩ := List.mem_map.mp h1
    obtain ⟨_, -, h2⟩ := List.mem_map.mp h2
    exact ⟨by rw [← h1], by rw [← h2]⟩
  · rintro ⟨⟨name, arity⟩, params, cs⟩ rest st h
    obtain ⟨rfl, rfl⟩ := h _ (.head _)
    dsimp only
    refine yields_ite (fun h => absurd h (by simp)) fun _ => yields_pure ⟨_, rfl, fun x hx => h x (.tail _ hx)⟩
  · have hc : (ctors.map fun cs => (([] : List String), cs)).map (fun x : List String × Constructors => x.2) = ctors := by simp
    rw [hc, order_eq names ctors _ fun cs => ?_]
    · rw [ite_eq_left (by simp)]
      refine (Yields.moves (P := P) hf).bindSteps fun fields hfields => ?_
      refine Moves.steps (P := fun _ => True) ?_ ⟨fields, hfields, (hu fields).pushes⟩
      refine Binds.last (Binds.bind (P := fun _ => True) (binds_forIn (g := fun i => entriesOf (names.getD i "")
        (ctors.getD i []) (sortAt names fields (orderOf names ctors) i)) fun i _ => ?_) fun _ _ => binds_pure trivial)
          []
      exact Binds.last ((binds_entries _ _ _).bind fun _ _ => binds_pure rfl)
    · unfold refsOf
      refine List.map_congr_left fun c _ => List.filterMap_congr fun f _ => ?_
      obtain ⟨s, ty⟩ := f
      cases ty <;> rfl

end Noesis.TelosBinds
