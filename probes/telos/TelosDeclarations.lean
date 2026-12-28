import TelosTerms

/-!
# Telos reads the right declarations

A declaration changes the tables of Telos's reader. `Top` says that they fit what Noesis has read
so far, outside all terms, and `Moves` that a command takes one state to the next.
-/

namespace Noesis.TelosDeclarations

set_option autoImplicit false

open Smtm SmtEval Eo
open SmtLib (symbolName)
open SmtLib.Syntax (SortScope SortExpr Expr SortedVar)
open ReaderSyntax
open LogosTheories (Read Item build)
open Telos (Node Op Kind TypeNode)
open Telos.Frontend (unquote sexpText)
open Telos.Frontend.Elab (M Entry Globals canon varName readTerm)
open TelosState TelosNodes TelosTable TelosApply TelosFunctions TelosTyping TelosDatatypes TelosNames TelosAtoms
open TelosTables (Keeps)
open TelosApplications TelosConstants TelosQuantifiers TelosScopes TelosVariables TelosTerms

attribute [local instance] TelosTheories.style

variable {W : Whole} {α β : Type} {E E' E'' : Env W} {scope : SortScope} {items : List (String × Item)}

/-! ## From one state to the next -/

/-- If `x` succeeds, then the tables are those of `E'`. -/
def Moves (E E' : Env W) (x : M α) (P : α → Prop) : Prop :=
  ∀ s, Good E s → match x s with
    | .ok a s' => Below W s' → Good E' s' ∧ P a
    | .error .. => True

/-- What `x` gives if it succeeds. -/
def Ends (E : Env W) (x : M α) (P : α → Prop) : Prop :=
  ∀ s, Good E s → match x s with
    | .ok a s' => Below W s' → P a
    | .error .. => True

/-- If `x` succeeds, then the tables are those of some `E'` with `T E'`. -/
def Steps (E : Env W) (T : Env W → Prop) (x : M α) (P : α → Prop) : Prop :=
  ∀ s, Good E s → match x s with
    | .ok a s' => Below W s' → ∃ E', T E' ∧ Good E' s' ∧ P a
    | .error .. => True

theorem _root_.Noesis.TelosState.Yields.moves {x : M α} {P : α → Prop} (h : Yields E x P) : Moves E E x P := by
  intro s hs
  have := h s hs
  split <;> rename_i he <;> rw [he] at this
  · exact this
  · trivial

theorem Moves.mono {x : M α} {P Q : α → Prop} (h : Moves E E' x P) (hpq : ∀ a, P a → Q a) : Moves E E' x Q := by
  intro s hs
  have := h s hs
  split <;> rename_i he <;> rw [he] at this
  · exact fun hb => ⟨(this hb).1, hpq _ (this hb).2⟩
  · trivial

theorem Moves.steps {T : Env W → Prop} {x : M α} {P : α → Prop} (h : Moves E E' x P) (hT : T E') : Steps E T x P := by
  intro s hs
  have := h s hs
  split <;> rename_i he <;> rw [he] at this
  · exact fun hb => ⟨E', hT, this hb⟩
  · trivial

theorem Moves.ends {x : M α} {P : α → Prop} (h : Moves E E' x P) : Ends E x P := by
  intro s hs
  have := h s hs
  split <;> rename_i he <;> rw [he] at this
  · exact fun hb => (this hb).2
  · trivial

theorem Steps.bindEnds {T : Env W → Prop} {x : M α} {f : α → M β} {P : α → Prop} {Q : β → Prop} (h : Steps E T x P)
    (hf : ∀ E' a, T E' → P a → Ends E' (f a) Q) (hk : ∀ a, Keeps (f a) := by keeps) : Ends E (x >>= f) Q := by
  intro s hs
  change match EStateM.bind x f s with | .ok a s' => _ | .error .. => _
  split <;> rename_i he
  · intro hb
    obtain ⟨a, s1, h1, h2, hb1⟩ := ran hk he hb
    have := h s hs
    rw [h1] at this
    obtain ⟨E', h3, h4, h5⟩ := this hb1
    have := hf _ _ h3 h5 _ h4
    rw [h2] at this
    exact this hb
  · trivial

theorem Moves.bindSteps {T : Env W → Prop} {x : M α} {f : α → M β} {P : α → Prop} {Q : β → Prop} (h : Moves E E' x P)
    (hf : ∀ a, P a → Steps E' T (f a) Q) (hk : ∀ a, Keeps (f a) := by keeps) : Steps E T (x >>= f) Q := by
  intro s hs
  change match EStateM.bind x f s with | .ok a s' => _ | .error .. => _
  split <;> rename_i he
  · intro hb
    obtain ⟨a, s1, h1, h2, hb1⟩ := ran hk he hb
    have := h s hs
    rw [h1] at this
    have := hf _ (this hb1).2 _ (this hb1).1
    rw [h2] at this
    exact this hb
  · trivial

theorem Moves.bind {x : M α} {f : α → M β} {P : α → Prop} {Q : β → Prop} (h : Moves E E' x P)
    (hf : ∀ a, P a → Moves E' E'' (f a) Q) (hk : ∀ a, Keeps (f a) := by keeps) : Moves E E'' (x >>= f) Q := by
  intro s hs
  have := h.bindSteps (fun a ha => (hf a ha).steps (T := (· = E'')) rfl) hk s hs
  split <;> rename_i he <;> rw [he] at this
  · intro hb
    obtain ⟨_, rfl, h⟩ := this hb
    exact h
  · trivial

theorem Moves.bindEnds {x : M α} {f : α → M β} {P : α → Prop} {Q : β → Prop} (h : Moves E E' x P)
    (hf : ∀ a, P a → Ends E' (f a) Q) (hk : ∀ a, Keeps (f a) := by keeps) : Ends E (x >>= f) Q :=
  (h.steps (T := (· = E')) rfl).bindEnds (fun _ a he ha => he ▸ hf a ha) hk

theorem moves_modify {f : Telos.Frontend.Elab.State → Telos.Frontend.Elab.State} (h : ∀ s, Good E s → Good E' (f s)) :
    Moves E E' (modify f) fun _ => True := fun s hs _ => ⟨h s hs, trivial⟩

theorem moves_ite {c : Prop} [Decidable c] {x y : M α} {P : α → Prop} (hx : c → Moves E E' x P)
    (hy : ¬c → Moves E E' y P) : Moves E E' (if c then x else y) P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

/-! ## What fits what -/

/-- The tables fit what Noesis has read. `seen` has the names declared so far, of sorts and of
symbols, which all differ, and `taken` those of the variables that the bodies of definitions bind. -/
structure Top (E : Env W) (real : Bool) (scope : SortScope) (n : Nat) (items : List (String × Item))
    (seen taken : List String) : Prop where
  inside : Inside E scope { items } {} taken
  now : E.now = E.commands
  real : E.real = real
  count : E.sorts = n
  before : ∀ k ds, E.globals.find? k = some ds → (∀ c ∈ ds, c.1 < E.commands) ∧ ∃ x ∈ seen, k = key x
  sorts : ∀ x, scope.lookup x ≠ none → x ∈ seen
  symbols : ∀ x, Name x → items.lookup x ≠ none → x ∈ seen
  names : ∀ x ∈ seen, Name x
  /-- The sorts that are not only declared are datatypes. -/
  closed : ∀ x s, scope.lookup x = some (.defined [] s) → ∃ y block, s = .datatype y block
  /-- Nothing is kept for texts that Telos has not read. -/
  later : ∀ u, E.commands ≤ u → ∀ x s n, E.bvars (x, s, u) n ↔ Cached W scope (x, s) n
  unused : ∀ u, E.commands ≤ u → ∀ ks n, ¬E.expansions u ks n
  flat : W.flat = true → ∀ x d, scope.lookup x = some d → ∃ n, d = .declared n

variable {real : Bool} {n : Nat} {seen taken : List String}

theorem Top.fresh (h : Top E real scope n items seen taken) {x : String} (hx : Name x) (hn : x ∉ seen) :
    E.globals.find? (key x) = none := by
  cases hf : E.globals.find? (key x) with
  | none => rfl
  | some ds =>
    obtain ⟨-, y, hy, he⟩ := h.before _ _ hf
    exact absurd (key_inj hx (h.names y hy) he ▸ hy) hn

theorem var_smt {x : String} {T : TypeNode} (hT : T.valid = true) :
    (Node.var x T).toSmt = .UConst (native_uconst_id (Telos.constId x)) T.asTy := by
  rw [Node.toSmt, Node.toEo]
  change SmtTerm.UConst _ (__eo_to_smt_type T.toEo) = _
  rw [(toEo_valid hT).2]

theorem const_reads {x name : String} {T : TypeNode} {c : LogosTheories.Constant} {i : Item} {k : Nat}
    (hx : x = Telos.Frontend.unquote ("|" ++ name ++ "|"))
    (hd : LogosTheories.declare TelosTheories.naming k name T.asTy = some (c, i)) :
    Stands W [.term (.var x T)] (some i) := by
  unfold LogosTheories.declare at hd
  dsimp only at hd
  split at hd <;> try contradiction
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
  refine ⟨_, rfl, .inl ⟨x, T, .inl rfl⟩, fun U hU => ?_⟩
  have hv : T.valid = true ∧ U = T := by
    rw [Node.checkedType, Node.checkType.eq_def] at hU
    dsimp only at hU
    split at hU
    · exact ⟨‹_›, (Option.some.inj hU).symm⟩
    · contradiction
  obtain ⟨hv, rfl⟩ := hv
  refine ⟨⟨?_, by simp⟩, rfl⟩
  rw [var_smt hv, hx]
  rfl

/-- Where a declared function has the name of an operator, and that has a reading with a type, so has the function. -/
theorem const_ready {x name : String} {T : TypeNode} {c : LogosTheories.Constant} {i : Item} {k m : Nat}
    (hx : x = Telos.Frontend.unquote ("|" ++ name ++ "|"))
    (hd : LogosTheories.declare TelosTheories.naming k name T.asTy = some (c, i))
    (hT : TelosClashes.Takes m T) (hv : T.valid = true) (hm : TelosClashes.clashes (key name) m = true)
    (his : key name = "is" → W.flat = true ∨ m ≤ 1) : Clash W name (.term (.var x T)) i := by
  have hs := const_reads (W := W) hx hd
  unfold LogosTheories.declare at hd
  dsimp only at hd
  split at hd <;> try contradiction
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
  obtain ⟨n, h1, -, h2⟩ := hs
  obtain rfl := Entry.term.inj (List.cons.inj h1).1
  refine ⟨m, hm, ready_function hT hv h2, fun h => (his h).imp_right fun h3 vs rs r hr => ?_⟩
  exact (TelosClashes.applied_most hT rfl hr).trans h3

/-- The tables after a command. `g` has what is declared then. `X` says what its definition stands for, if it is
one. -/
def after (E : Env W) (g : Globals) (sorts : Nat) (scope : SortScope)
    (X : Array Telos.Key → Node → Prop := fun _ _ => False) : Env W where
  globals := g
  commands := E.commands + 1
  now := E.commands + 1
  real := E.real
  sorts := sorts
  bvars k n := if k.2.2 ≤ E.commands then E.bvars k n else Cached W scope (k.1, k.2.1) n
  expansions u ks n := if u = E.commands then X ks n else E.expansions u ks n

/-- The same for a command that declares what `es` lists. -/
abbrev declared (E : Env W) (es : List (String × Entry)) (sorts : Nat) (scope : SortScope)
    (X : Array Telos.Key → Node → Prop := fun _ _ => False) : Env W :=
  after E (es.foldl (fun g d => g.insert d.1 [(E.commands, [d.2])]) E.globals) sorts scope X

theorem find_all {γ : Type} (f : Entry → γ) : ∀ (es : List (String × Entry)) (g : Telos.Frontend.NameMap γ),
    (es.map (·.1)).Nodup →
      (∀ d ∈ es, (es.foldl (fun g d => g.insert d.1 (f d.2)) g).find? d.1 = some (f d.2)) ∧
        ∀ k ∉ es.map (·.1), (es.foldl (fun g d => g.insert d.1 (f d.2)) g).find? k = g.find? k
  | [], _, _ => ⟨fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl⟩
  | d :: es, g, h => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨h1, h2⟩ := find_all f es (g.insert d.1 (f d.2)) h.2
    rw [List.foldl_cons]
    refine ⟨fun c hc => ?_, fun k hk => ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · rw [h2 _ h.1, find_insert, ite_eq_left rfl]
      · exact h1 c hc
    · rw [List.map_cons, List.mem_cons, not_or] at hk
      rw [h2 k hk.2, find_insert, ite_eq_right fun h => hk.1 h.symm]

/-- The entries of new names. -/
def keyed (new : List (String × Entry)) : List (String × Entry) := new.map fun d => (key d.1, d.2)

/-- A name that a command can declare. -/
structure Fresh (seen : List String) (x : String) : Prop where
  name : Name x
  literal : Telos.Frontend.Elab.literal (key x) = none
  words : key x ∉ ["forall", "exists", "seq.empty", "set.empty", "and", "or", "+", "*"]
  unseen : x ∉ seen

/-- The entry `e` can have the name `x`, although Telos reads an operator of that name too. -/
def Allowed (W : Whole) (x : String) (e : Entry) (i : Item) : Prop :=
  (look (key x) = [] ∨ Clash W x e i) ∧ (W.flat = true → isPart e = false)

/-- What Noesis has for a new name is what Telos has. -/
def Brings (W : Whole) (scope : SortScope) (items : List (String × Item)) (x : String) (e : Entry) : Prop :=
  (∃ T, e = .sort T ∧ items.lookup x = none ∧ x ∉ atomSorts ∧
    ((∃ n, scope.lookup x = some (.declared n) ∧ T = .sort (n + 1)) ∨
      W.flat = false ∧ ∃ s, scope.lookup x = some (.defined [] s) ∧ IsSort T s)) ∨
  (∃ is, W.listed = some is ∧ scope.lookup x = some (.instances (is.filter (·.symbol = x))) ∧ Makes W x e ∧
    items.lookup x = none ∧ x ∉ theorySorts) ∨
  (e.isSort = false ∧ scope.lookup x = none ∧ ∃ i, items.lookup x = some i ∧ Allowed W x e i ∧ Stands W [e] (some i))

theorem key_bool {x : String} (hx : Name x) (h : key x = "Bool") : x = "Bool" := by
  rcases key_cases hx with h1 | h1
  · exact h1.symm.trans h
  · rw [h] at h1
    exact absurd (congrArg (·.toList.head?) h1) (by simp)

theorem keyed_nodup {new : List (String × Entry)} (hn : ∀ d ∈ new, Name d.1) (h : (new.map (·.1)).Nodup) :
    ((keyed new).map (·.1)).Nodup := by
  have : (keyed new).map (·.1) = (new.map (·.1)).map key := by simp [keyed]
  rw [this]
  refine List.Nodup.map_on ?_ h
  intro x hx y hy he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
  exact key_inj (hn d hd) (hn c hc) he

/-- `g` has what `E` has, and the entries `new`. Behind the entry of a sort there may be others of sorts, which it
hides: a datatype without parameters is also one of its block. -/
structure Adds (E : Env W) (g : Globals) (new : List (String × Entry)) : Prop where
  adds : ∀ d ∈ new, ∃ more ds, g.find? (key d.1) = some ((E.commands, d.2 :: more) :: ds) ∧ (∀ c ∈ ds, c.1 = E.commands) ∧
    (more = [] ∨ (∃ T, d.2 = .sort T) ∧ ∀ e ∈ more, e.isSort = true)
  keeps : ∀ k ∉ (keyed new).map (·.1), g.find? k = E.globals.find? k

theorem adds_declared {new : List (String × Entry)} (hn : ∀ d ∈ new, Name d.1) (hd : (new.map (·.1)).Nodup) :
    Adds E ((keyed new).foldl (fun g d => g.insert d.1 [(E.commands, [d.2])]) E.globals) new := by
  obtain ⟨h1, h2⟩ := find_all (fun e => [(E.commands, [e])]) (keyed new) E.globals (keyed_nodup hn hd)
  exact ⟨fun d hd => ⟨[], [], h1 (key d.1, d.2) (List.mem_map.mpr ⟨d, hd, rfl⟩), by simp, .inl rfl⟩, h2⟩

theorem find_same {γ : Type} {p q : γ → Bool} : ∀ {xs : List γ}, (∀ x ∈ xs, p x = q x) → xs.find? p = xs.find? q
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.find?_cons, List.find?_cons, h x (.head _), find_same fun y hy => h y (.tail _ hy)]

/-- A command changes nothing of what was before it. -/
theorem Top.sameIn (h : Top E real scope n items seen taken) {g : Globals} {new : List (String × Entry)} {scope' : SortScope}
    {m : Nat} {X : Array Telos.Key → Node → Prop} (hg : Adds E g new) (hf : ∀ d ∈ new, Fresh seen d.1) :
    Same E.commands E (after E g m scope' X) where
  real := rfl
  entries v hv k := by
    unfold TelosState.entries after
    dsimp only
    by_cases hk : k ∈ (keyed new).map (·.1)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      obtain ⟨more, ds, h1, h2, -⟩ := hg.adds d hd
      rw [h1, h.fresh (hf d hd).name (hf d hd).unseen]
      have : ds.find? (fun d => decide (d.1 < v)) = none :=
        List.find?_eq_none.mpr fun c hc => by simpa [h2 c hc] using hv
      simp [Nat.not_lt.mpr hv, this]
    · rw [hg.keeps k hk]
  bvars v hv x s n := by
    change (if v ≤ E.commands then _ else _) ↔ _
    rw [ite_eq_left hv]
  expansions v hv ns n := by
    change (if v = E.commands then _ else _) ↔ _
    rw [ite_eq_right (Nat.ne_of_lt hv)]

theorem Top.same (h : Top E real scope n items seen taken) {new : List (String × Entry)} {scope' : SortScope} {m : Nat}
    {X : Array Telos.Key → Node → Prop} (hf : ∀ d ∈ new, Fresh seen d.1) (hd : (new.map (·.1)).Nodup) :
    Same E.commands E (declared E (keyed new) m scope' X) := h.sameIn (adds_declared (fun d hd => (hf d hd).name) hd) hf

/-- **What a command declares, Telos and Noesis have the same for**, if they do for each name. -/
theorem Top.extendIn (h : Top E real scope n items seen taken) {g : Globals} {new : List (String × Entry)} {scope' : SortScope}
    {items' : List (String × Item)} {seen' taken' : List String} (m : Nat) (X : Array Telos.Key → Node → Prop)
    (hg : Adds E g new) (hf : ∀ d ∈ new, Fresh seen d.1) (hs : ∀ y ∉ new.map (·.1), scope'.lookup y = scope.lookup y)
    (hi : ∀ y, Name y → y ∉ new.map (·.1) → items'.lookup y = items.lookup y)
    (hb : ∀ d ∈ new, Brings W scope' items' d.1 d.2)
    (ht : ∀ u y, Name y → ∀ i, items'.lookup (Use.name u y) = some i →
      items.lookup (Use.name u y) = some i ∨ ∃ e, (y, e) ∈ new ∧ e.isSort = false ∧ Serves W u [e] i)
    (ha : ∀ y, Name y → ∀ z i, items'.lookup (SmtLib.ascribedName y z) = some i →
      items.lookup (SmtLib.ascribedName y z) = some i ∨ ∃ e, (y, e) ∈ new ∧ e.isSort = false ∧ Ascribes W z [e] i)
    (hc : ∀ x s, scope'.lookup x = some (.defined [] s) → ∃ y block, s = .datatype y block)
    (hr : ∀ x s, scope'.lookup x = some (.defined [] s) → ∃ T, LogosTheories.readSort s = some T)
    (hseen : ∀ y, y ∈ seen' ↔ y ∈ new.map (·.1) ∨ y ∈ seen) (htaken : ∀ y ∈ taken, y ∈ taken')
    (hq : ∀ d ∈ new, ∀ u ps re b, d.2 = .macro u ps re b → ∃ k f names, items'.lookup d.1 = some (.function k f) ∧
      Macro (after E g m scope' X) u ps re b k f names ∧ ∀ y ∈ names, y ∈ taken') :
    Top (after E g m scope' X) real scope' m items' seen' taken' := by
  -- What is found under a key, new or not.
  have hits : ∀ d ∈ new, ∃ more, TelosState.entries (after E g m scope' X).globals (E.commands + 1) (key d.1) = d.2 :: more ∧
      (more = [] ∨ (∃ T, d.2 = .sort T) ∧ ∀ e ∈ more, e.isSort = true) := by
    intro d hd
    obtain ⟨more, ds, h1, -, h2⟩ := hg.adds d hd
    refine ⟨more, ?_, h2⟩
    unfold TelosState.entries after
    dsimp only
    rw [h1]
    simp
  have hit : ∀ d ∈ new, (∀ T, d.2 ≠ .sort T) →
      TelosState.entries (after E g m scope' X).globals (E.commands + 1) (key d.1) = [d.2] := by
    intro d hd hT
    obtain ⟨more, h1, rfl | ⟨⟨T, h2⟩, -⟩⟩ := hits d hd
    · exact h1
    · exact absurd h2 (hT T)
  have miss : ∀ k ∉ (keyed new).map (·.1), TelosState.entries (after E g m scope' X).globals (E.commands + 1) k =
      TelosState.entries E.globals E.commands k := by
    intro k hk
    unfold TelosState.entries after
    dsimp only
    rw [hg.keeps k hk]
    cases hf : E.globals.find? k with
    | none => rfl
    | some ds =>
      have hi := (h.before _ _ hf).1
      dsimp only
      rw [show ds.find? (fun d => decide (d.1 < E.commands + 1)) = ds.find? (fun d => decide (d.1 < E.commands)) from
        find_same fun c hc => by simp [hi c hc, Nat.lt_succ_of_lt (hi c hc)]]
  have cases : ∀ k, (∃ d ∈ new, k = key d.1) ∨ k ∉ (keyed new).map (·.1) := by
    intro k
    by_cases hk : k ∈ (keyed new).map (·.1)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact .inl ⟨d, hd, rfl⟩
    · exact .inr hk
  have other : ∀ y, Name y → y ∉ new.map (·.1) → key y ∉ (keyed new).map (·.1) := by
    intro y hy hn hk
    obtain ⟨c, hc, h3⟩ := List.mem_map.mp hk
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact hn (key_inj (hf d hd).name hy h3 ▸ List.mem_map.mpr ⟨d, hd, rfl⟩)
  have hm : ∀ k, meanings (after E g m scope' X) {} k =
      TelosState.entries (after E g m scope' X).globals (E.commands + 1) k := by
    intro k
    unfold meanings
    rw [show ({} : Telos.Frontend.Elab.Scope).bindings.find? k = none from find_empty k]
    rfl
  have hm' : ∀ k, meanings E {} k = TelosState.entries E.globals E.commands k := by
    intro k
    unfold meanings
    rw [show ({} : Telos.Frontend.Elab.Scope).bindings.find? k = none from find_empty k]
  refine ⟨{ sorts := ⟨fun y hy => ?_, ?_⟩, items := fun y hy => ?_, names := fun k hk => ?_, operators := fun y hy j hy' => ?_, parts := fun hf k e he => ?_, uses := fun u y hy i hy' => ?_, ascribed := fun y hy z i hy' => ?_, readable := hr, terms := h.inside.terms, binders := fun v hv => by simp at hv, vars := fun v hv => by simp at hv, again := (nomatch ·), macros := fun y hy u ps re b he => ?_, cached := fun x s k => ?_, words := fun w hw => ?_ },
    rfl, h.real, rfl, fun k ds hk => ?_, fun y hy => ?_, fun y hy hy' => ?_, fun y hy => ?_, hc, fun u hu x s k => ?_, fun u hu ks k => ?_, fun hf y d hy => ?_⟩
  · by_cases hn : y ∈ new.map (·.1)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
      unfold sortOf
      obtain ⟨more, h5, h6⟩ := hits d hd
      rw [show (after E g m scope' X).commands = E.commands + 1 from rfl, h5]
      rcases hb d hd with ⟨T, he, -, ht, ⟨n, hn, rfl⟩ | ⟨-, s, hn, hT⟩⟩ | ⟨is, h3, hn, h4, -⟩ | ⟨he, hn, -⟩
      · rw [hn, he]; exact .inl rfl
      · rw [hn, he]; exact .inl ⟨T, rfl, hT⟩
      · rw [hn]
        exact ⟨⟨is, h3, rfl⟩, .inl ⟨d.2, by simp [h4.isSort], h4⟩⟩
      · obtain rfl := h6.resolve_right fun ⟨⟨T, h7⟩, _⟩ => by rw [h7] at he; contradiction
        rw [hn]
        simp [he]
    · unfold sortOf
      rw [show (after E g m scope' X).commands = E.commands + 1 from rfl, miss _ (other y hy hn), hs y hn]
      exact h.inside.sorts.sorts y hy
  · have hbool : ∀ d ∈ new, d.1 = "Bool" → scope'.lookup "Bool" = none ∧ d.2.isSort = false := by
      intro d hd he
      rcases hb d hd with ⟨_, -, -, ht, -⟩ | ⟨_, -, -, -, -, ht⟩ | ⟨h3, h4, -⟩
      · exact absurd (he ▸ by decide : d.1 ∈ atomSorts) ht
      · exact absurd (he ▸ by decide : d.1 ∈ theorySorts) ht
      · exact ⟨he ▸ h4, h3⟩
    constructor
    · by_cases hn : "Bool" ∈ new.map (·.1)
      · obtain ⟨d, hd, he⟩ := List.mem_map.mp hn
        exact (hbool d hd he).1
      · rw [hs _ hn]
        exact h.inside.sorts.bool.1
    · unfold sortOf
      rw [show (after E g m scope' X).commands = E.commands + 1 from rfl]
      rcases cases "Bool" with ⟨d, hd, he⟩ | hn
      · have h3 := (hbool d hd (key_bool (hf d hd).name he.symm)).2
        rw [he, hit d hd fun T h4 => by rw [h4] at h3; contradiction]
        simp [h3]
      · rw [miss _ hn]
        exact h.inside.sorts.bool.2
  · rw [hm]
    by_cases hn : y ∈ new.map (·.1)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
      obtain ⟨more, h5, h6⟩ := hits d hd
      have h7 : ∀ e ∈ more, e.isSort = true := by
        rcases h6 with rfl | ⟨-, h6⟩
        · simp
        · exact h6
      rcases hb d hd with ⟨T, he, hn, -⟩ | ⟨_, -, -, h3, hn, -⟩ | ⟨h3, -, i, hn, -, hi⟩
      · change Stands W _ (items'.lookup d.1)
        rw [h5, hn, he]
        exact List.forall_mem_cons.mpr ⟨rfl, h7⟩
      · change Stands W _ (items'.lookup d.1)
        rw [h5, hn]
        exact List.forall_mem_cons.mpr ⟨h3.isSort, h7⟩
      · change Stands W _ (items'.lookup d.1)
        rw [hit d hd fun T h4 => by rw [h4] at h3; contradiction, hn]
        exact hi
    · rw [miss _ (other y hy hn)]
      change Stands W _ (items'.lookup y)
      rw [hi y hy hn, ← hm']
      exact h.inside.items y hy
  · rw [hm] at hk
    rcases cases k with ⟨d, hd, rfl⟩ | hn
    · rw [(hf d hd).literal]; rfl
    · rw [miss _ hn, ← hm'] at hk
      exact h.inside.names k hk
  · by_cases hn : y ∈ new.map (·.1)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
      rcases hb d hd with ⟨_, -, h3, -⟩ | ⟨_, -, -, -, h3, -⟩ | ⟨h3, -, i, h8, h4, -⟩
      · cases h3.symm.trans hy'
      · cases h3.symm.trans hy'
      · obtain rfl := Option.some.inj (h8.symm.trans hy')
        refine h4.1.imp_right fun h5 => ⟨d.2, ?_, h5⟩
        rw [hm]
        exact hit d hd fun T h6 => by rw [h6] at h3; contradiction
    · rw [hm, miss _ (other y hy hn), ← hm']
      exact h.inside.operators y hy j (by rw [← hi y hy hn]; exact hy')
  · change e ∈ TelosState.entries _ (E.commands + 1) k at he
    rcases cases k with ⟨d, hd, rfl⟩ | hn
    · obtain ⟨more, h5, h6⟩ := hits d hd
      rw [h5] at he
      rcases List.mem_cons.mp he with rfl | he
      · rcases hb d hd with ⟨_, h3, -⟩ | ⟨_, -, -, h3, -⟩ | ⟨-, -, _, -, h4, -⟩
        · exact sort_part (by rw [h3]; rfl)
        · exact sort_part h3.isSort
        · exact h4.2 hf
      · rcases h6 with rfl | ⟨-, h6⟩
        · simp at he
        · exact sort_part (h6 e he)
    · rw [miss _ hn] at he
      exact h.inside.parts hf k e he
  · change Serves W u (TelosState.entries _ (E.commands + 1) _) i
    rcases ht u y hy i hy' with h3 | ⟨e, he, h4, h3⟩
    · have h4 := h.inside.uses u y hy i h3
      rw [miss]
      · exact h4
      · refine other y hy fun hn => ?_
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
        obtain ⟨e, f, h5, -⟩ := h4
        unfold TelosState.entries at h5
        rw [h.fresh hy (hf d hd).unseen] at h5
        contradiction
    · rw [hit _ he fun T h5 => by dsimp only at h5; rw [h5] at h4; contradiction]
      exact h3
  · change Ascribes W z (TelosState.entries _ (E.commands + 1) _) i
    rcases ha y hy z i hy' with h3 | ⟨e, he, h4, h3⟩
    · have h4 := h.inside.ascribed y hy z i h3
      rw [miss]
      · exact h4
      · refine other y hy fun hn => ?_
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
        obtain ⟨e, h5, -⟩ := h4
        unfold TelosState.entries at h5
        rw [h.fresh hy (hf d hd).unseen] at h5
        contradiction
    · rw [hit _ he fun T h5 => by dsimp only at h5; rw [h5] at h4; contradiction]
      exact h3
  · -- A definition is as it was, or the new one.
    have none : ∀ names, Apart names [] ∧ ApartKeys names ({} : Telos.Frontend.Elab.Scope).binders :=
      fun names => ⟨⟨[], by simp, by simp⟩, ⟨[], by simp, fun v hv => by simp at hv⟩⟩
    rw [hm] at he
    by_cases hn : y ∈ new.map (·.1)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
      obtain ⟨more, h6, -⟩ := hits d hd
      rw [h6] at he
      obtain ⟨k, f, names, h3, h4, h5⟩ := hq d hd u ps re b (List.cons.inj he).1
      exact ⟨k, f, names, h3, h4, h5, none names⟩
    · rw [miss _ (other y hy hn), ← hm'] at he
      obtain ⟨k, f, names, h3, h4, h5, -⟩ := h.inside.macros y hy u ps re b he
      exact ⟨k, f, names, (hi y hy hn).trans h3, h4.later (h.sameIn hg hf) (Nat.le_succ _), fun y hy => htaken y (h5 y hy),
        none names⟩
  · change (if E.commands + 1 ≤ E.commands then _ else _) ↔ _
    rw [ite_eq_right (Nat.not_succ_le_self _)]
  · rw [hm]
    rcases cases w with ⟨d, hd, rfl⟩ | hn
    · exact absurd (word_reserved hw) (hf d hd).words
    · rw [miss _ hn, ← hm']
      exact h.inside.words w hw
  · unfold after at hk ⊢
    dsimp only at hk ⊢
    rcases cases k with ⟨d, hd, rfl⟩ | hn
    · obtain ⟨more, ds', h1, h2, -⟩ := hg.adds d hd
      obtain rfl := Option.some.inj (h1.symm.trans hk)
      refine ⟨List.forall_mem_cons.mpr ⟨Nat.lt_succ_self _, fun c hc => ?_⟩, d.1,
        (hseen _).mpr (.inl (List.mem_map.mpr ⟨d, hd, rfl⟩)), rfl⟩
      rw [h2 c hc]
      exact Nat.lt_succ_self _
    · rw [hg.keeps _ hn] at hk
      obtain ⟨hi, y, hy, he⟩ := h.before _ _ hk
      exact ⟨fun c hc => Nat.lt_succ_of_lt (hi c hc), y, (hseen _).mpr (.inr hy), he⟩
  · refine (hseen _).mpr ?_
    by_cases hn : y ∈ new.map (·.1)
    · exact .inl hn
    · exact .inr (h.sorts y (hs y hn ▸ hy))
  · refine (hseen _).mpr ?_
    by_cases hn : y ∈ new.map (·.1)
    · exact .inl hn
    · exact .inr (h.symbols y hy (hi y hy hn ▸ hy'))
  · rcases (hseen _).mp hy with hn | hn
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
      exact (hf d hd).name
    · exact h.names y hn
  · change (if u ≤ E.commands then _ else _) ↔ _
    rw [ite_eq_right (Nat.not_le_of_lt hu)]
  · change ¬(if u = E.commands then _ else _)
    rw [ite_eq_right (Nat.ne_of_gt hu)]
    exact h.unused u (Nat.le_of_succ_le hu) ks k
  · by_cases hn : y ∈ new.map (·.1)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      rcases hb c hc with ⟨_, -, -, -, ⟨n, h3, -⟩ | ⟨h3, -⟩⟩ | ⟨_, h3, -⟩ | ⟨-, h3, -⟩
      · exact ⟨n, Option.some.inj (hy.symm.trans h3)⟩
      · rw [hf] at h3; contradiction
      · rw [W.apart hf] at h3; contradiction
      · rw [h3] at hy; contradiction
    · exact h.flat hf y d (hs y hn ▸ hy)

theorem Top.extendWith (h : Top E real scope n items seen taken) {new : List (String × Entry)} {scope' : SortScope}
    {items' : List (String × Item)} {seen' taken' : List String} (m : Nat) (X : Array Telos.Key → Node → Prop) (hf : ∀ d ∈ new, Fresh seen d.1)
    (hd : (new.map (·.1)).Nodup) (hs : ∀ y ∉ new.map (·.1), scope'.lookup y = scope.lookup y)
    (hi : ∀ y, Name y → y ∉ new.map (·.1) → items'.lookup y = items.lookup y)
    (hb : ∀ d ∈ new, Brings W scope' items' d.1 d.2)
    (ht : ∀ u y, Name y → ∀ i, items'.lookup (Use.name u y) = some i →
      items.lookup (Use.name u y) = some i ∨ ∃ e, (y, e) ∈ new ∧ e.isSort = false ∧ Serves W u [e] i)
    (ha : ∀ y, Name y → ∀ z i, items'.lookup (SmtLib.ascribedName y z) = some i →
      items.lookup (SmtLib.ascribedName y z) = some i ∨ ∃ e, (y, e) ∈ new ∧ e.isSort = false ∧ Ascribes W z [e] i)
    (hc : ∀ x s, scope'.lookup x = some (.defined [] s) → ∃ y block, s = .datatype y block)
    (hr : ∀ x s, scope'.lookup x = some (.defined [] s) → ∃ T, LogosTheories.readSort s = some T)
    (hseen : ∀ y, y ∈ seen' ↔ y ∈ new.map (·.1) ∨ y ∈ seen) (htaken : ∀ y ∈ taken, y ∈ taken')
    (hq : ∀ d ∈ new, ∀ u ps re b, d.2 = .macro u ps re b → ∃ k f names, items'.lookup d.1 = some (.function k f) ∧
      Macro (declared E (keyed new) m scope' X) u ps re b k f names ∧ ∀ y ∈ names, y ∈ taken') :
    Top (declared E (keyed new) m scope' X) real scope' m items' seen' taken' :=
  h.extendIn m X (adds_declared (fun d hd => (hf d hd).name) hd) hf hs hi hb ht ha hc hr hseen htaken hq

/-- The same for a command that defines no function with parameters. -/
theorem Top.extend (h : Top E real scope n items seen taken) {new : List (String × Entry)} {scope' : SortScope}
    {items' : List (String × Item)} {seen' : List String} (m : Nat) (hf : ∀ d ∈ new, Fresh seen d.1)
    (hd : (new.map (·.1)).Nodup) (hs : ∀ y ∉ new.map (·.1), scope'.lookup y = scope.lookup y)
    (hi : ∀ y, Name y → y ∉ new.map (·.1) → items'.lookup y = items.lookup y)
    (hb : ∀ d ∈ new, Brings W scope' items' d.1 d.2)
    (ht : ∀ u y, Name y → ∀ i, items'.lookup (Use.name u y) = some i →
      items.lookup (Use.name u y) = some i ∨ ∃ e, (y, e) ∈ new ∧ e.isSort = false ∧ Serves W u [e] i)
    (ha : ∀ y, Name y → ∀ z i, items'.lookup (SmtLib.ascribedName y z) = some i →
      items.lookup (SmtLib.ascribedName y z) = some i ∨ ∃ e, (y, e) ∈ new ∧ e.isSort = false ∧ Ascribes W z [e] i)
    (hc : ∀ x s, scope'.lookup x = some (.defined [] s) → ∃ y block, s = .datatype y block)
    (hr : ∀ x s, scope'.lookup x = some (.defined [] s) → ∃ T, LogosTheories.readSort s = some T)
    (hseen : ∀ y, y ∈ seen' ↔ y ∈ new.map (·.1) ∨ y ∈ seen) (hq : ∀ d ∈ new, ∀ u ps re b, d.2 ≠ .macro u ps re b) :
    Top (declared E (keyed new) m scope') real scope' m items' seen' taken :=
  h.extendWith m _ hf hd hs hi hb ht ha hc hr hseen (fun _ h => h) fun d hd u ps re b he => absurd he (hq d hd u ps re b)

theorem okBind_fresh {a x : String} (hb : okBind a = true) (hx : symbolName a = some x) (hn : x ∉ seen) :
    Fresh seen x := by
  obtain ⟨x', hx', ha, hlit, -, hwords⟩ := okBind_ok hb
  obtain rfl := Option.some.inj (hx'.symm.trans hx)
  exact ⟨ha.name, hlit, hwords, hn⟩

theorem okBind_look {a x : String} (hb : okBind a = true) (hx : symbolName a = some x) : look (key x) = [] := by
  obtain ⟨x', hx', -, -, hlook, -⟩ := okBind_ok hb
  obtain rfl := Option.some.inj (hx'.symm.trans hx)
  exact hlook

theorem lookup_other {γ : Type} {x y : String} {c : γ} {cs : List (String × γ)} (h : y ≠ x) :
    ((x, c) :: cs).lookup y = cs.lookup y := by
  rw [List.lookup_cons, beq_eq_false_iff_ne.mpr h]

theorem lookup_same {γ : Type} {x : String} {c : γ} {cs : List (String × γ)} : ((x, c) :: cs).lookup x = some c := by
  rw [List.lookup_cons, beq_self_eq_true]

/-- A declared constant or function. -/
theorem Top.symbol (h : Top E real scope n items seen taken) {x : String} {m : Node} {i : Item} (hf : Fresh seen x)
    (ho : look (key x) = [] ∨ Clash W x (.term m) i) (hi : Stands W [.term m] (some i)) :
    Top (declared E [(key x, .term m)] n scope) real scope n ((x, i) :: items) (x :: seen) taken := by
  have hn := hf.unseen
  have hs : scope.lookup x = none := by
    by_contra hc
    exact hn (h.sorts _ hc)
  refine h.extend (new := [(x, .term m)]) n ?_ (by simp) (fun _ _ => rfl) (fun y _ hy => lookup_other (by simpa using hy))
    ?_ (fun _ y hy j hj => .inl ?_) (fun y hy z j hj => .inl ?_) h.closed h.inside.readable (by simp) (by simp)
  · simpa using hf
  · simp only [List.mem_singleton, forall_eq]
    exact .inr (.inr ⟨rfl, hs, i, lookup_same, ⟨ho, fun _ => rfl⟩, hi⟩)
  · rwa [lookup_other (use_ne hf.name)] at hj
  · rwa [lookup_other (name_ascribed hf.name).symm] at hj

/-- A declared sort. -/
theorem Top.sort (h : Top E real scope n items seen taken) {x : String} (hf : Fresh seen x) (ht : x ∉ atomSorts) :
    Top (declared E [(key x, .sort (.sort (n + 1)))] (n + 1) ((x, .declared n) :: scope)) real
      ((x, .declared n) :: scope) (n + 1) items (x :: seen) taken ∧ Later W scope ((x, .declared n) :: scope) := by
  have hn := hf.unseen
  have hs : scope.lookup x = none := by
    by_contra hc
    exact hn (h.sorts _ hc)
  refine ⟨h.extend (new := [(x, .sort (.sort (n + 1)))]) (n + 1) ?_ (by simp) (fun y hy => lookup_other (by simpa using hy))
    (fun _ _ _ => rfl) ?_ (fun _ _ _ _ hj => .inl hj) (fun y hy z j hj => .inl hj) (fun y s hy => ?_) (fun y s hy => ?_) (by simp) (by simp), fun y d hy => ?_, fun y hy => ?_⟩
  · simpa using hf
  · simp only [List.mem_singleton, forall_eq]
    refine .inl ⟨_, rfl, ?_, ht, .inl ⟨n, lookup_same, rfl⟩⟩
    by_contra hc
    exact hn (h.symbols _ hf.name hc)
  · by_cases hxy : y = x
    · subst hxy
      rw [lookup_same] at hy
      simp at hy
    · rw [lookup_other hxy] at hy
      exact h.closed y s hy
  · by_cases hxy : y = x
    · subst hxy
      rw [lookup_same] at hy
      simp at hy
    · rw [lookup_other hxy] at hy
      exact h.inside.readable y s hy
  · rw [lookup_other]
    · exact hy
    · rintro rfl
      rw [hs] at hy
      contradiction
  · by_cases hxy : y = x
    · subst hxy
      exact .inr (.inl ⟨.inl ⟨n, lookup_same⟩, ht⟩)
    · rw [lookup_other hxy]
      exact .inl hy

/-- A declared sort that the list has instances of. -/
theorem Top.family {is : List SmtLib.Syntax.Instance} (hl : W.listed = some is) (h : Top E real scope n items seen taken)
    {x : String} {e : Entry} (hf : Fresh seen x) (ht : x ∉ theorySorts)
    (he : Makes W x e) :
    Top (declared E [(key x, e)] n ((x, .instances (is.filter (·.symbol = x))) :: scope)) real
      ((x, .instances (is.filter (·.symbol = x))) :: scope) n items (x :: seen) taken ∧
        Later W scope ((x, .instances (is.filter (·.symbol = x))) :: scope) := by
  have hn := hf.unseen
  have hs : scope.lookup x = none := by
    by_contra hc
    exact hn (h.sorts _ hc)
  refine ⟨h.extend (new := [(x, e)]) n ?_ (by simp) (fun y hy => lookup_other (by simpa using hy))
    (fun _ _ _ => rfl) ?_ (fun _ _ _ _ hj => .inl hj) (fun y hy z j hj => .inl hj) (fun y s hy => ?_) (fun y s hy => ?_) (by simp) ?_, fun y d hy => ?_, fun y hy => ?_⟩
  · simpa using hf
  · simp only [List.mem_singleton, forall_eq]
    refine .inr (.inl ⟨is, hl, lookup_same, he, ?_, ht⟩)
    by_contra hc
    exact hn (h.symbols _ hf.name hc)
  · by_cases hxy : y = x
    · subst hxy
      rw [lookup_same] at hy
      simp at hy
    · rw [lookup_other hxy] at hy
      exact h.closed y s hy
  · by_cases hxy : y = x
    · subst hxy
      rw [lookup_same] at hy
      simp at hy
    · rw [lookup_other hxy] at hy
      exact h.inside.readable y s hy
  · simp only [List.mem_singleton, forall_eq]
    rintro u ps re b rfl
    exact absurd he.isSort (by simp [Entry.isSort])
  · rw [lookup_other]
    · exact hy
    · rintro rfl
      rw [hs] at hy
      contradiction
  · by_cases hxy : y = x
    · subst hxy
      exact .inr (.inr ⟨⟨is, hl, lookup_same⟩, ht⟩)
    · rw [lookup_other hxy]
      exact .inl hy

/-- A command that says what numerals are. It comes before the declarations, since Telos reads the body
of a definition with the numerals that there are where it is used. -/
theorem Top.logic (h : Top E real scope n items [] taken) (r : Bool) :
    Top (W := W) { E with real := r, commands := E.commands + 1, now := E.commands + 1 } r scope n items [] taken := by
  have he : ∀ k, TelosState.entries E.globals (E.commands + 1) k = TelosState.entries E.globals E.commands k := by
    intro k
    unfold TelosState.entries
    cases hf : E.globals.find? k with
    | none => rfl
    | some ds =>
      have hi := (h.before _ _ hf).1
      dsimp only
      rw [show ds.find? (fun d => decide (d.1 < E.commands + 1)) = ds.find? (fun d => decide (d.1 < E.commands)) from
        find_same fun c hc => by simp [hi c hc, Nat.lt_succ_of_lt (hi c hc)]]
  have hm : ∀ k, meanings (W := W) { E with real := r, commands := E.commands + 1, now := E.commands + 1 } {} k = meanings E {} k := by
    intro k
    unfold meanings
    dsimp only
    rw [he]
  have hs : ∀ k, sortOf (W := W) { E with real := r, commands := E.commands + 1, now := E.commands + 1 } k = sortOf E k := by
    intro k
    unfold sortOf
    dsimp only
    rw [he]
  refine ⟨{ sorts := ⟨fun x hx => ?_, h.inside.sorts.bool.1, ?_⟩, items := fun x hx => ?_, names := fun k hk => ?_, operators := fun x hx i hi => ?_, parts := fun hf k e hk => ?_, uses := fun u x hx i hi => ?_, ascribed := fun x hx y i hi => ?_, readable := h.inside.readable, terms := h.inside.terms, binders := h.inside.binders, vars := h.inside.vars, again := (nomatch ·), macros := fun x hx u ps re b he => ?_, cached := fun x s k => h.later _ (Nat.le_succ _) x s k, words := fun w hw => ?_ },
    rfl, rfl, h.count, fun k ds hk => ?_, h.sorts, h.symbols, h.names, h.closed,
    fun u hu => h.later u (Nat.le_of_succ_le hu), fun u hu => h.unused u (Nat.le_of_succ_le hu), h.flat⟩
  · rw [hs]; exact h.inside.sorts.sorts x hx
  · rw [hs]; exact h.inside.sorts.bool.2
  · rw [hm]; exact h.inside.items x hx
  · rw [hm] at hk; exact h.inside.names k hk
  · rw [hm]; exact h.inside.operators x hx i hi
  · change e ∈ TelosState.entries E.globals (E.commands + 1) k at hk
    rw [he] at hk
    exact h.inside.parts hf k e hk
  · change Serves W u (TelosState.entries E.globals (E.commands + 1) _) i
    rw [he]
    exact h.inside.uses u x hx i hi
  · change Ascribes W y (TelosState.entries E.globals (E.commands + 1) _) i
    rw [he]
    exact h.inside.ascribed x hx y i hi
  · rw [hm] at he
    have hf : E.globals.find? (key x) = none := by
      cases hf : E.globals.find? (key x) with
      | none => rfl
      | some ds =>
        obtain ⟨-, y, hy, -⟩ := h.before _ _ hf
        simp at hy
    unfold meanings TelosState.entries at he
    rw [show ({} : Telos.Frontend.Elab.Scope).bindings.find? (key x) = none from find_empty _, hf] at he
    contradiction
  · rw [hm]; exact h.inside.words w hw
  · obtain ⟨hi, h2⟩ := h.before _ _ hk
    exact ⟨fun c hc => Nat.lt_succ_of_lt (hi c hc), h2⟩

end Noesis.TelosDeclarations
