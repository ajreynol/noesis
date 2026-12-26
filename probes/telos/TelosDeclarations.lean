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
open Telos.Frontend.Elab (M Entry canon varName readTerm)
open TelosState TelosNodes TelosTable TelosApply TelosFunctions TelosTyping TelosNames TelosAtoms
open TelosApplications TelosConstants TelosQuantifiers TelosScopes TelosVariables TelosTerms

attribute [local instance] TelosTheories.style

variable {α β : Type} {E E' E'' : Env} {scope : SortScope} {items : List (String × Item)}

/-! ## From one state to the next -/

/-- If `x` succeeds, then the tables are those of `E'`. -/
def Moves (E E' : Env) (x : M α) (P : α → Prop) : Prop :=
  ∀ s, Good E s → match x s with
    | .ok a s' => Good E' s' ∧ P a
    | .error .. => True

/-- What `x` gives if it succeeds. -/
def Ends (E : Env) (x : M α) (P : α → Prop) : Prop :=
  ∀ s, Good E s → match x s with
    | .ok a _ => P a
    | .error .. => True

theorem _root_.Noesis.TelosState.Yields.moves {x : M α} {P : α → Prop} (h : Yields E x P) : Moves E E x P := by
  intro s hs
  have := h s hs
  split at this <;> simp_all

theorem Moves.mono {x : M α} {P Q : α → Prop} (h : Moves E E' x P) (hpq : ∀ a, P a → Q a) : Moves E E' x Q := by
  intro s hs
  have := h s hs
  split <;> rename_i he <;> rw [he] at this
  · exact ⟨this.1, hpq _ this.2⟩
  · trivial

theorem Moves.ends {x : M α} {P : α → Prop} (h : Moves E E' x P) : Ends E x P := by
  intro s hs
  have := h s hs
  split at this <;> simp_all

theorem Moves.bind {x : M α} {f : α → M β} {P : α → Prop} {Q : β → Prop} (h : Moves E E' x P)
    (hf : ∀ a, P a → Moves E' E'' (f a) Q) : Moves E E'' (x >>= f) Q := by
  intro s hs
  have h1 := h s hs
  change match EStateM.bind x f s with | .ok a s' => _ | .error .. => _
  unfold EStateM.bind
  split <;> rename_i he
  · split at he <;> rename_i hx <;> rw [hx] at h1
    · have := hf _ h1.2 _ h1.1
      rwa [he] at this
    · cases he
  · trivial

theorem Moves.bindEnds {x : M α} {f : α → M β} {P : α → Prop} {Q : β → Prop} (h : Moves E E' x P)
    (hf : ∀ a, P a → Ends E' (f a) Q) : Ends E (x >>= f) Q := by
  intro s hs
  have h1 := h s hs
  change match EStateM.bind x f s with | .ok a s' => _ | .error .. => _
  unfold EStateM.bind
  split <;> rename_i he
  · split at he <;> rename_i hx <;> rw [hx] at h1
    · have := hf _ h1.2 _ h1.1
      rwa [he] at this
    · cases he
  · trivial

/-- If `x` succeeds, then the tables are those of some `E'` with `T E'`. -/
def Steps (E : Env) (T : Env → Prop) (x : M α) (P : α → Prop) : Prop :=
  ∀ s, Good E s → match x s with
    | .ok a s' => ∃ E', T E' ∧ Good E' s' ∧ P a
    | .error .. => True

theorem Moves.steps {T : Env → Prop} {x : M α} {P : α → Prop} (h : Moves E E' x P) (hT : T E') : Steps E T x P := by
  intro s hs
  have := h s hs
  split <;> rename_i he <;> rw [he] at this
  · exact ⟨E', hT, this⟩
  · trivial

theorem Moves.bindSteps {T : Env → Prop} {x : M α} {f : α → M β} {P : α → Prop} {Q : β → Prop} (h : Moves E E' x P)
    (hf : ∀ a, P a → Steps E' T (f a) Q) : Steps E T (x >>= f) Q := by
  intro s hs
  have h1 := h s hs
  change match EStateM.bind x f s with | .ok a s' => _ | .error .. => _
  unfold EStateM.bind
  split <;> rename_i he
  · split at he <;> rename_i hx <;> rw [hx] at h1
    · have := hf _ h1.2 _ h1.1
      rwa [he] at this
    · cases he
  · trivial

theorem Steps.bindEnds {T : Env → Prop} {x : M α} {f : α → M β} {P : α → Prop} {Q : β → Prop} (h : Steps E T x P)
    (hf : ∀ E' a, T E' → P a → Ends E' (f a) Q) : Ends E (x >>= f) Q := by
  intro s hs
  have h1 := h s hs
  change match EStateM.bind x f s with | .ok a s' => _ | .error .. => _
  unfold EStateM.bind
  split <;> rename_i he
  · split at he <;> rename_i hx <;> rw [hx] at h1
    · obtain ⟨E', h2, h3, h4⟩ := h1
      have := hf _ _ h2 h4 _ h3
      rwa [he] at this
    · cases he
  · trivial

theorem moves_modify {f : Telos.Frontend.Elab.State → Telos.Frontend.Elab.State} (h : ∀ s, Good E s → Good E' (f s)) :
    Moves E E' (modify f) fun _ => True := fun s hs => ⟨h s hs, trivial⟩

theorem moves_ite {c : Prop} [Decidable c] {x y : M α} {P : α → Prop} (hx : c → Moves E E' x P)
    (hy : ¬c → Moves E E' y P) : Moves E E' (if c then x else y) P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem moves_throw {e : String} {P : α → Prop} : Moves E E' (throw e) P := fun _ _ => trivial

/-! ## What fits what -/

/-- The tables fit what Noesis has read. `seen` has the names declared so far, of sorts and of
symbols, which all differ. -/
structure Top (E : Env) (real : Bool) (scope : SortScope) (n : Nat) (items : List (String × Item))
    (seen : List String) : Prop where
  inside : Inside E scope { items } {} []
  real : E.real = real
  count : E.sorts = n
  once : ∀ k ds, E.globals.find? k = some ds → (∃ i e, ds = [(i, [e])] ∧ i < E.commands) ∧ ∃ x ∈ seen, k = key x
  sorts : ∀ x, scope.lookup x ≠ none → x ∈ seen
  symbols : ∀ x, items.lookup x ≠ none → x ∈ seen
  names : ∀ x ∈ seen, Name x

variable {real : Bool} {n : Nat} {seen : List String}

theorem Top.fresh (h : Top E real scope n items seen) {x : String} (hx : Name x) (hn : x ∉ seen) :
    E.globals.find? (key x) = none := by
  cases hf : E.globals.find? (key x) with
  | none => rfl
  | some ds =>
    obtain ⟨-, y, hy, he⟩ := h.once _ _ hf
    exact absurd (key_inj hx (h.names y hy) he ▸ hy) hn

/-- The tables after a declaration of `k`. -/
def declared (E : Env) (k : String) (e : Entry) (sorts : Nat) (scope : SortScope) : Env where
  globals := E.globals.insert k [(E.commands, [e])]
  commands := E.commands + 1
  real := E.real
  sorts := sorts
  bvars := Cached scope

theorem Top.entries (h : Top E real scope n items seen) (k k' : String) (e : Entry) (m : Nat) (scope' : SortScope) :
    entries (declared E k e m scope').globals (declared E k e m scope').commands k' =
      if k = k' then [e] else entries E.globals E.commands k' := by
  unfold TelosState.entries declared
  dsimp only
  rw [find_insert]
  by_cases hk : k = k'
  · rw [ite_eq_left hk, ite_eq_left hk]
    simp
  · rw [ite_eq_right hk, ite_eq_right hk]
    cases hf : E.globals.find? k' with
    | none => rfl
    | some ds =>
      obtain ⟨⟨i, e, rfl, hi⟩, -⟩ := h.once _ _ hf
      simp [hi, Nat.lt_succ_of_lt hi]

theorem Top.once_after (h : Top E real scope n items seen) (x : String) (e : Entry) (m : Nat) (scope' : SortScope) :
    ∀ k ds, (declared E (key x) e m scope').globals.find? k = some ds →
      (∃ i e', ds = [(i, [e'])] ∧ i < (declared E (key x) e m scope').commands) ∧ ∃ y ∈ x :: seen, k = key y := by
  intro k ds hk
  unfold declared at hk ⊢
  dsimp only at hk ⊢
  rw [find_insert] at hk
  split at hk
  · rename_i he
    obtain rfl := Option.some.inj hk
    exact ⟨⟨_, _, rfl, Nat.lt_succ_self _⟩, x, by simp, he.symm⟩
  · obtain ⟨⟨i, e', rfl, hi⟩, y, hy, he⟩ := h.once _ _ hk
    exact ⟨⟨i, e', rfl, Nat.lt_succ_of_lt hi⟩, y, by simp [hy], he⟩

theorem var_smt {x : String} {T : TypeNode} (hT : T.valid = true) :
    (Node.var x T).toSmt = .UConst (native_uconst_id (Telos.constId x)) T.asTy := by
  rw [Node.toSmt, Node.toEo]
  change SmtTerm.UConst _ (__eo_to_smt_type T.toEo) = _
  rw [(toEo_valid hT).2]

theorem const_reads {x name : String} {T : TypeNode} {c : LogosTheories.Constant} {i : Item} {k : Nat}
    (hx : x = Telos.Frontend.unquote ("|" ++ name ++ "|"))
    (hd : LogosTheories.declare TelosTheories.naming k name T.asTy = some (c, i)) :
    Stands [.term (.var x T)] (some i) := by
  unfold LogosTheories.declare at hd
  dsimp only at hd
  split at hd <;> try contradiction
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
  refine ⟨_, rfl, ⟨x, T, .inl rfl⟩, fun U hU => ?_⟩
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

theorem key_bool {x : String} (hx : Name x) (h : key x = "Bool") : x = "Bool" := by
  rcases key_cases hx with h1 | h1
  · exact h1.symm.trans h
  · rw [h] at h1
    exact absurd (congrArg (·.toList.head?) h1) (by simp)

/-- A declared constant or function. -/
theorem Top.symbol (h : Top E real scope n items seen) {a x : String} {m : Node} {i : Item} (hb : okBind a = true)
    (hx : symbolName a = some x) (hn : x ∉ seen) (hi : Stands [.term m] (some i)) :
    Top (declared E (key x) (.term m) n scope) real scope n ((x, i) :: items) (x :: seen) := by
  obtain ⟨x', hx', ha, hlit, hlook, hwords⟩ := okBind_ok hb
  obtain rfl := Option.some.inj (hx'.symm.trans hx)
  have hm : ∀ k', meanings (declared E (key x') (.term m) n scope) {} k' =
      if key x' = k' then [.term m] else meanings E {} k' := by
    intro k'
    unfold meanings
    rw [show ({} : Telos.Frontend.Elab.Scope).bindings.find? k' = none from find_empty k']
    exact h.entries _ _ _ _ _
  have hs : ∀ y, Name y → sortOf (declared E (key x') (.term m) n scope) (key y) = sortOf E (key y) := by
    intro y hy
    unfold sortOf
    rw [h.entries]
    split
    · rename_i he
      have : TelosState.entries E.globals E.commands (key x') = [] := by
        unfold TelosState.entries
        rw [h.fresh ha.name hn]
      rw [← he, this]
      rfl
    · rfl
  refine ⟨{ sorts := ?_, items := ?_, names := ?_, operators := ?_, terms := ?_, binders := ?_, vars := ?_, cached := ?_, words := ?_ },
    h.real, rfl, h.once_after _ _ _ _, fun y hy => .tail _ (h.sorts y hy), ?_, ?_⟩
  · refine ⟨fun y hy => ?_, h.inside.sorts.bool.1, ?_⟩
    · rw [hs y hy]
      exact h.inside.sorts.sorts y hy
    · unfold sortOf
      rw [h.entries]
      split
      · rfl
      · exact h.inside.sorts.bool.2
  · intro y hy
    rw [hm, List.lookup_cons]
    by_cases hxy : y = x'
    · subst hxy
      rw [ite_eq_left rfl, beq_self_eq_true]
      exact hi
    · rw [ite_eq_right fun hk => hxy (key_inj ha.name hy hk).symm, beq_eq_false_iff_ne.mpr hxy]
      exact h.inside.items y hy
  · intro k' hk
    rw [hm] at hk
    split at hk
    · rename_i he; rw [← he, hlit]; rfl
    · exact h.inside.names k' hk
  · intro y hy
    rw [List.lookup_cons] at hy
    by_cases hxy : y = x'
    · subst hxy; exact hlook
    · rw [beq_eq_false_iff_ne.mpr hxy] at hy
      exact h.inside.operators y hy
  · exact h.inside.terms
  · exact h.inside.binders
  · exact h.inside.vars
  · exact fun _ _ => Iff.rfl
  · intro w hw
    rw [hm, ite_eq_right]
    · exact h.inside.words w hw
    · rintro rfl
      exact hwords (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto)
  · intro y hy
    rw [List.lookup_cons] at hy
    split at hy
    · rename_i he; exact eq_of_beq he ▸ .head _
    · exact .tail _ (h.symbols y hy)
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ha.name
    · exact h.names y hy

/-- A declared sort. -/
theorem Top.sort (h : Top E real scope n items seen) {a x : String} (hb : okBind a = true)
    (hx : symbolName a = some x) (hn : x ∉ seen) (ht : x ∉ theorySorts) :
    Top (declared E (key x) (.sort (.sort (n + 1))) (n + 1) ((x, .declared n) :: scope)) real
      ((x, .declared n) :: scope) (n + 1) items (x :: seen) ∧ Later scope ((x, .declared n) :: scope) := by
  obtain ⟨x', hx', ha, hlit, hlook, hwords⟩ := okBind_ok hb
  obtain rfl := Option.some.inj (hx'.symm.trans hx)
  have hm : ∀ k', meanings (declared E (key x') (.sort (.sort (n + 1))) (n + 1) ((x', .declared n) :: scope)) {} k' =
      if key x' = k' then [.sort (.sort (n + 1))] else meanings E {} k' := by
    intro k'
    unfold meanings
    rw [show ({} : Telos.Frontend.Elab.Scope).bindings.find? k' = none from find_empty k']
    exact h.entries _ _ _ _ _
  have hnew : scope.lookup x' = none := by
    by_contra hc
    exact hn (h.sorts _ hc)
  refine ⟨⟨{ sorts := ?_, items := ?_, names := ?_, operators := h.inside.operators, terms := h.inside.terms, binders := h.inside.binders, vars := h.inside.vars, cached := fun _ _ => Iff.rfl, words := ?_ },
    h.real, rfl, h.once_after _ _ _ _, ?_, fun y hy => .tail _ (h.symbols y hy), ?_⟩, ?_⟩
  · refine ⟨fun y hy => ?_, ?_, ?_⟩
    · unfold sortOf
      rw [h.entries, List.lookup_cons]
      by_cases hxy : y = x'
      · subst hxy
        rw [ite_eq_left rfl, beq_self_eq_true]
        exact .inl rfl
      · rw [ite_eq_right fun hk => hxy (key_inj ha.name hy hk).symm, beq_eq_false_iff_ne.mpr hxy]
        exact h.inside.sorts.sorts y hy
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr]
      · exact h.inside.sorts.bool.1
      · rintro rfl
        exact ht (by decide)
    · unfold sortOf
      rw [h.entries, ite_eq_right]
      · exact h.inside.sorts.bool.2
      · intro hk
        exact ht (key_bool ha.name hk ▸ by decide)
  · intro y hy
    rw [hm]
    by_cases hxy : y = x'
    · subst hxy
      rw [ite_eq_left rfl]
      have : items.lookup y = none := by
        by_contra hc
        exact hn (h.symbols _ hc)
      change Stands _ (items.lookup y)
      rw [this]
      simp [Stands, Entry.isSort]
    · rw [ite_eq_right fun hk => hxy (key_inj ha.name hy hk).symm]
      exact h.inside.items y hy
  · intro k' hk
    rw [hm] at hk
    split at hk
    · rename_i he; rw [← he, hlit]; rfl
    · exact h.inside.names k' hk
  · intro w hw
    rw [hm, ite_eq_right]
    · exact h.inside.words w hw
    · rintro rfl
      exact hwords (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto)
  · intro y hy
    rw [List.lookup_cons] at hy
    split at hy
    · rename_i he; exact eq_of_beq he ▸ .head _
    · exact .tail _ (h.sorts y hy)
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ha.name
    · exact h.names y hy
  · refine ⟨fun y d hy => ?_, fun y hy => ?_⟩
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr]
      · exact hy
      · rintro rfl
        rw [hnew] at hy
        contradiction
    · rw [List.lookup_cons]
      by_cases hxy : y = x'
      · subst hxy
        rw [beq_self_eq_true]
        exact .inr ⟨⟨n, rfl⟩, ht⟩
      · rw [beq_eq_false_iff_ne.mpr hxy]
        exact .inl hy

/-- A command that declares nothing, but may say what numerals are. -/
theorem Top.logic (h : Top E real scope n items seen) (r : Bool) :
    Top { E with real := r, commands := E.commands + 1 } r scope n items seen := by
  have he : ∀ k, TelosState.entries E.globals (E.commands + 1) k = TelosState.entries E.globals E.commands k := by
    intro k
    unfold TelosState.entries
    cases hf : E.globals.find? k with
    | none => rfl
    | some ds =>
      obtain ⟨⟨i, e, rfl, hi⟩, -⟩ := h.once _ _ hf
      simp [hi, Nat.lt_succ_of_lt hi]
  have hm : ∀ k, meanings { E with real := r, commands := E.commands + 1 } {} k = meanings E {} k := by
    intro k
    unfold meanings
    dsimp only
    rw [he]
  have hs : ∀ k, sortOf { E with real := r, commands := E.commands + 1 } k = sortOf E k := by
    intro k
    unfold sortOf
    dsimp only
    rw [he]
  refine ⟨{ sorts := ⟨fun x hx => ?_, h.inside.sorts.bool.1, ?_⟩, items := fun x hx => ?_, names := fun k hk => ?_, operators := h.inside.operators, terms := h.inside.terms, binders := h.inside.binders, vars := h.inside.vars, cached := h.inside.cached, words := fun w hw => ?_ },
    rfl, h.count, fun k ds hk => ?_, h.sorts, h.symbols, h.names⟩
  · rw [hs]; exact h.inside.sorts.sorts x hx
  · rw [hs]; exact h.inside.sorts.bool.2
  · rw [hm]; exact h.inside.items x hx
  · rw [hm] at hk; exact h.inside.names k hk
  · rw [hm]; exact h.inside.words w hw
  · obtain ⟨⟨i, e, h1, hi⟩, h2⟩ := h.once _ _ hk
    exact ⟨⟨i, e, h1, Nat.lt_succ_of_lt hi⟩, h2⟩

end Noesis.TelosDeclarations
