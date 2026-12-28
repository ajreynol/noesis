import TelosAtoms

/-!
# The applications that Telos reads

The head of an application is a function that the text declares, or an operator. Telos builds the
term that Noesis reads if it does so for the arguments.
-/

namespace Noesis.TelosApplications

set_option autoImplicit false

open Smtm SmtEval
open SmtLib (symbolName numeralValue)
open SmtLib.Syntax (SortScope)
open ReaderSyntax
open LogosTheories (Read Item build)
open Telos (Node Op Kind TypeNode)
open Telos.Frontend
open Telos.Frontend.Elab (M Entry canon opTable resolveOp readArgs app)

attribute [local irreducible] opTable

open TelosClashes
open TelosState TelosNodes TelosTable TelosApply TelosFunctions TelosTyping TelosDatatypes TelosNames TelosAtoms
open TelosTables (Keeps)

attribute [local instance] TelosTheories.style

variable {W : Whole} {E : Env W} {scope : SortScope} {sc : LogosTheories.Scope} {l : Telos.Frontend.Elab.Scope}
  {bound : Bound}

/-! ## Loops -/

/-- A loop over `xs`. `I` is what holds of the elements that remain and of the state. -/
theorem yields_loop {α β : Type} {I : List α → β → Prop} : ∀ {xs : List α} {init : β}
    {f : (a : α) → a ∈ xs → β → M (ForInStep β)}, I xs init →
    (∀ a rest b (ha : a ∈ xs), I (a :: rest) b → Yields E (f a ha b) (fun s => ∃ b', s = .yield b' ∧ I rest b')) →
    (hk : ∀ a ha b, Keeps (f a ha b) := by keeps) → Yields E (forIn' xs init f) (I [])
  | [], init, f, h0, _, _ => by rw [List.forIn'_nil]; exact yields_pure h0
  | x :: xs, init, f, h0, h, hk => by
    rw [List.forIn'_cons]
    refine (h x xs init (by simp) h0).bind (fun s hs => ?_) fun _ => by keeps [hk _ _ _]
    obtain ⟨b', rfl, hb⟩ := hs
    exact yields_loop hb (fun a rest b ha hi => h a rest b (List.mem_cons_of_mem _ ha) hi) fun _ _ _ => hk _ _ _

/-- A change to the parts of the state that the theorem does not mention. -/
theorem yields_before {f : Telos.Frontend.Elab.State → Array Node} :
    Yields E (modify fun s => { s with before := f s }) (fun _ => True) :=
  yields_modify (fun _ hs => ⟨hs.globals, hs.commands, hs.real, hs.input, hs.sorts, hs.interned, hs.bvars, hs.expansions⟩)
    trivial

theorem yields_readArgs {α : Type} {R : Node → α → Prop} {ts : List Telos.Sexp} {rs : List α}
    {read : (t : Telos.Sexp) → t ∈ ts → M Node}
    (h : List.Forall₂ (fun t r => ∀ ht, Yields E (read t ht) (R · r)) ts rs) (hk : ∀ t ht, Keeps (read t ht) := by keeps) :
    Yields E (readArgs ts read) (fun cs => List.Forall₂ R cs.toList rs) := by
  unfold readArgs
  refine (yields_get (P := fun _ => True) fun _ _ => trivial).bind fun s _ => ?_
  dsimp only
  refine Yields.bind (P := fun cs => List.Forall₂ R cs.toList rs) ?_ (fun cs hcs => ?_)
  · refine (yields_loop (I := fun rest cs => ∃ rs1 rs2, List.Forall₂ R cs.toList rs1 ∧
      List.Forall₂ (fun t r => ∀ ht, Yields E (read t ht) (R · r)) rest rs2 ∧ rs = rs1 ++ rs2) ?_ ?_ fun _ _ _ => by keeps [hk _ _]).mono ?_
    · exact ⟨[], rs, by simp, h, rfl⟩
    · rintro a rest cs ha ⟨rs1, rs2, h1, h2, rfl⟩
      obtain _ | ⟨h3, h4⟩ := h2
      refine (h3 ha).bind fun n hn => yields_before.bind fun _ _ => yields_pure ⟨_, rfl, ?_⟩
      exact ⟨rs1 ++ [_], _, by simpa using List.rel_append h1 (.cons hn .nil), h4, by simp⟩
    · rintro cs ⟨rs1, rs2, h1, h2, rfl⟩
      cases h2
      simpa using h1
  · exact yields_before.bind fun _ _ => yields_pure hcs

/-! ## Applications of a name -/

/-- An operator without indices has no declaration for `(f i x)`. -/
theorem no_flat {ds : List SmtOps.Decl} (h : ∀ d ∈ ds, isPlain d = true) {m : Nat} :
    ds.toArray.filter (fun d => decide (d.indexArity > 0) && decide (d.indexArity ≤ m)) = #[] := by
  rw [Array.filter_eq_empty_iff]
  intro d hd
  have := h d (by simpa using hd)
  simp only [isPlain, Bool.and_eq_true, beq_iff_eq] at this
  simp [this.1]

variable {xs : List Telos.Sexp} {rs : List Read}

/-- The arguments of a definition, with their casts. -/
theorem yields_castParams (ps : List (String × Bool)) (cs : Array Node) :
    Yields E ((cs.zip ps.toArray).mapM fun (p : Node × String × Bool) =>
      if p.2.2 then Telos.Frontend.toReal Telos.Frontend.Elab.intern p.1 else pure p.1)
      (fun ds => ds.toList = castParams ps cs.toList) := by
  rw [Array.mapM_eq_mapM_toList]
  refine Yields.map ?_
  refine (yields_mapM (R := fun p n => n = if p.2.2 then realNode p.1 else p.1) fun p _ => ?_).mono fun ns hns => ?_
  · split
    · exact yields_toReal _
    · exact yields_pure rfl
  · unfold castParams
    simp only [Array.toList_zip] at hns ⊢
    generalize cs.toList.zip ps = qs at hns
    induction hns with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons, h, ← ih]

/-- **Telos expands a definition as Noesis does.** -/
theorem yields_macro (hs : InScope E scope sc l bound) {f x : String} {r : Read} (hf : NameOk f x)
    {u : Nat} {ps : List (String × Bool)} {re : Bool} {b : Telos.Sexp} (hm : meanings E l (key x) = [.macro u ps re b])
    {i : Item} (hi : sc.items.lookup x = some i) (hr : i.applyTo sc.binders rs = some r)
    {read : Telos.Frontend.Elab.Scope → (t : Telos.Sexp) → sizeOf t < sizeOf (Telos.Sexp.expr (.atom (unquote f) :: xs)) →
      M Node}
    {expand : (upto' : Nat) → upto' < E.commands → Telos.Frontend.Elab.Scope → Telos.Sexp → M Node}
    (hexp : ∀ u h l b, expand u h l b = Telos.Frontend.Elab.readTerm u l b)
    (hargs : List.Forall₂ (fun t r => ∀ ht, Yields E (read l t ht) (Shows · r)) xs rs)
    (hk : ∀ l t ht, Keeps (read l t ht) := by keeps) :
    Yields E (app E.commands l (.atom (unquote f)) xs read expand) (Shows · r) := by
  have hk' : ∀ u h l b, Keeps (expand u h l b) := fun u h l b => hexp u h l b ▸ TelosTables.keeps_readTerm u l b
  obtain ⟨k, g0, names, hl, hM, -, hA, hK⟩ := hs.macros x hf.name u ps re b hm
  obtain rfl := Option.some.inj (hl.symm.trans hi)
  simp only [LogosTheories.Item.applyTo] at hr
  split at hr <;> try contradiction
  rename_i hlen
  obtain ⟨g, h1, h2, h3⟩ := hM.reads
  obtain ⟨rs', h4, h5⟩ := h1 _ _ _ hr
  unfold Telos.Frontend.Elab.app
  dsimp only
  refine (yields_lookup _).bind fun es hes => ?_
  rw [hf.canon, hm] at hes
  subst hes
  dsimp only [List.head?_cons]
  refine yields_ite (fun _ => yields_fail) fun _ => ?_
  refine (yields_readArgs (hargs.imp fun t r h ht => h _)).bind fun cs hcs => ?_
  refine (yields_castParams ps cs).bind fun ds hds => ?_
  have h6 := h5 _ hcs
  rw [← hds] at h6
  have hkeys : ds.map Telos.Key.mk = (ds.toList.map Telos.Key.mk).toArray := by
    apply Array.toList_inj.mp
    rw [Array.toList_map]
  refine (yields_get (P := fun s => ∀ n, s.expansions[(l.quantifier, u, ds.map Telos.Key.mk)]? = some n → Shows n r)
    fun s hs n hn => (h2 _ _).mp (hs.expansions _ _ _ _ hn) ds.toList _ _ _ hkeys hA h6 h4).bind fun s hs' => ?_
  split
  · rename_i n hn
    exact yields_pure (hs' n hn)
  rw [dite_eq_left hM.before, hexp]
  -- What the expansion stands for does not depend on what Noesis has for the arguments.
  have hall : Yields E (expansion u ps re b l ds.toList) fun n => ∀ i : { i : List LogosTheories.Variable × List Read × Read //
      Apart names i.1 ∧ List.Forall₂ Shows ds.toList i.2.1 ∧ g i.1 i.2.1 = some i.2.2 }, Shows n i.1.2.2 :=
    yields_all ((h3 E (.refl _ _) l _ _ _ _ hK hA h6 h4).mono fun _ _ => trivial)
      fun ⟨_, h7, h8, h9⟩ => h3 E (.refl _ _) l _ _ _ _ hK h7 h8 h9
  have hstore : ∀ n : Node, (∀ i : { i : List LogosTheories.Variable × List Read × Read //
      Apart names i.1 ∧ List.Forall₂ Shows ds.toList i.2.1 ∧ g i.1 i.2.1 = some i.2.2 }, Shows n i.1.2.2) →
      Yields E (do
        let expansions ← modifyGet fun s => (s.expansions, { s with expansions := {} })
        modify fun s => { s with expansions := expansions.insert (l.quantifier, u, ds.map Telos.Key.mk) n }
        pure n) (Shows · r) := by
    intro n hn
    refine (yields_modifyGet (P := fun m => ∀ (q u : Nat) (ns : Array Telos.Key) (n : Node), m[(q, u, ns)]? = some n →
      E.expansions u ns n) fun s hs => ⟨⟨hs.globals, hs.commands, hs.real, hs.input, hs.sorts, hs.interned, hs.bvars,
        by simp⟩, hs.expansions⟩).bind fun m hm => ?_
    refine Yields.bind (P := fun _ => True) (yields_modify (fun s hs => ⟨hs.globals, hs.commands, hs.real, hs.input,
      hs.sorts, hs.interned, hs.bvars, fun q u' ns n' hq => ?_⟩) trivial) fun _ _ => yields_pure ?_
    · dsimp only at hq
      rw [Std.HashMap.getElem?_insert] at hq
      split at hq
      · rename_i he
        obtain ⟨-, he'⟩ := Prod.mk.inj (eq_of_beq he)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
        obtain rfl := Option.some.inj hq
        refine (h2 _ _).mpr fun ns vs rs r hk h7 h8 h9 => ?_
        have : ds.toList = ns := by
          have hk' := congrArg Array.toList (hkeys.symm.trans hk)
          exact List.map_injective_iff.mpr (fun _ _ h => (Telos.Key.mk.inj h)) hk'
        subst this
        exact hn ⟨⟨vs, rs, r⟩, h7, h8, h9⟩
      · exact hm q u' ns n' hq
    · exact hn ⟨⟨_, _, _⟩, hA, h6, h4⟩
  unfold expansion bodyScope at hall
  cases re <;> simp only [Bool.false_eq_true, ite_true, ite_false, pure_bind, bind_pure] at hall ⊢
  · exact hall.bind hstore
  · rw [← bind_assoc]
    exact hall.bind hstore

/-- `(is c x)`, where no datatype is declared. -/
theorem no_tester {name : String} {d : SmtOps.Decl} {idxs : Array Telos.Sexp} {it : M (List Node)} {cs : Array Node}
    {P : Node → Prop} (hp : ∀ k, ∀ e ∈ entries E.globals E.commands k, isPart e = false) (hd : d.head = .tester) :
    Yields E (Telos.Frontend.Elab.opApp E.commands name d idxs it cs) P := by
  unfold Telos.Frontend.Elab.opApp
  rw [hd]
  dsimp only
  rcases idxs with ⟨_ | ⟨_ | _, _ | ⟨_, _⟩⟩⟩
  case cons.atom.nil c =>
    refine (yields_globalEntries (canon c)).bind fun es hes => ?_
    refine yields_ite (fun _ => yields_fail) fun _ => ?_
    rw [filterMapM_none (xs := es), pure_bind]
    · exact yields_throw
    · intro e he
      have := hp _ e (hes ▸ he)
      cases e <;> first | rfl | contradiction
  all_goals exact yields_throw

/-- A tester takes one argument. -/
theorem tester_size {name : String} {d : SmtOps.Decl} {idxs : Array Telos.Sexp} {it : M (List Node)} {cs : Array Node}
    {P : Node → Prop} (hd : d.head = .tester) (hs : cs.size ≠ 1) :
    Yields E (Telos.Frontend.Elab.opApp E.commands name d idxs it cs) P := by
  unfold Telos.Frontend.Elab.opApp
  rw [hd]
  dsimp only
  rcases idxs with ⟨_ | ⟨_ | _, _ | ⟨_, _⟩⟩⟩
  case cons.atom.nil c =>
    refine (yields_globalEntries (canon c)).bind fun es hes => ?_
    exact yields_ite (fun _ => yields_fail) fun h => absurd (by simpa using h) hs
  all_goals exact yields_throw

/-- For Telos, `(is c x)` can only be a tester. -/
theorem yields_isCall {name : String} {cs : Array Node} {it : M (List Node)} {flat : Array SmtOps.Decl → M (Option Node)}
    {P : Option Node → Prop} (hf : Yields E (flat #[⟨"is", 1, .exact 1, .tester⟩]) P) :
    Yields E (match opTable["is"]? with
      | none => pure none
      | some ds => if let some d := resolveOp ds 0 cs.size then
          some <$> Telos.Frontend.Elab.opApp E.commands name d #[] it cs
        else flat ds) P := by
  rw [opTable_look, look_is, ite_eq_right (by simp)]
  dsimp only
  rw [show resolveOp [⟨"is", 1, .exact 1, .tester⟩].toArray 0 cs.size = none from rfl]
  exact hf

/-- What the operator `x` of the theory gives for the arguments. -/
theorem yields_opCall {name x : String} {cs : Array Node} {it : M (List Node)} {flat : Array SmtOps.Decl → M (Option Node)}
    (hp : ∀ d ∈ look x, isPlain d = true) (hf : Yields E (flat (look x).toArray) fun _ => False) :
    Yields E (match opTable[x]? with
      | none => pure none
      | some ds => if let some d := resolveOp ds 0 cs.size then
          some <$> Telos.Frontend.Elab.opApp E.commands name d #[] it cs
        else flat ds) (fun o => ∀ n, o = some n → opNode x cs.toList = some n) := by
  rw [opTable_look]
  by_cases hl : look x = []
  · rw [ite_eq_left hl]
    exact yields_pure (by simp)
  rw [ite_eq_right hl]
  dsimp only
  split
  · rename_i d hd
    refine ((yields_opApp E.commands name (hp d (mem_resolve hd)) _ _).mono fun n hn m hm => ?_).map
    obtain rfl := Option.some.inj hm
    unfold opNode
    rw [show cs.toList.length = cs.size from rfl, hd]
    exact hn
  · exact hf.mono fun _ h => h.elim

/-- The application of an operator whose name is not declared. -/
theorem yields_operator {a : String} (hi : ∀ e ∈ meanings E l (canon a), e.isSort = true)
    (hp : ∀ d ∈ look (canon a), isPlain d = true)
    {read : Telos.Frontend.Elab.Scope → (t : Telos.Sexp) → sizeOf t < sizeOf (Telos.Sexp.expr (.atom a :: xs)) →
      M Node}
    {expand : (upto' : Nat) → upto' < E.commands → Telos.Frontend.Elab.Scope → Telos.Sexp → M Node}
    {A : List Node → Prop} {P : Node → Prop}
    (hall : ∀ {Q : (t : Telos.Sexp) → t ∈ xs → sizeOf t < sizeOf (Telos.Sexp.expr (.atom a :: xs))},
      Yields E (readArgs xs fun t ht => read l t (Q t ht)) (A ·.toList))
    (h : ∀ {cs n}, A cs → opNode (canon a) cs = some n → P n)
    (hk : ∀ l t ht, Keeps (read l t ht) := by keeps) (hk' : ∀ u h l b, Keeps (expand u h l b) := by keeps) :
    Yields E (app E.commands l (.atom a) xs read expand) P := by
  unfold Telos.Frontend.Elab.app
  dsimp only
  refine (yields_lookup _).bind fun es hes => ?_
  rw [← hes] at hi
  have skip : ∀ {α : Type} {g : Entry → M (Option α)}, (∀ e, e.isSort = true → g e = pure none) →
      Yields E (es.filterMapM g) (· = []) := fun hg => by
    rw [filterMapM_none fun e he => hg e (hi e he)]
    exact yields_pure rfl
  split
  · rename_i h
    have := hi _ (List.mem_of_mem_head? h)
    contradiction
  · refine hall.bind fun cs hcs => ?_
    have pass : ∀ {op : Option Node}, (∀ n, op = some n → opNode (canon a) cs.toList = some n) →
        Yields E (match Telos.Frontend.Elab.resolve ([] ++ op.toList) with
          | some n => pure n
          | none => throw s!"unknown function {a}" : M Node) P := by
      intro op hop
      cases op with
      | none => exact yields_throw
      | some n => exact yields_pure (h hcs (hop n rfl))
    refine (skip fun e he => ?_).bind fun bound hb => ?_
    · cases e <;> first | rfl | contradiction
    · subst hb
      refine Yields.bind (P := fun o => ∀ n, o = some n → opNode (canon a) cs.toList = some n) ?_ fun op hop => ?_
      · refine Yields.tryCatch (yields_opCall hp ?_) fun e => yields_throw
        rw [no_flat hp]
        exact yields_throw
      · refine yields_ite (fun _ => ?_) fun _ => pass hop
        refine (skip fun e he => ?_).bind fun bound hb => ?_
        · cases e <;> first | rfl | contradiction
        · subst hb
          exact pass hop

theorem yields_apply (hs : InScope E scope sc l bound) {f x : String} {r : Read} (hx : symbolName f = some x)
    (hok : okSymbol f = true) (hr : LogosTheories.readApplication LogosTheories.Dialect.builder sc f rs = some r)
    (hn : rs ≠ [])
    {read : Telos.Frontend.Elab.Scope → (t : Telos.Sexp) → sizeOf t < sizeOf (Telos.Sexp.expr (.atom (unquote f) :: xs)) →
      M Node}
    {expand : (upto' : Nat) → upto' < E.commands → Telos.Frontend.Elab.Scope → Telos.Sexp → M Node}
    (hexp : ∀ u h l b, expand u h l b = Telos.Frontend.Elab.readTerm u l b)
    (hargs : List.Forall₂ (fun t r => ∀ ht, Yields E (read l t ht) (Shows · r)) xs rs)
    (hk : ∀ l t ht, Keeps (read l t ht) := by keeps) :
    Yields E (app E.commands l (.atom (unquote f)) xs read expand) (Shows · r) := by
  have hk' : ∀ u h l b, Keeps (expand u h l b) := fun u h l b => hexp u h l b ▸ TelosTables.keeps_readTerm u l b
  obtain ⟨ha, -, -⟩ := okSymbol_ok hok hx
  by_cases hmac : ∃ u ps re b, meanings E l (key x) = [.macro u ps re b]
  · obtain ⟨u, ps, re, b, hm⟩ := hmac
    simp only [LogosTheories.readApplication, hx, Option.bind_eq_bind, Option.bind_some] at hr
    cases hl : sc.items.lookup x with
    | none =>
      obtain ⟨k, g, _, h1, -⟩ := hs.macros x ha.name u ps re b hm
      rw [hl] at h1
      contradiction
    | some i =>
      rw [hl] at hr
      exact yields_macro hs ha hm hl hr hexp hargs
  have hi := hs.items x ha.name
  have ho := hs.operators x ha.name
  rw [← ha.canon] at hi ho
  simp only [LogosTheories.readApplication, hx, Option.bind_eq_bind, Option.bind_some] at hr
  have hall : ∀ {P : (t : Telos.Sexp) → t ∈ xs → sizeOf t < sizeOf (Telos.Sexp.expr (.atom (unquote f) :: xs))},
      Yields E (readArgs xs fun t ht => read l t (P t ht)) (fun cs => List.Forall₂ Shows cs.toList rs) :=
    yields_readArgs (hargs.imp fun t r h ht => h _)
  cases hl : sc.items.lookup x with
  | some i =>
    unfold Telos.Frontend.Elab.app
    dsimp only
    refine (yields_lookup _).bind fun es hes => ?_
    rw [hl] at hr hi
    replace ho := ho i hl
    -- Telos has one meaning for the declared name, and applies it.
    obtain ⟨e, h1, h2, h3⟩ : ∃ e, meanings E l (canon (unquote f)) = [e] ∧
        ((∃ n, e = .term n) ∨ isPart e = true) ∧ ∀ {cs : Array Node}, List.Forall₂ Shows cs.toList rs →
          Yields E (Telos.Frontend.Elab.applyEntry (unquote f) e cs) (Shows · r) := by
      cases i with
      | function n g =>
        obtain ⟨e, h1, h2, h3⟩ := hi.resolve_right (ha.canon ▸ hmac)
        simp only [LogosTheories.Item.applyTo] at hr
        split at hr <;> try contradiction
        rename_i hlen
        exact ⟨e, h1, .inr (selector_part h2), fun hcs => h3 E _ hlen hcs hr⟩
      | constructor v n g =>
        obtain ⟨e, h1, h2, h3, -⟩ := hi
        simp only [LogosTheories.Item.applyTo] at hr
        split at hr <;> try contradiction
        rename_i hlen
        exact ⟨e, h1, .inr h2, fun hcs => h3 E _ hlen hcs hr⟩
      | term r0 =>
        cases rs with
        | nil => contradiction
        | cons => contradiction
      | value r0 =>
        obtain ⟨n, h1, h2, h3⟩ := hi
        refine ⟨_, h1, .inl ⟨n, rfl⟩, fun {cs} hcs => ?_⟩
        have hne : cs.toList ≠ [] := by
          intro h
          rw [h] at hcs
          cases hcs
          exact hn rfl
        replace h2 : TelosFunctions.Symbol n := by
          refine h2.resolve_right fun h => ?_
          cases rs with
          | nil => exact hn rfl
          | cons a rest =>
            simp only [LogosTheories.Item.applyTo, LogosTheories.applyAll] at hr
            contradiction
        have h4 : Shows (castNode (.node .APPLY_UF n) cs) r := by simpa using apply_shows h2 h3 hcs hne hr
        unfold Telos.Frontend.Elab.applyEntry
        dsimp only
        refine yields_ite (fun h => absurd (by simpa using h) hne) fun _ => (yields_mkApp _ _).mono fun _ hm => hm ▸ h4
    rw [hes, h1]
    dsimp only [List.head?_cons]
    split
    · rename_i hm
      obtain rfl := Option.some.inj hm
      rcases h2 with ⟨n, h2⟩ | h2 <;> contradiction
    refine hall.bind fun cs hcs => ?_
    -- If the arguments have types, then so does the node that Telos makes.
    have h4 : Yields E (Telos.Frontend.Elab.applyEntry (unquote f) e cs) (fun m => Shows m r ∧ ∀ k, Ready W k e i →
        (∀ c ∈ cs.toList, Typed c) → k ≤ cs.toList.length → Telos.Frontend.Elab.isReading m = true) := by
      by_cases h : ∃ k, Ready W k e i ∧ (∀ c ∈ cs.toList, Typed c) ∧ k ≤ cs.toList.length
      · obtain ⟨k, h5, h6, h7⟩ := h
        exact (h3 hcs).and ((h5 E _ hn h7 hcs h6 hr).mono fun _ h _ _ _ _ => h)
      · exact (h3 hcs).mono fun m hm => ⟨hm, fun k h5 h6 h7 => (h ⟨k, h5, h6, h7⟩).elim⟩
    have h6 : Yields E ([e].filterMapM fun e => (match e with
        | .sort _ | .macro .. | .ptype .. | .sortCons .. => pure none
        | e => tryCatch (some <$> Telos.Frontend.Elab.applyEntry (unquote f) e cs true)
            fun err => if [e].length == 1 then throw err else pure none : M (Option Node)))
          fun ms => ∃ m, ms = [m] ∧ Shows m r ∧ ∀ k, Ready W k e i → (∀ c ∈ cs.toList, Typed c) →
            k ≤ cs.toList.length → Telos.Frontend.Elab.isReading m = true := by
      refine yields_filterOne ?_
      rcases h2 with ⟨n, rfl⟩ | h2
      · exact Yields.tryCatch (Yields.map (h4.mono fun m hm => ⟨m, rfl, hm⟩)) fun _ => yields_throw
      · cases e <;> first
          | contradiction
          | exact Yields.tryCatch (Yields.map (h4.mono fun m hm => ⟨m, rfl, hm⟩)) fun _ => yields_throw
    refine h6.bind fun bound hb => ?_
    obtain ⟨m, rfl, h5, h6⟩ := hb
    -- If the operator has a reading with a type, then so has the declared function.
    refine Yields.bind (P := fun o => ∀ n, o = some n → Telos.Frontend.Elab.isReading n = true →
      Telos.Frontend.Elab.isReading m = true) (Yields.tryCatch ?_ fun e => yields_pure (by simp)) fun op hop => ?_
    · rcases ho with ho | ⟨e', he', k, hk, hready, his'⟩
      · rw [opTable_look, ho]
        exact yields_pure (by simp)
      obtain rfl : e = _ := (List.cons.inj (h1.symm.trans he')).1
      rw [← ha.canon] at hk
      rcases clashes_ok hk with his | ⟨⟨g, hg⟩, h7, -⟩
      · rw [his]
        refine yields_isCall ?_
        split
        · rename_i d hd
          obtain rfl : d = ⟨"is", 1, .exact 1, .tester⟩ := by
            rcases orElse_some hd with h | h
            · simpa using (Array.mem_filter.mp (Array.mem_of_find?_eq_some h)).1
            · simpa using (Array.mem_filter.mp (Array.mem_of_getElem? h)).1
          rcases his' (ha.canon ▸ his) with hflat | hsize
          · exact Yields.map (no_tester (hs.parts hflat) rfl)
          · refine Yields.map (tester_size rfl ?_)
            have h8 := hsize _ _ _ hr
            rw [← hcs.length_eq, Array.length_toList] at h8
            simp only [Array.size_extract]
            omega
        · exact yields_throw
      · have hp := builder_plain hg
        refine (yields_opCall hp ?_).mono fun o ho n hn h8 => ?_
        · rw [no_flat hp]
          exact yields_throw
        · have h9 := ho n hn
          refine h6 k hready (typed_op hg h9 (reading_typed h8)) ?_
          refine Nat.le_of_not_lt fun hlt => ?_
          rw [opNode_least h7 (Nat.lt_of_lt_of_le hlt (Nat.le_max_left _ _))] at h9
          contradiction
    · refine Yields.bind (P := (· = [m])) ?_ fun bound hb => ?_
      · exact yields_pure rfl
      · subst hb
        rw [resolve_first hop]
        exact yields_pure h5
  | none =>
    rw [hl] at hr hi
    simp only [Option.bind_eq_some_iff] at hr
    obtain ⟨g, hg, hr⟩ := hr
    obtain ⟨h1, h2⟩ := builder_key hok hx hg
    refine yields_operator (A := (List.Forall₂ Shows · rs)) hi (by rw [h1]; exact h2) hall (fun hcs hn => ?_) hk hk'
    rw [h1] at hn
    exact build_shows (builder_builds hg) (operators_right hg) (fun h1 h2 => typed_op hg h1 h2) hcs hn hr

/-! ## Operators with indices -/

theorem resolve_one' {d d' : SmtOps.Decl} {i m : Nat} (h : resolveOp [d].toArray i m = some d') : d' = d := by
  simpa using mem_resolve h

/-- The indices of an operator, which are numerals. -/
theorem yields_indices : ∀ {is : List String} {ns : List Int}, LogosTheories.numerals is = some ns →
    Yields E ((is.map fun i => Telos.Sexp.atom (unquote i)).toArray.mapM Telos.Frontend.Elab.numeralIdx) (· = ns.toArray) := by
  intro is ns h
  rw [Array.mapM_eq_mapM_toList]
  refine Yields.map ?_
  refine Yields.mono (P := (· = ns)) ?_ fun a h => by rw [h]
  dsimp only
  unfold LogosTheories.numerals at h
  induction is generalizing ns with
  | nil =>
    obtain rfl := Option.some.inj h
    exact yields_pure rfl
  | cons i is ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨n, hn, rfl⟩, ms, hms, rfl⟩ := h
    rw [List.map_cons, List.mapM_cons]
    refine Yields.bind (P := (· = Int.ofNat n)) ?_ fun a ha => (ih hms).bind fun b hb => yields_pure (by rw [ha, hb])
    obtain ⟨h1, -⟩ := constant_plain (.inl (by rw [hn]; rfl))
    obtain ⟨c, cs, hl, hd, rfl⟩ := numeral_digits hn
    rw [h1, Telos.Frontend.Elab.numeralIdx]
    have : i = String.ofList (c :: cs) := by rw [← hl, String.ofList_toList]
    rw [this, TelosLiterals.toInt_digits (by simp) hd]
    exact yields_pure rfl

theorem indexed_builds {f : String} {is : List String} {g : LogosTheories.Builder}
    (h : LogosTheories.Dialect.indexedBuilder f is = some g) (M : SmtModel) : ∃ m, LogosTheories.Builds M m g :=
  let ⟨m, _, h⟩ := LogosTheories.Dialect.indexedBuilder_agrees h M
  ⟨m, h⟩

theorem yields_indexed {f x : String} {is : List String} {r : Read} (hx : symbolName f = some x)
    (hcanon : canon (unquote f) = x) (hw : x ∈ indexedNames) {g : LogosTheories.Builder} {k : Nat}
    (hg : LogosTheories.Dialect.indexedBuilder f is = some g) (hr : build g rs k = some r)
    {read : Telos.Frontend.Elab.Scope → (t : Telos.Sexp) → sizeOf t < sizeOf (Telos.Sexp.expr
      (.expr (.atom "_" :: .atom (unquote f) :: is.map fun i => .atom (unquote i)) :: xs)) → M Node}
    {expand : (upto' : Nat) → upto' < E.commands → Telos.Frontend.Elab.Scope → Telos.Sexp → M Node}
    (hargs : List.Forall₂ (fun t r => ∀ ht, Yields E (read l t ht) (Shows · r)) xs rs)
    (hk : ∀ l t ht, Keeps (read l t ht) := by keeps) :
    Yields E (app E.commands l (.expr (.atom "_" :: .atom (unquote f) :: is.map fun i => .atom (unquote i))) xs
      read expand) (Shows · r) := by
  obtain ⟨k, ns, m, h1, h2, h3⟩ := indexed_right hx hg hw
  have hall : ∀ {P : (t : Telos.Sexp) → t ∈ xs → sizeOf t < sizeOf (Telos.Sexp.expr
      (.expr (.atom "_" :: .atom (unquote f) :: is.map fun i => .atom (unquote i)) :: xs))},
      Yields E (readArgs xs fun t ht => read l t (P t ht)) (fun cs => List.Forall₂ Shows cs.toList rs) :=
    yields_readArgs (hargs.imp fun t r h ht => h _)
  unfold Telos.Frontend.Elab.app
  dsimp only
  split
  · contradiction
  · rename_i heq hread
    obtain ⟨-, h4⟩ := List.cons.inj (Telos.Sexp.expr.inj heq)
    obtain ⟨h5, rfl⟩ := List.cons.inj h4
    obtain rfl := Telos.Sexp.atom.inj h5
    obtain rfl := eq_of_heq hread
    rw [hcanon, opTable_look, h1, ite_eq_right (by simp)]
    dsimp only
    refine yields_ite (fun h => absurd h (by simp)) fun _ => ?_
    refine hall.bind fun cs hcs => ?_
    split
    · rename_i d hd
      obtain rfl := resolve_one' hd
      unfold Telos.Frontend.Elab.opApp
      dsimp only
      refine yields_ite (fun _ => yields_fail) fun hsize => ?_
      refine (yields_indices h2).bind fun ms hms => ?_
      subst hms
      refine (yields_mkApp _ _).mono fun n hn => ?_
      refine build_shows (indexed_builds hg) h3 typed_index hcs ?_ hr
      rw [hn, TelosTuples.indexNode, ite_eq_left (by simpa using hsize)]
      rfl
    · exact yields_throw
  · rename_i heq _
    exact absurd (List.cons.inj (Telos.Sexp.expr.inj heq)).1 (by simp)
  · rename_i h _
    exact (h _ _ _ rfl HEq.rfl).elim

/-! ## Divisibility -/

/-- `(divisible n x)`, where Telos has read `n` as `d`. -/
def divides (d : Node) : List Node → Option Node
  | [c] => combine (.exact 2) .DIVISIBLE [d, c]
  | _ => none

theorem divides_typed {d : Node} {cs : List Node} {n : Node} (hn : divides d cs = some n) (h : Typed n) :
    ∀ c ∈ cs, Typed c := by
  unfold divides at hn
  split at hn <;> try contradiction
  have := typed_combine ⟨by simp, by simp, by simp⟩ hn h
  exact fun c hc => this c (List.mem_cons_of_mem _ hc)

/-- In a logic of reals Telos reads `n` as a real. Then the term has no type. -/
theorem right_divides (i : Int) (real : Bool) :
    Right (LogosTheories.unaryTerm (.divisible (.Numeral i)))
      (divides (if real then realNode (.const (.integer i)) else .const (.integer i))) := by
  intro cs Ts n T t _ h hT ht
  unfold divides at h
  split at h <;> try contradiction
  rename_i c
  obtain rfl := Option.some.inj ht
  rw [combine_plain (fun _ => rfl), combineWith, ite_eq_left (by rfl)] at h
  obtain rfl := Option.some.inj h
  cases real with
  | false =>
    refine ⟨(spine_eo rfl rfl).trans ?_, fun i hi => absurd hi (by simp)⟩
    simp only [Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, Node.toEo, Telos.Const.toEo]
    rfl
  | true =>
    rw [ite_eq_left rfl, realNode_integer, type_app ⟨by simp, by simp, by simp⟩] at hT
    obtain ⟨Us, h1, h2⟩ := Option.bind_eq_some_iff.mp hT
    obtain _ | ⟨h3, h4⟩ := mapM_types h1
    rw [Node.checkedType, Node.checkType.eq_def] at h3
    obtain rfl := Option.some.inj h3
    obtain _ | ⟨-, h5⟩ := h4
    cases h5
    contradiction

set_option maxRecDepth 4000 in
theorem look_divisible : look "divisible" = [⟨"divisible", 0, .exact 2, .kind .DIVISIBLE⟩] := by rfl

/-- What Telos reads for the numeral `i`. -/
theorem yields_index (hs : InScope E scope sc l bound) {i : String} {n : Nat} (hn : numeralValue i = some n) :
    Yields E (Telos.Frontend.Elab.atom E.commands l i)
      (· = if E.real then realNode (.const (.integer n)) else .const (.integer n)) := by
  have hc : (numeralValue i).isSome ∨ (SmtLib.literalValue i).isSome := .inl (by rw [hn]; rfl)
  obtain ⟨-, h1⟩ := constant_plain hc
  refine (yields_atom_none (by rw [h1, meanings_constant hs (TelosLiterals.numeral_ok hn)]; simp) h1
    (by rw [look_constant hc]; simp)).mono fun m hm => ?_
  rcases hm with hm | ⟨m', h2, rfl⟩
  · unfold opNode at hm
    rw [look_constant hc] at hm
    contradiction
  · rw [TelosLiterals.numeral_ok hn] at h2
    obtain rfl := Option.some.inj h2
    rfl

/-- `(divisible n x)`, which is how Telos reads `((_ divisible n) x)`. -/
theorem yields_divisible (hi : ∀ e ∈ meanings E l "divisible", e.isSort = true) {is : List String} {n : Int}
    {g : LogosTheories.Builder} {k : Nat} {r : Read} (hg : LogosTheories.Dialect.indexedBuilder "divisible" is = some g)
    (his : LogosTheories.numerals is = some [n]) (hr : build g rs k = some r) {t : Telos.Sexp}
    {read : Telos.Frontend.Elab.Scope → (t' : Telos.Sexp) → sizeOf t' < sizeOf (Telos.Sexp.expr (.atom "divisible" :: t :: xs)) →
      M Node}
    {expand : (upto' : Nat) → upto' < E.commands → Telos.Frontend.Elab.Scope → Telos.Sexp → M Node}
    (ht : ∀ h, Yields E (read l t h) (· = if E.real then realNode (.const (.integer n)) else .const (.integer n)))
    (hargs : List.Forall₂ (fun t r => ∀ ht, Yields E (read l t ht) (Shows · r)) xs rs)
    (hk : ∀ l t ht, Keeps (read l t ht) := by keeps) (hk' : ∀ u h l b, Keeps (expand u h l b) := by keeps) :
    Yields E (app E.commands l (.atom "divisible") (t :: xs) read expand) (Shows · r) := by
  have hc : canon "divisible" = "divisible" := canon_plain (by decide) (by decide)
  obtain rfl : g = LogosTheories.unaryTerm (.divisible (.Numeral n)) := by
    change LogosTheories.indexedTerm "divisible" is = some g at hg
    unfold LogosTheories.indexedTerm at hg
    rw [show symbolName "divisible" = some "divisible" by decide +kernel, his] at hg
    simp only [Option.bind_eq_bind, Option.bind_some] at hg
    split at hg <;> try contradiction
    exact (Option.some.inj hg).symm
  refine yields_operator (A := fun cs => List.Forall₂ (fun (c : Node) (P : Node → Prop) => P c) cs
      ((· = if E.real then realNode (.const (.integer n)) else .const (.integer n)) :: rs.map fun r c => Shows c r))
    (by rw [hc]; exact hi) (by rw [hc, look_divisible]; simp [isPlain]) (yields_readArgs ?_) ?_ hk hk'
  · exact .cons (fun _ => ht _) (List.forall₂_map_right_iff.mpr (hargs.imp fun t r h ht => h _))
  · intro cs m hcs hm
    obtain _ | @⟨d, _, cs, _, hd, hcs⟩ := hcs
    subst hd
    replace hcs := List.forall₂_map_right_iff.mp hcs
    rw [hc] at hm
    obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.mp hm
    rw [look_divisible] at h1
    obtain rfl := resolve_one' h1
    refine build_shows (indexed_builds hg) (right_divides n E.real) divides_typed hcs ?_ hr
    change combine (.exact 2) .DIVISIBLE _ = some m at h2
    generalize (if E.real then _ else _ : Node) = d at h2 ⊢
    unfold divides
    split
    · exact h2
    · rename_i hne
      rw [combine_plain (fun _ => rfl), combineWith] at h2
      split at h2 <;> try contradiction
      rename_i hl
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj hl)
      exact absurd rfl (hne c)

/-- Telos has no declaration of `divisible` with an index, and so reads `(divisible i x)` for `((_ divisible i) x)`. -/
theorem yields_reread {i : Telos.Sexp} {P : Node → Prop}
    {read : Telos.Frontend.Elab.Scope → (t : Telos.Sexp) → sizeOf t < sizeOf (Telos.Sexp.expr
      (.expr [.atom "_", .atom "divisible", i] :: xs)) → M Node}
    {expand : (upto' : Nat) → upto' < E.commands → Telos.Frontend.Elab.Scope → Telos.Sexp → M Node}
    (hr : ∀ ht, Yields E (read l (.expr (.atom "divisible" :: i :: xs)) ht) P) :
    Yields E (app E.commands l (.expr [.atom "_", .atom "divisible", i]) xs read expand) P := by
  unfold Telos.Frontend.Elab.app
  dsimp only
  split
  · contradiction
  · rename_i heq hread
    obtain ⟨-, h4⟩ := List.cons.inj (Telos.Sexp.expr.inj heq)
    obtain ⟨h5, rfl⟩ := List.cons.inj h4
    obtain rfl := Telos.Sexp.atom.inj h5
    obtain rfl := eq_of_heq hread
    rw [canon_plain (by decide) (by decide), opTable_look, look_divisible, ite_eq_right (by simp)]
    dsimp only
    exact yields_ite (fun _ => hr _) fun h => absurd (by simp) h
  · rename_i heq _
    exact absurd (List.cons.inj (Telos.Sexp.expr.inj heq)).1 (by simp)
  · rename_i h _
    exact (h _ _ _ rfl HEq.rfl).elim

end Noesis.TelosApplications
