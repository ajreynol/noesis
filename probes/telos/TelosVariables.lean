import TelosScopes

/-!
# Telos reads the right variables

A quantifier binds its variables one at a time for Noesis, and in a loop for Telos.
-/

namespace Noesis.TelosVariables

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
open TelosTables (Keeps)
open TelosApplications TelosConstants TelosQuantifiers TelosScopes

attribute [local instance] TelosTheories.style

variable {W : Whole} {E : Env W} {scope : SortScope} {sc : LogosTheories.Scope} {l : Telos.Frontend.Elab.Scope}
  {bound : Bound}

/-! ## The variables of a quantifier -/

theorem yields_forIn {α β : Type} {I : List α → β → Prop} : ∀ {xs : List α} {init : β}
    {f : α → β → M (ForInStep β)}, I xs init →
    (∀ a rest b, I (a :: rest) b → Yields E (f a b) (fun s => ∃ b', s = .yield b' ∧ I rest b')) →
    (hk : ∀ a b, Keeps (f a b) := by keeps) → Yields E (forIn xs init f) (I [])
  | [], init, f, h0, _, _ => by rw [List.forIn_nil]; exact yields_pure h0
  | x :: xs, init, f, h0, h, hk => by
    rw [List.forIn_cons]
    refine (h x xs init h0).bind fun s hs => ?_
    obtain ⟨b', rfl, hb⟩ := hs
    exact yields_forIn hb h hk

theorem close_append (vs ws : List (String × SmtType)) (t : SmtTerm) :
    close (vs ++ ws) t = close vs (close ws t) := by
  unfold close
  rw [List.foldr_append]

theorem yields_name (a : String) : Yields E (Telos.Frontend.Elab.symbol a) (· = a) := by
  unfold Telos.Frontend.Elab.symbol
  exact yields_ite (fun _ => yields_fail) fun _ => yields_pure rfl

/-- Telos reads a sort for a variable that it keeps. -/
theorem yields_varSort (hs : SortsAgree W (sortOf E) scope) (hl : Terms l) {y : Sexp} {s s' : SortExpr} {T' : SmtType}
    {name : String} (hc : clear y = true) (hok : okSort y = true) (h1 : SmtLib.Syntax.sort y = some s)
    (h2 : Expands scope s s') (h3 : LogosTheories.readSort s' = some T') :
    Yields E (Telos.Frontend.Elab.readSort E.commands l (conv y)) (fun T =>
      Cached W scope (name, sexpText (conv y)) (.boundVar name T)) := by
  unfold Telos.Frontend.Elab.readSort
  let ι := { p : SortScope × Sexp × SortExpr × SortExpr × SmtType // Later W scope p.1 ∧ clear p.2.1 = true ∧
    okSort p.2.1 = true ∧ sexpText (conv y) = sexpText (conv p.2.1) ∧ SmtLib.Syntax.sort p.2.1 = some p.2.2.1 ∧
      Expands p.1 p.2.2.1 p.2.2.2.1 ∧ LogosTheories.readSort p.2.2.2.1 = some p.2.2.2.2 }
  refine (yields_all (ι := ι) (P := fun i T => T.asTy = i.1.2.2.2.2)
    ((yields_readSort hs hl y h1 h2 h3 hok).mono fun _ _ => trivial) fun ⟨⟨s1, x, s2, s3, T⟩, h4, h5, h6, h7, h8, h9, h10⟩ => ?_).mono
      fun T hT => ⟨T, rfl, fun s1 h4 x s2 s3 T h5 h6 h7 h8 h9 h10 => hT ⟨⟨s1, x, s2, s3, T⟩, h4, h5, h6, h7, h8, h9, h10⟩⟩
  have := yields_readSort (nest := Telos.Frontend.Elab.maxNesting) (hs.later h4) hl x h8 h9 h10 h6
  rwa [← clear_inj hc h5 h7] at this

/-- What is known in the loop over the variables: `rest` are those that remain. -/
structure Loop (E : Env W) (scope : SortScope) (body : LogosTheories.Scope → Option Read) (bound' : Bound)
    (r : Read) (rest : List Telos.Sexp) (st : Telos.Frontend.Elab.Scope × Array Node) : Prop where
  parts : ∃ (vs : List Sexp) (vars vars' : List SortedVar) (sc : LogosTheories.Scope) (bound : Bound)
    (done : List (String × TypeNode)) (r' : Read), rest = vs.map conv ∧ Inside E scope sc st.1 bound ∧
      st.2 = (done.map fun v => Node.boundVar v.1 v.2).toArray ∧ vs.mapM SmtLib.Syntax.sortedVar = some vars ∧
      ExpandsVars scope vars vars' ∧ okVars bound vs = some bound' ∧
      LogosTheories.readQuantifier body sc vars' = some r' ∧
      r.term = close (done.map fun v => (v.1, v.2.asTy)) r'.term ∧ (done = [] → r = r') ∧
        (done ≠ [] → r.sort = .Bool)

/-- What Telos reads for the body of a quantifier. -/
def Bodied (univ : Bool) (r1 : Read) (n : Node) : Prop := ∃ rb : Read, Shows n rb ∧ rb.sort = .Bool ∧ r1 = rb.notIf univ

/-- The terms that Telos reads in the annotations of a quantifier. -/
def asked : List Telos.Sexp → List Telos.Sexp
  | .atom ":pattern" :: .expr ts :: as => ts ++ asked as
  | .atom ":no-pattern" :: t :: as => t :: asked as
  | _ :: _ :: as => asked as
  | _ => []

theorem yields_annotation (as : List Telos.Sexp) (read : (u : Telos.Sexp) → sizeOf u < sizeOf as → M Node)
    (h : ∀ u ∈ asked as, ∀ hz, Yields E (read u hz) fun _ => True) (hk : ∀ u hz, Keeps (read u hz) := by keeps) :
    Yields E (Telos.Frontend.Elab.annotation as read) fun _ => True := by
  unfold Telos.Frontend.Elab.annotation
  split
  · exact yields_pure trivial
  · exact yields_annotation _ _ fun u hu hz => h u (by simpa [asked] using hu) _
  · refine (yields_mapM (R := fun _ _ => True) fun x _ => h x.1 (by simp [asked, x.2]) _).bind fun ts _ => ?_
    refine (yields_mkApp _ _).bind fun p _ => ?_
    exact (yields_annotation _ _ fun u hu hz => h u (by simp [asked, hu]) _).bind fun ps _ => yields_pure trivial
  · refine (h _ (by simp [asked]) _).bind fun t _ => (yields_mkApp _ _).bind fun p _ => ?_
    exact (yields_annotation _ _ fun u hu hz => h u (by simp [asked, hu]) _).bind fun ps _ => yields_pure trivial
  · refine (yields_intern _).bind fun a _ => (yields_intern _).bind fun b _ => (yields_mkApp _ _).bind fun p _ => ?_
    exact (yields_annotation _ _ fun u hu hz => h u (by simp [asked, hu]) _).bind fun ps _ => yields_pure trivial
  · exact yields_annotation _ _ fun u hu hz => h u (by simp [asked, hu]) _
  · exact yields_annotation _ _ fun u hu hz => h u (by simp [asked, hu]) _
  · exact yields_annotation _ _ fun u hu hz => h u (by simp [asked, hu]) _
  · exact yields_throw
termination_by as.length

/-- They are the terms that Noesis reads there, and are covered. -/
theorem asked_noted {bound : Bound} : ∀ {as : List Sexp}, okNotes bound as = true → ∀ u ∈ asked (as.map conv),
    ∃ p ∈ noted as, u = conv p ∧ okTerm bound p = true ∧ sizeOf p < sizeOf as
  | [], _, u, hu => by simp [asked] at hu
  | [_], h, u, hu => by simp [okNotes] at h
  | a :: v :: as, h, u, hu => by
    unfold okNotes at h
    split at h
    · contradiction
    · rename_i k ps as' heq
      obtain ⟨rfl, h1⟩ := List.cons.inj heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj h1
      rw [Bool.and_eq_true] at h
      have ih := asked_noted h.2 u
      have h2 := h.1
      rw [List.map_cons, List.map_cons, conv] at hu
      split at h2
      · subst_vars
        rw [Bool.and_eq_true] at h2
        rw [unquote_plain (by decide), same_eq h2.1, asked, List.mem_append] at hu
        rw [noted]
        rcases hu with hu | hu
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
          have := List.sizeOf_lt_of_mem hp
          exact ⟨p, by simp [hp], rfl, okTerms_mem h2.2 p hp, by simp only [List.cons.sizeOf_spec, Sexp.expr.sizeOf_spec]; omega⟩
        · obtain ⟨p, hp, h3, h4, h5⟩ := ih hu
          exact ⟨p, by simp [hp], h3, h4, by simp only [List.cons.sizeOf_spec]; omega⟩
      · rw [Bool.and_eq_true, beq_iff_eq] at h2
        obtain ⟨rfl, h2⟩ := h2
        rw [unquote_plain (by decide), asked, List.mem_cons] at hu
        rw [noted]
        rcases hu with rfl | hu
        · exact ⟨_, by simp, rfl, h2, by simp only [List.cons.sizeOf_spec]; omega⟩
        · obtain ⟨p, hp, h3, h4, h5⟩ := ih hu
          exact ⟨p, by simp [hp], h3, h4, by simp only [List.cons.sizeOf_spec]; omega⟩
    · rename_i k b as' heq
      obtain ⟨rfl, h1⟩ := List.cons.inj heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj h1
      rw [Bool.and_eq_true] at h
      have ih := asked_noted h.2 u
      have h2 := h.1
      rw [List.map_cons, List.map_cons, conv] at hu
      split at h2
      · subst_vars
        rw [unquote_plain (by decide), asked, List.mem_cons] at hu
        rw [noted]
        rcases hu with rfl | hu
        · exact ⟨_, by simp, rfl, h2, by simp only [List.cons.sizeOf_spec]; omega⟩
        · obtain ⟨p, hp, h3, h4, h5⟩ := ih hu
          exact ⟨p, by simp [hp], h3, h4, by simp only [List.cons.sizeOf_spec]; omega⟩
      · simp only [List.contains_eq_mem, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
          List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
        obtain ⟨h2, h6, h7⟩ := h2
        have hn : noted (.atom k :: .atom b :: as) = noted as := by
          rcases h2 with rfl | rfl | rfl <;> (rw [noted, noted] <;> simp [h6, h7])
        rw [show conv (.atom b) = .atom (unquote b) by rw [conv]] at hu
        rw [hn]
        have hu : u ∈ asked (as.map conv) := by
          rcases h2 with rfl | rfl | rfl <;> rw [unquote_plain (by decide), asked] at hu <;> first | exact hu | simp
        obtain ⟨p, hp, h3, h4, h5⟩ := ih hu
        exact ⟨p, hp, h3, h4, by simp only [List.cons.sizeOf_spec]; omega⟩
    · contradiction

/-- **Telos reads a quantifier as Noesis does**, if it reads the body so. -/
theorem yields_quant {univ : Bool} {vs : List Telos.Sexp} {b : Telos.Sexp}
    {body : LogosTheories.Scope → Option Read} {bound' : Bound} {r : Read}
    {read : Telos.Frontend.Elab.Scope → (t : Telos.Sexp) → sizeOf t ≤ sizeOf b → M Node}
    (hs : SortsAgree W (sortOf E) scope) (hl : Terms l) (h : Loop E scope body bound' r vs (l, #[]))
    (hbody : (∀ t ts, b ≠ .expr (.atom "!" :: t :: ts)) → ∀ sc' l' r1, Inside E scope sc' l' bound' → body sc' = some r1 →
      ∀ hz, Yields E (read l' b hz) (Bodied univ r1))
    (hnotes : ∀ t ts, b = .expr (.atom "!" :: t :: ts) → ∀ sc' l' r1, Inside E scope sc' l' bound' → body sc' = some r1 →
      (∀ hz, Yields E (read l' t hz) (Bodied univ r1)) ∧ ∀ hz : ∀ u, sizeOf u < sizeOf ts → sizeOf u ≤ sizeOf b,
        Yields E (Telos.Frontend.Elab.annotation ts fun u hu => read l' u (hz u hu)) fun _ => True)
    (hk : ∀ l t ht, Keeps (read l t ht) := by keeps) :
    Yields E (Telos.Frontend.Elab.quant E.commands l (if univ then .FORALL else .EXISTS) vs b read)
      (Shows · (r.notIf univ)) := by
  unfold Telos.Frontend.Elab.quant
  dsimp only
  refine (yields_forIn (I := Loop E scope body bound' r) h ?_).bind fun st hst => ?_
  · rintro v rest ⟨l', bvs⟩ ⟨vs, vars, vars', sc, bound, done, r', h1, h2, h3, h4, h5, h6, h7, h8, h8', h9⟩
    cases vs with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h1
      obtain ⟨a, s, rfl⟩ : ∃ a s, w = .expr [.atom a, s] := by
        unfold okVars at h6
        split at h6
        · contradiction
        · rename_i heq
          exact ⟨_, _, (List.cons.inj heq).1⟩
        · contradiction
      rw [okVars] at h6
      split at h6 <;> try contradiction
      rename_i x hx
      split at h6 <;> try contradiction
      rename_i hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hok
      obtain ⟨x', hx', ha, hlit, hlook, hwords⟩ := okBind_ok hb1
      obtain rfl := Option.some.inj (hx.symm.trans hx')
      -- What Noesis reads.
      simp only [List.mapM_cons, SmtLib.Syntax.sortedVar, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h4
      obtain ⟨_, ⟨a', h10, s1, h11, rfl⟩, vars1, h12, rfl⟩ := h4
      obtain ⟨rfl, -⟩ := symbol_ok h10
      obtain _ | @⟨_, ⟨a', s'⟩, _, vars1', ⟨h13, h14⟩, h15⟩ := h5
      obtain rfl : a' = _ := h13.symm
      simp only [LogosTheories.readQuantifier, Option.bind_eq_bind, Option.bind_eq_some_iff] at h7
      obtain ⟨T', h16, _, h17, ⟨v, sc'⟩, h18, r1, h19, h20⟩ := h7
      obtain rfl := Option.some.inj (hx.symm.trans h17)
      have hu : ["and", "or", "+", "*"].contains (unquote a') = false := by
        rw [Bool.eq_false_iff]
        intro hc
        apply hwords
        rw [← ha.canon]
        simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
        rcases hc with hc | hc | hc | hc <;> rw [hc, canon_plain (by decide) (by decide)] <;> simp
      have hread := yields_varSort (name := x) hs hl hb4 hb3 h11 h14 (sort_read h16)
      have hthis : ∀ {n : Node}, Cached W scope (x, sexpText (conv s)) n → ∃ T, n = .boundVar x T ∧ T.asTy = T' := by
        rintro n ⟨T, h21, h22⟩
        exact ⟨T, h21, h22 scope (.refl _) s s1 s' T' hb4 hb3 rfl h11 h14 (sort_read h16)⟩
      rw [conv_expr hu, List.map_cons, List.map_nil]
      dsimp only
      refine (yields_name _).bind fun z hz => ?_
      subst hz
      rw [ha.var, ha.canon]
      refine Yields.bind (P := fun s0 => ∀ (k : String × String × Nat) (n : Node), s0.bvars[k]? = some n → E.bvars k n)
        (yields_get fun s0 h0 => h0.bvars) fun s0 h0 => ?_
      -- The rest of the step, for the variable found or made.
      have hrep : ∀ T, ∀ ns ∈ [l'.args, l'.lets], (l'.binders.contains ⟨.boundVar x T⟩ &&
          Telos.Frontend.Elab.occursFree (.boundVar x T) ns) = false := by
        intro T ns hns
        cases hg : bound.again with
        | true =>
          obtain ⟨h21, h22, -⟩ : l'.args = [] ∧ l'.lets = [] ∧ sc.replaced = [] := h2.again hg
          obtain rfl : ns = [] := by simpa [h21, h22] using hns
          exact Bool.and_false _
        | false =>
          rw [Bool.and_eq_false_iff]
          refine .inl (Bool.eq_false_iff.mpr fun hc => ?_)
          obtain ⟨y, hy, U, he⟩ := h2.binders _ hc
          obtain ⟨rfl, -⟩ := Node.boundVar.inj (Telos.Key.mk.inj he)
          exact (allows_closed hg _).mp hb2 hy
      have hnext : ∀ T, T.asTy = T' → Loop E scope body bound' r (ws.map conv)
          ({ l'.insert (key x) (.term (.boundVar x T)) with binders := l'.binders.insert ⟨.boundVar x T⟩ },
            bvs.push (.boundVar x T)) := by
        rintro T rfl
        obtain ⟨rfl, h21⟩ := h2.bind ha hlit hlook hwords hb2 h18
        obtain rfl := Option.some.inj h20
        exact ⟨ws, vars1, vars1', sc', bound.bind x, done ++ [(x, T)], r1, rfl, h21, by
          rw [List.map_append]
          change bvs = _ at h3
          simp [h3], h12, h15, h6, h19, by
          rw [h8, List.map_append, close_append]; rfl, by simp, fun _ => by
            by_cases hd : done = []
            · rw [h8' hd]
            · exact h9 hd⟩
      split
      · rename_i bv hbv
        refine (yields_pure (P := (· = bv)) rfl).bind fun bv' hbv' => ?_
        subst hbv'
        obtain ⟨T, rfl, hT⟩ := hthis ((h2.cached _ _ _).mp (h0 _ _ hbv))
        simp only [hrep _ _ (by simp : l'.args ∈ [l'.args, l'.lets]), hrep _ _ (by simp : l'.lets ∈ [l'.args, l'.lets]),
          Bool.not_false, Bool.and_true, Bool.false_or, Bool.false_eq_true, ite_false]
        refine (yields_pure (P := (· = Node.boundVar x T)) rfl).bind fun bv' hbv' => ?_
        subst hbv'
        exact yields_pure ⟨_, rfl, hnext T hT⟩
      · refine hread.bind fun T hT => ?_
        refine (yields_intern _).bind fun bv hbv => ?_
        subst hbv
        refine (yields_modifyGet (P := fun m => ∀ (k : String × String × Nat) (n : Node), m[k]? = some n → E.bvars k n)
          fun s1 h21 => ⟨⟨h21.globals, h21.commands, h21.real, h21.input, h21.sorts, h21.interned, by simp, h21.expansions⟩, h21.bvars⟩).bind
            fun m hm => ?_
        refine Yields.bind (P := fun _ => True) (yields_modify (fun s1 h21 => ⟨h21.globals, h21.commands, h21.real,
          h21.input, h21.sorts, h21.interned, fun k n hk => ?_, h21.expansions⟩) trivial) fun _ _ => ?_
        · dsimp only at hk
          rw [Std.HashMap.getElem?_insert] at hk
          split at hk
          · rename_i he
            obtain rfl := eq_of_beq he
            obtain rfl := Option.some.inj hk
            exact (h2.cached _ _ _).mpr hT
          · exact hm k n hk
        obtain ⟨T1, h21, hT1⟩ := hthis hT
        obtain ⟨-, rfl⟩ := Node.boundVar.inj h21
        refine (yields_pure (P := (· = Node.boundVar x T)) rfl).bind fun bv' hbv' => ?_
        subst hbv'
        simp only [hrep _ _ (by simp : l'.args ∈ [l'.args, l'.lets]), hrep _ _ (by simp : l'.lets ∈ [l'.args, l'.lets]),
          Bool.not_false, Bool.and_true, Bool.false_or, Bool.false_eq_true, ite_false]
        refine (yields_pure (P := (· = Node.boundVar x T)) rfl).bind fun bv' hbv' => ?_
        subst hbv'
        exact yields_pure ⟨_, rfl, hnext T hT1⟩
  · obtain ⟨vs1, vars, vars', sc, bound, done, r1, h1, h2, h3, h4, h5, h6, h7, h8, h8', h9⟩ := hst
    obtain rfl : vs1 = [] := by simpa using h1.symm
    obtain rfl := Option.some.inj h4
    cases h5
    obtain rfl := Option.some.inj h6
    refine Yields.bind (P := fun _ => True) (yields_modifyGet (fun s hs => ⟨⟨hs.globals, hs.commands, hs.real, hs.input,
      hs.sorts, hs.interned, hs.bvars, hs.expansions⟩, trivial⟩)) fun q _ => ?_
    refine (yields_mkApp _ _).bind fun bvl hbvl => ?_
    replace hbvl : bvl = binder done := by rw [hbvl, h3]; rfl
    subst hbvl
    refine yields_before.bind fun _ _ => ?_
    have h10 : Inside E scope sc { st.1 with quantifier := q } bound := h2.congr rfl rfl fun _ => ⟨rfl, rfl⟩
    -- The node, with the patterns or without.
    have node : ∀ {n : Node} {ps : List Node}, ps.length ≤ 1 → Bodied univ r1 n → ∀ m : Node,
        m = castNode (.kind (if univ then .FORALL else .EXISTS)) (binder done :: n :: ps).toArray → Shows m (r.notIf univ) := by
      rintro n ps hp ⟨rb, h11, h12, rfl⟩ m hm
      have : m = .app (.kind (if univ then .FORALL else .EXISTS)) (binder done :: n :: ps).toArray := by
        rw [hm]; cases univ <;> rfl
      rw [this]
      refine quantifier_shows hp h11 ?_ ?_
      · have hsort : r.sort = .Bool := by
          by_cases hd : done = []
          · rw [h8' hd]; cases univ <;> exact h12
          · exact h9 hd
        cases univ <;> exact hsort
      · cases univ <;> simp only [LogosTheories.Read.notIf, h8, Bool.false_eq_true, ite_true, ite_false]
    split
    · obtain ⟨h11, h12⟩ := hnotes _ _ rfl _ _ _ h10 h7
      refine (h11 _).bind fun n hn => (h12 _).bind fun ps _ => ?_
      split
      · exact (yields_mkApp _ _).mono fun m hm => node (ps := []) (by simp) hn m hm
      · refine (yields_mkApp _ _).bind fun p _ => ?_
        exact (yields_mkApp _ _).mono fun m hm => node (ps := [p]) (by simp) hn m hm
    · rename_i hne
      exact (hbody (fun t ts h => hne t ts (h ▸ read) h (by subst h; rfl)) _ _ _ h10 h7 _).bind fun n hn => (yields_mkApp _ _).mono fun m hm => node (ps := []) (by simp) hn m hm

end Noesis.TelosVariables
