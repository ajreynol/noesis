import TelosScopes
import TelosTesters

/-!
# Constructors with their sorts

`(as c S)` is the constructor `c` of the datatype `S`, or of the instance `S` of one with parameters. Telos looks
for it among what `c` is declared as, and compares the sorts. Noesis finds it under the name of `S`.
-/

namespace Noesis.TelosAscriptions

set_option autoImplicit false

open Smtm SmtEval
open SmtLib (symbolName ascribedName declaredQualified)
open SmtLib.Syntax (SortScope SortExpr)
open ReaderSyntax
open LogosTheories (Read Item)
open Telos (Node Op Kind TypeNode)
open Telos.Frontend
open Telos.Frontend.Elab (M Entry canon readArgs app)
open TelosState TelosNodes TelosFunctions TelosNames TelosAtoms TelosApplications
open TelosTables (Keeps)

attribute [local instance] TelosTheories.style

variable {W : Whole} {E : Env W} {scope : SortScope} {sc : LogosTheories.Scope} {l : Telos.Frontend.Elab.Scope} {bound : List String}

/-- A declared constructor is not hidden by a local name. -/
theorem meanings_global (hl : Terms l) {k : String} {e : Entry} (h : meanings E l k = [e]) (he : isPart e = true) :
    entries E.globals E.commands k = [e] := by
  unfold meanings at h
  split at h
  · rename_i h1
    obtain ⟨n, rfl⟩ := hl _ _ h1
    obtain rfl := (List.cons.inj h).1
    contradiction
  · exact h

/-- A datatype that a text names is a sort that Logos has. -/
theorem datatype_readable (hs : InScope E scope sc l bound) {y : Sexp} {s : SortExpr} {x : String}
    {block : List (String × List (List SortExpr))} (hy : SmtLib.Syntax.sort y = some s) (hok : okSort y = true)
    (he : Expands scope s (.datatype x block)) : ∃ T, LogosTheories.readSort (.datatype x block) = some T := by
  rcases he with he | ⟨-, rfl⟩
  swap
  · rcases sort_form hy with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  -- What a name in the sort stands for.
  have instances : ∀ {z : String}, Name z → ∀ {mine args}, scope.lookup z = some (.instances mine) →
      (mine.find? (·.args = args)).map (·.sort) = some (.datatype x block) →
        ∃ T, LogosTheories.readSort (.datatype x block) = some T := by
    intro z hz mine args hl h
    have := hs.sorts.sorts z hz
    rw [hl] at this
    obtain ⟨⟨is, hw, rfl⟩, -⟩ := this
    obtain ⟨i, hi, -, -, h1⟩ := find_instance h
    exact h1 ▸ ((W.fits is hw).reads i hi).2
  unfold SmtLib.Syntax.sort at hy
  split at hy
  · rename_i a
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨rfl, -⟩ := symbol_ok ha
    simp only [SortExpr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨z, hz, h⟩ := he
    cases hl : scope.lookup z with
    | none => rw [hl] at h; cases h
    | some d =>
      rw [hl] at h
      cases d with
      | declared => cases h
      | defined ps b =>
        dsimp only at h
        split at h <;> try contradiction
        rename_i hp
        obtain rfl := hp
        obtain rfl := Option.some.inj h
        exact hs.readable z _ hl
      | instances mine =>
        refine instances ?_ hl h
        rw [okSort, Bool.or_eq_true, beq_iff_eq] at hok
        rcases hok with rfl | hok
        · obtain rfl := symbolName_name (by decide) hz
          rw [hs.sorts.bool.1] at hl
          contradiction
        · exact (okName_ok hok hz).name
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hy
    obtain ⟨_, -, _, -, rfl⟩ := hy
    cases he
  · rename_i f a as _
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hy
    obtain ⟨f', hf, ss, hss, rfl⟩ := hy
    obtain ⟨rfl, hsome⟩ := symbol_ok hf
    simp only [SortExpr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨z, hz, ss', hss', h⟩ := he
    have hname : Name z := by
      rw [okSort, Bool.or_eq_true, beq_iff_eq] at hok
      rcases hok with rfl | hok
      · have : symbolName "_" = none := by decide +kernel
        rw [this] at hz
        contradiction
      · simp only [Bool.and_eq_true] at hok
        exact (okName_ok hok.1.1.1.1 hz).name
    cases hl : scope.lookup z with
    | none =>
      rw [hl] at h
      have h := Option.some.inj h
      unfold SortExpr.apply at h
      split at h <;> try contradiction
      split at h <;> contradiction
    | some d =>
      rw [hl] at h
      cases d with
      | declared => cases h
      | defined ps b =>
        have := hs.sorts.sorts z hname
        rw [hl] at this
        cases ps with
        | nil =>
          -- A sort without parameters takes no sorts.
          dsimp only at h
          split at h <;> try contradiction
          rename_i hlen
          obtain rfl := List.length_eq_zero_iff.mp hlen.symm
          simp only [SmtLib.Syntax.sorts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hss
          obtain ⟨_, -, _, -, rfl⟩ := hss
          simp [SortExpr.expandAll, Option.bind_eq_some_iff] at hss'
        | cons => exact this.elim
      | instances mine => exact instances hname hl h
  · contradiction

variable {e : Entry} {c x : String} {y : Sexp} {s s' : SortExpr}

/-- What Telos finds for `(as c S)`. -/
theorem yields_ascribeCons (hs : InScope E scope sc l bound) (hc : NameOk c x) (he : meanings E l (key x) = [e])
    (hy : SmtLib.Syntax.sort y = some s) (hok : okSort y = true) (hx : Expands scope s s') {T' : SmtType}
    (hr : LogosTheories.readSort s' = some T') {Q : Node → Prop}
    (h : ∀ T : TypeNode, T.asTy = T' → match e with
      | .cons T1 _ op => T1 = T → Q op
      | .pcons _ _ j => Yields E (Telos.Frontend.Elab.instOp T j none) Q
      | _ => True) :
    Yields E (Telos.Frontend.Elab.ascribeCons E.commands l (unquote c) (conv y)) Q := by
  unfold Telos.Frontend.Elab.ascribeCons
  refine (yields_lookup _).bind fun es hes => ?_
  rw [hc.canon, he] at hes
  subst hes
  have hread : Yields E (Telos.Frontend.Elab.readSort E.commands l (conv y)) fun T => T.asTy = T' :=
    yields_readSort hs.sorts hs.terms y hy hx hr hok
  refine hread.bind fun T hT => ?_
  have h := h T hT
  simp only [List.forIn_cons, List.forIn_nil]
  refine Yields.bind (P := fun p : Option Node × Unit => ∀ n, p.1 = some n → Q n) ?_ fun p hp => ?_
  · refine Yields.bind (P := fun p : ForInStep (Option Node × Unit) => match p with
      | .done p | .yield p => ∀ n, p.1 = some n → Q n) ?_ fun p hp => ?_
    · split
      · refine yields_ite (fun h1 => ?_) fun _ => yields_pure (by simp)
        exact yields_pure (by rintro n hn; exact Option.some.inj hn ▸ h (eq_of_beq h1))
      · refine (yields_get (P := fun _ => True) fun _ _ => trivial).bind fun st _ => ?_
        split
        · refine yields_ite (fun _ => ?_) fun _ => yields_pure (by simp)
          exact Yields.bind h fun n hn => yields_pure (by rintro m hm; exact Option.some.inj hm ▸ hn)
        · exact yields_pure (by simp)
      · exact yields_pure (by simp)
    · cases p <;> exact yields_pure hp
  · split
    · exact yields_pure (hp _ ‹_›)
    · exact yields_throw

/-- Telos has only constructors for this. -/
theorem yields_other (hs : InScope E scope sc l bound) (hc : NameOk c x) (he : meanings E l (key x) = [e])
    (hy : SmtLib.Syntax.sort y = some s) (hok : okSort y = true) (hx : Expands scope s s') {T' : SmtType}
    (hr : LogosTheories.readSort s' = some T') (h : (∃ n, e = .term n) ∨ isSelector e = true ∨ ∃ u ps re b, e = .macro u ps re b)
    (Q : Node → Prop) : Yields E (Telos.Frontend.Elab.ascribeCons E.commands l (unquote c) (conv y)) Q :=
  yields_ascribeCons hs hc he hy hok hx hr fun T _ => by
    rcases h with ⟨n, rfl⟩ | h | ⟨u, ps, re, b, rfl⟩
    · trivial
    · cases e <;> first | contradiction | trivial
    · trivial

/-- **Telos finds the constructor that Noesis finds.** -/
theorem yields_constructor (hs : InScope E scope sc l bound) (hsym : symbolName c = some x) (hc : NameOk c x)
    (hy : SmtLib.Syntax.sort y = some s) (hok : okSort y = true) (hx : Expands scope s s') {v : Option Read} {n : Nat}
    {f : List LogosTheories.Variable → List Read → Option Read} (hl : sc.items.lookup x = some (.constructor v n f)) {i : Item}
    (hi : (declaredQualified c s').bind (sc.items.lookup ·) = some i) :
    Yields E (Telos.Frontend.Elab.ascribeCons E.commands l (unquote c) (conv y)) (Constructs · i) := by
  obtain ⟨w, h1, h2⟩ := Option.bind_eq_some_iff.mp hi
  cases s' with
  | datatype z block =>
    simp only [declaredQualified, hsym, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h1
    obtain rfl := h1
    obtain ⟨T, hT⟩ := datatype_readable hs hy hok hx
    have h3 := hs.items x hc.name
    rw [hl] at h3
    obtain ⟨e, h4, h5, -⟩ := h3
    obtain ⟨e', h6, h7⟩ := hs.ascribed x hc.name z i h2
    obtain rfl : e' = e := by
      rw [meanings_global hs.terms h4 h5] at h6
      exact (List.cons.inj h6).1.symm
    refine yields_ascribeCons hs hc h4 hy hok hx hT fun T1 hT1 => ?_
    have h8 := h7 E T1 block (hT1 ▸ hT)
    cases e' <;> exact h8
  | _ => simp [declaredQualified] at h1

/-- A name that is not a constructor is a term, and then the sort only has to be the right one, or it is applied. -/
theorem no_constructor (hs : InScope E scope sc l bound) (hc : NameOk c x) {i : Item} (hl : sc.items.lookup x = some i)
    (h : ∀ v n f, i ≠ .constructor v n f) : ∃ e, meanings E l (key x) = [e] ∧
      ((∃ n, e = .term n) ∨ isSelector e = true ∨ ∃ u ps re b, e = .macro u ps re b) ∧
        ∀ n, e = .term n → ∀ r, i.applyTo sc.binders [] = some r → Shows n r := by
  have h1 := hs.items x hc.name
  rw [hl] at h1
  cases i with
  | value r' =>
    obtain ⟨n, h2, -, h3⟩ := h1
    refine ⟨_, h2, .inl ⟨n, rfl⟩, fun m hm r hr => ?_⟩
    obtain rfl := Entry.term.inj hm
    obtain rfl := Option.some.inj hr
    exact h3
  | term r' =>
    obtain ⟨n, h2, h3⟩ := h1
    refine ⟨_, h2, .inl ⟨n, rfl⟩, fun m hm r hr => ?_⟩
    obtain rfl := Entry.term.inj hm
    obtain rfl := Option.some.inj hr
    exact h3
  | function n f =>
    rcases h1 with ⟨e, h2, h3, -⟩ | ⟨u, ps, re, b, h2⟩
    · exact ⟨e, h2, .inr (.inl h3), fun n hn => by subst hn; contradiction⟩
    · exact ⟨_, h2, .inr (.inr ⟨u, ps, re, b, rfl⟩), fun n hn => by contradiction⟩
  | constructor v n f => exact absurd rfl (h v n f)

/-- What `(as c S)` means for Noesis, for a name in scope. -/
theorem read_qualified {rs : List Read} {es : List SmtLib.Syntax.Expr} {r : Read} (hsym : symbolName c = some x) (hw : x ∉ TelosScopes.empties)
    (hrs : LogosTheories.readAll sc es = some rs) (hr : LogosTheories.read sc (.qualified c s' es) = some r) : ∃ i, sc.items.lookup x = some i ∧
      ((∃ v n f j, i = .constructor v n f ∧ (declaredQualified c s').bind (sc.items.lookup ·) = some j ∧ j.applyTo sc.binders rs = some r) ∨
        (∀ v n f, i ≠ .constructor v n f) ∧ i.applyTo sc.binders rs = some r ∧ LogosTheories.sort s' = some r.sort) := by
  simp only [LogosTheories.read, hrs, hsym, Option.bind_eq_bind, Option.bind_some] at hr
  cases hl : sc.items.lookup x with
  | none =>
    rw [hl] at hr
    simp only [Option.bind_eq_some_iff] at hr
    obtain ⟨T, -, g, hg, -⟩ := hr
    change LogosTheories.qualifiedTerm c T = some g at hg
    simp only [LogosTheories.qualifiedTerm, hsym, Option.bind_eq_bind, Option.bind_some] at hg
    split at hg <;> contradiction
  | some i =>
    rw [hl] at hr
    refine ⟨i, rfl, ?_⟩
    cases i with
    | constructor v n f =>
      simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨j, h1, h2⟩ := hr
      exact .inl ⟨v, n, f, j, rfl, Option.bind_eq_some_iff.mpr h1, h2⟩
    | _ =>
      simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨r', h1, h2⟩ := hr
      split at h2 <;> try contradiction
      obtain rfl := Option.some.inj h2
      exact .inr ⟨by simp, h1, ‹_›⟩

/-- `(as c S)` -/
theorem yields_ascribe (hs : InScope E scope sc l bound) (hsym : symbolName c = some x) (hc : NameOk c x) (hw : x ∉ TelosScopes.empties)
    (hy : SmtLib.Syntax.sort y = some s) (hok : okSort y = true) (hx : Expands scope s s') {r : Read}
    (hr : LogosTheories.read sc (.qualified c s' []) = some r) :
    Yields E (Telos.Frontend.Elab.ascribe E.commands l (unquote c) (conv y)) (Shows · r) := by
  -- It is enough to know what Telos has for the name.
  have key : ∀ {e : Entry} {T' : SmtType}, meanings E l (key x) = [e] → LogosTheories.readSort s' = some T' →
      (∀ n, e = .term n → Shows n r) →
        Yields E (Telos.Frontend.Elab.ascribeCons E.commands l (unquote c) (conv y)) (fun op => Shows (.app (.node .APPLY_CONSTRUCTOR op) #[]) r) →
          Yields E (Telos.Frontend.Elab.ascribe E.commands l (unquote c) (conv y)) (Shows · r) := by
    intro e T' he hT h1 h2
    unfold Telos.Frontend.Elab.ascribe
    refine (yields_lookup _).bind fun es hes => ?_
    rw [hc.canon, he] at hes
    subst hes
    refine yields_ite (fun _ => ?_) fun h => absurd rfl h
    have hread : Yields E (Telos.Frontend.Elab.readSort E.commands l (conv y)) fun T => T.asTy = T' :=
      yields_readSort hs.sorts hs.terms y hy hx hT hok
    refine hread.bind fun T _ => ?_
    simp only [List.forIn_cons, List.forIn_nil]
    refine Yields.bind (P := fun p : Option Node × Unit => ∀ n, p.1 = some n → Shows n r) ?_ fun p hp => ?_
    · refine Yields.bind (P := fun p : ForInStep (Option Node × Unit) => match p with
        | .done p | .yield p => ∀ n, p.1 = some n → Shows n r) ?_ fun p hp => ?_
      · split
        · refine yields_ite (fun _ => ?_) fun _ => yields_pure (by simp)
          exact yields_pure (by rintro n hn; exact Option.some.inj hn ▸ h1 _ rfl)
        · exact yields_pure (by simp)
      · cases p <;> exact yields_pure hp
    · split
      · exact yields_pure (hp _ ‹_›)
      · refine h2.bind fun op hop => ?_
        exact (yields_mkApp _ _).mono fun _ hm => hm ▸ hop
  obtain ⟨i, hl, ⟨v, n, f, j, rfl, h1, h2⟩ | ⟨h1, h2, h3⟩⟩ := read_qualified hsym hw rfl hr
  · have h3 := yields_constructor hs hsym hc hy hok hx hl h1
    have h4 := hs.items x hc.name
    rw [hl] at h4
    obtain ⟨e, h4, h5, -⟩ := h4
    obtain ⟨T, hT⟩ : ∃ T, LogosTheories.readSort s' = some T := by
      cases s' with
      | datatype => exact datatype_readable hs hy hok hx
      | _ => simp [declaredQualified] at h1
    exact key h4 hT (fun n hn => by subst hn; contradiction) (h3.mono fun op hop => hop _ _ _ _ .nil h2)
  · obtain ⟨e, h4, h5, h6⟩ := no_constructor hs hc hl h1
    exact key h4 (sort_read h3) (fun n hn => h6 n hn r h2) (yields_other hs hc h4 hy hok hx (sort_read h3) h5 _)

/-- `((as c S) x …)` -/
theorem yields_applied (hs : InScope E scope sc l bound) (hsym : symbolName c = some x) (hc : NameOk c x) (hw : x ∉ TelosScopes.empties)
    (hy : SmtLib.Syntax.sort y = some s) (hok : okSort y = true) (hx : Expands scope s s') {rs : List Read}
    {es : List SmtLib.Syntax.Expr} (hrs : LogosTheories.readAll sc es = some rs) {r : Read}
    (hr : LogosTheories.read sc (.qualified c s' es) = some r) {xs : List Telos.Sexp}
    {read : Telos.Frontend.Elab.Scope → (t : Telos.Sexp) → sizeOf t < sizeOf (Telos.Sexp.expr
      (.expr [.atom "as", .atom (unquote c), conv y] :: xs)) → M Node}
    {expand : (upto' : Nat) → upto' < E.commands → Telos.Frontend.Elab.Scope → Telos.Sexp → M Node}
    (hargs : List.Forall₂ (fun t r => ∀ ht, Yields E (read l t ht) (Shows · r)) xs rs)
    (hk : ∀ l t ht, Keeps (read l t ht) := by keeps) :
    Yields E (app E.commands l (.expr [.atom "as", .atom (unquote c), conv y]) xs read expand) (Shows · r) := by
  have hall : ∀ {P : (t : Telos.Sexp) → t ∈ xs → sizeOf t < sizeOf (Telos.Sexp.expr
      (.expr [.atom "as", .atom (unquote c), conv y] :: xs))},
      Yields E (readArgs xs fun t ht => read l t (P t ht)) (fun cs => List.Forall₂ Shows cs.toList rs) :=
    yields_readArgs (hargs.imp fun t r h ht => h _)
  have key : Yields E (Telos.Frontend.Elab.ascribeCons E.commands l (unquote c) (conv y)) (fun op =>
      ∀ cs, List.Forall₂ Shows cs rs → Shows (.app (.node .APPLY_CONSTRUCTOR op) cs.toArray) r) := by
    obtain ⟨i, hl, ⟨v, n, f, j, rfl, h1, h2⟩ | ⟨h1, h2, h3⟩⟩ := read_qualified hsym hw hrs hr
    · exact (yields_constructor hs hsym hc hy hok hx hl h1).mono fun op hop cs hcs => hop _ _ _ _ hcs h2
    · obtain ⟨e, h4, h5, -⟩ := no_constructor hs hc hl h1
      exact yields_other hs hc h4 hy hok hx (sort_read h3) h5 _
  unfold Telos.Frontend.Elab.app
  dsimp only
  refine key.bind fun op hop => hall.bind fun cs hcs => (yields_mkApp _ _).mono fun _ hm => hm ▸ ?_
  have h := hop _ hcs
  rw [Array.toArray_toList] at h
  exact h

end Noesis.TelosAscriptions
