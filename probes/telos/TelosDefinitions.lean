import TelosCommands

/-!
# Telos reads the right definitions

A function without parameters is a name for its body, for Telos as for Noesis. If it is defined to
be a real, and its body is an integer, then both take the integer as a real.
-/

namespace Noesis.TelosDefinitions

set_option autoImplicit false

open Smtm SmtEval Eo
open SmtLib (symbolName)
open SmtLib.Syntax (SortScope SortExpr Expr SortedVar)
open ReaderSyntax
open LogosTheories (Read Item build castRead castTerm castSort toRealTerm)
open Telos (Node Op Kind TypeNode)
open Telos.Frontend (unquote sexpText)
open Telos.Frontend.Elab (M Entry canon varName readTerm)
open TelosState TelosNodes TelosTable TelosApply TelosFunctions TelosTyping TelosNames TelosAtoms TelosOperators
open TelosApplications TelosConstants TelosQuantifiers TelosScopes TelosVariables TelosTerms TelosDeclarations TelosCommands

attribute [local instance] TelosTheories.style

variable {W : Whole} {E E' : Env W} {scope : SortScope} {items : List (String × Item)} {real : Bool} {n : Nat} {seen taken : List String}

/-! ## The sort of the reals -/

/-- Telos compares the text of the sort with `Real`. -/
def okResult : Sexp → Bool
  | .atom a => symbolName a != some "Real" || unquote a == "Real"
  | _ => true

theorem function_sort : ∀ {Ts : List SmtType}, LogosTheories.readSort.functionSort Ts ≠ some .Real
  | [], h | [_], h => by simp [LogosTheories.readSort.functionSort] at h
  | [_, _], h => by simp [LogosTheories.readSort.functionSort] at h
  | A :: B :: C :: rest, h => by
    rw [LogosTheories.readSort.functionSort] at h
    obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
    contradiction

/-- Only the name `Real` is the sort of the reals. -/
theorem real_name {s : SortExpr} (h : LogosTheories.readSort s = some .Real) :
    ∃ a, s = .name a ∧ symbolName a = some "Real" := by
  unfold LogosTheories.readSort at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    exact absurd h function_sort
  · rename_i a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h <;> simp at h
    exact ⟨a, rfl, hx⟩
  all_goals simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, reduceCtorEq, and_false, exists_false] at h
  · obtain ⟨_, -, h⟩ := h
    split at h <;> simp at h
  · split at h
    · contradiction
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq, and_false, exists_false] at h

/-- What the name of a sort is, if that is not a sort of a theory. -/
theorem name_real (h : Top E real scope n items seen taken) {a x : String} {s' : SortExpr} (hx : symbolName a = some x)
    (hn : Name x) (h2 : Expands scope (.name a) s') :
    LogosTheories.readSort s' = some .Real ↔ x = "Real" ∧ sortOf E (key "Real") = none := by
  have hs := h.inside.sorts
  have hread : ∀ {b : String}, (∀ y, symbolName b = some y → y = x) → (x = "Real" → symbolName b = some x) →
      (LogosTheories.readSort (.name b) = some .Real ↔ x = "Real") := by
    intro b hb hb'
    constructor
    · intro h
      obtain ⟨b', he, h'⟩ := real_name h
      obtain rfl := SortExpr.name.inj he
      exact (hb _ h').symm
    · rintro rfl
      simp only [LogosTheories.readSort, hb' rfl, Option.bind_eq_bind, Option.bind_some]
  have hsort := hs.sorts x hn
  rcases h2 with h2 | ⟨rfl, rfl⟩
  · simp only [SortExpr.expand, hx, Option.bind_eq_bind, Option.bind_some] at h2
    cases hl : scope.lookup x with
    | none =>
      rw [hl] at h2 hsort
      obtain rfl := Option.some.inj h2
      rw [hread (fun y hy => symbolName_name hn hy) (by rintro rfl; decide +kernel)]
      exact ⟨fun h => ⟨h, h ▸ hsort⟩, fun h => h.1⟩
    | some d =>
      rw [hl] at h2 hsort
      have key : sortOf E (key x) = none → x ∉ atomSorts := by
        intro hc
        cases d with
        | declared k =>
          rcases hsort with h | h
          · rw [hc] at h; contradiction
          · exact h.2
        | defined ps s =>
          cases ps with
          | nil =>
            rcases hsort with ⟨_, h, -⟩ | h
            · rw [hc] at h; contradiction
            · exact h.2
          | cons => exact hsort.elim
        | instances =>
          rcases hsort.2 with ⟨_, h, -⟩ | h
          · rw [hc] at h; contradiction
          · exact not_atom h.2
      constructor
      · intro hr
        obtain ⟨b, rfl, -⟩ := real_name hr
        cases d with
        | declared k => cases h2
        | defined ps s =>
          cases ps with
          | nil =>
            obtain ⟨y, block, rfl⟩ := h.closed _ _ hl
            cases h2
          | cons => exact hsort.elim
        | instances =>
          obtain ⟨⟨is, -, rfl⟩, -⟩ := hsort
          obtain ⟨i, -, -, -, h4⟩ := find_instance h2
          rcases instance_sort i with ⟨_, h5⟩ | ⟨_, _, h5⟩ <;> rw [h5] at h4 <;> cases h4
      · rintro ⟨rfl, hc⟩
        exact absurd (by decide) (key hc)
  · rw [hread (fun y hy => Option.some.inj (hy.symm.trans hx)) fun _ => hx]
    exact ⟨fun h => ⟨h, h ▸ hsort⟩, fun h => h.1⟩

theorem yields_isReal (h : Top E real scope n items seen taken) {y : Sexp} {s s' : SortExpr} {T : SmtType}
    (hok : okSort y = true) (hr : okResult y = true) (h1 : SmtLib.Syntax.sort y = some s) (h2 : Expands scope s s')
    (h3 : LogosTheories.readSort s' = some T) :
    Yields E (Telos.Frontend.Elab.isReal E.commands (conv y)) (· = decide (T = .Real)) := by
  have hs := h.inside.sorts
  have hcanon : canon "Real" = "Real" := canon_plain (by decide) (by decide)
  unfold Telos.Frontend.Elab.isReal
  refine (find_sort h.inside.terms "Real").bind fun e he => yields_pure ?_
  subst he
  rw [hcanon, Bool.eq_iff_iff, decide_eq_true_eq]
  cases y with
  | expr ys =>
    -- A sort with arguments is not that of the reals.
    obtain ⟨f, zs, rfl⟩ : ∃ f zs, ys = .atom f :: zs := by
      unfold SmtLib.Syntax.sort at h1
      split at h1 <;> first | contradiction | exact ⟨_, _, Sexp.expr.inj ‹_›⟩
    obtain ⟨hT, hu⟩ : T ≠ .Real ∧ ["and", "or", "+", "*"].contains (unquote f) = false := by
      rcases expr_sort hs h1 h2 h3 hok with ⟨y, is, rfl, rfl, -, rfl⟩ | ⟨h, -⟩
      · refine ⟨?_, by rw [unquote_plain (by decide)]; decide +kernel⟩
        rintro rfl
        obtain ⟨a, h4, -⟩ := real_name h3
        cases h4
      · refine ⟨?_, by have := h.unit; simp only [units, List.contains_cons, Bool.or_eq_false_iff] at this ⊢; exact this.2⟩
        obtain ⟨_, _, -, -, ⟨h4, -⟩ | h4⟩ := h.parts
        · generalize unquote f = g at h4
          cases h4 <;> simp
        · rcases h4.read with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    rw [conv_expr hu]
    simp [hT]
  | atom a =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp (show SortExpr.name <$> SmtLib.Syntax.symbol a = some s from h1)
    obtain ⟨rfl, x, hx⟩ := symbol_ok ha
    rw [conv, okSort, Bool.or_eq_true, beq_iff_eq] at *
    rcases hok with rfl | hok
    · have hT : T ≠ .Real := by
        rintro rfl
        obtain ⟨h4, -⟩ := (name_real h (x := "Bool") (by decide +kernel) (by decide +kernel) h2).mp h3
        exact absurd h4 (by decide)
      rw [unquote_plain (by decide)]
      simp [hT]
    · have hn := okName_ok hok hx
      have : T = .Real ↔ x = "Real" ∧ sortOf E (key "Real") = none := by
        rw [← name_real h hx hn.name h2, h3, Option.some.injEq]
      rw [this]
      have hu : unquote a' = "Real" ↔ x = "Real" := by
        constructor
        · exact fun h => hn.eq h (by decide)
        · rintro rfl
          simpa [okResult, hx] using hr
      by_cases h4 : x = "Real"
      · subst h4
        have h5 := hu.mpr rfl
        have h6 := hn.canon
        rw [h5, hcanon] at h6
        rw [h5, ← h6]
        simp
      · simp only [h4, false_and, iff_false, Bool.and_eq_true, not_and]
        intro h5
        split at h5
        · rename_i h6
          exact absurd (hu.mp (Telos.Sexp.atom.inj h6)) h4
        · contradiction

/-! ## Casts -/

/-- What a term is where one of sort `T` is needed. -/
def castFor (T : SmtType) (n : Node) : Node := if T = .Real then realNode n else n

theorem cast_shows {T : SmtType} {m : Node} {r r' : Read} (h : Shows m r) (hc : castRead T r = some r') :
    Shows (castFor T m) r' := by
  unfold castRead at hc
  split at hc <;> try contradiction
  rename_i hT
  obtain rfl := Option.some.inj hc
  unfold castFor castTerm
  unfold castSort at hT
  by_cases hr : T = .Real
  · subst hr
    rw [ite_eq_left rfl, ite_eq_left rfl]
    intro U hU
    obtain ⟨S, hS⟩ : ∃ S, m.checkedType = some S := by
      cases hm : m.checkedType with
      | some S => exact ⟨S, rfl⟩
      | none =>
        unfold realNode at hU
        rw [hm, ite_eq_left (by simp), hm] at hU
        contradiction
    obtain ⟨⟨h1, h2⟩, h3⟩ := h S hS
    obtain ⟨⟨h4, h5⟩, h6⟩ := realNode_arg (c := m) (T := S) ⟨hS, fun i hi => h2 i (h1 ▸ hi)⟩
    obtain rfl := Option.some.inj (h4.symm.trans hU)
    rw [h1, h3] at h6
    refine ⟨⟨h6, fun i hi => h5 i (h6.trans hi)⟩, ?_⟩
    rw [realType_asTy, h3]
    by_cases hi : r.sort = .Int
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi]
      rw [ite_eq_right (by simp [hi])] at hT
      exact hT.symm
  · rw [ite_eq_right hr, ite_eq_right hr]
    rw [ite_eq_right (by simp [hr])] at hT
    intro U hU
    obtain ⟨h1, h2⟩ := h U hU
    exact ⟨h1, h2.trans hT.symm⟩

/-! ## Definitions without parameters -/

theorem declare_define (upto : Nat) (f : String) (ret body : Telos.Sexp) :
    Telos.Frontend.Elab.command.declare (.expr [.atom "define-fun", .atom f, .expr [], ret, body]) upto = (do
      let n ← readTerm upto {} body
      Telos.Frontend.Elab.bindNew f (.term (← if ← Telos.Frontend.Elab.isReal upto ret then
        Telos.Frontend.toReal Telos.Frontend.Elab.intern n else pure n))
      pure none) := rfl

theorem moves_bindNew {name : String} {e : Entry} (hf : E.globals.find? (canon name) = none) :
    Moves E { E with globals := E.globals.insert (canon name) [(E.now, [e])] } (Telos.Frontend.Elab.bindNew name e)
      fun _ => True := by
  unfold Telos.Frontend.Elab.bindNew
  refine (yields_get (P := fun s => s.commands = E.now) fun s hs => hs.commands).moves.bind fun s1 h1 => ?_
  rw [h1]
  refine Moves.bind (P := (· = [])) (Yields.moves ?_) fun es hes => ?_
  · unfold Telos.Frontend.Elab.globalEntries
    refine Yields.bind (yields_get (P := fun s => s.globals = E.globals) fun s hs => hs.globals) fun s hs => ?_
    rw [hs, hf]
    exact yields_pure rfl
  · subst hes
    exact moves_bind hf

/-- **Telos reads a definition without parameters as Noesis does.** -/
theorem moves_define (h : Top E real scope n items seen taken) {a x : String} {y t : Sexp} {s s' : SortExpr} {T : SmtType}
    {F F' : Expr} {i : Item} (hb : okBind a = true) (hx : symbolName a = some x) (hn : x ∉ seen)
    (hok : okSort y = true) (hr : okResult y = true) (ht : okTerm (outer taken) t = true)
    (h1 : SmtLib.Syntax.sort y = some s) (h2 : Expands scope s s') (h3 : LogosTheories.sort s' = some T)
    (h4 : SmtLib.Syntax.term t = some F) (h5 : ExpandsTerm real scope F F')
    (hi : LogosTheories.readFunction items [] [] T F' = some i) :
    Steps E (fun E' => Top E' real scope n ((x, i) :: items) (x :: seen) taken)
      (Telos.Frontend.Elab.command (.expr [.atom "define-fun", .atom (unquote a), .expr [], conv y, conv t]))
        (· = none) := by
  obtain ⟨r', h6, rfl⟩ := Option.map_eq_some_iff.mp hi
  simp only [LogosTheories.applyDefined, LogosTheories.castReads, Option.bind_eq_bind, Option.bind_some, List.zip_nil_left,
    LogosTheories.Scope.replace, Option.bind_eq_some_iff] at h6
  obtain ⟨r, h6, h7⟩ := h6
  obtain ⟨x', hx', ha, -⟩ := okBind_ok hb
  obtain rfl := Option.some.inj (hx'.symm.trans hx)
  have hf := h.fresh ha.name hn
  rw [← ha.canon] at hf
  rw [command_eq]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans h.now).moves.bindSteps fun s1 h8 => ?_
  dsimp only
  rw [h8, declare_define]
  simp only [bind_assoc, pure_bind]
  refine (yields_term h.inside.outer ht ⟨F, F', h4, h.real ▸ h5, h6⟩).moves.bindSteps fun m hm => ?_
  refine (yields_isReal h hok hr h1 h2 (sort_read h3)).moves.bindSteps fun b hb' => ?_
  subst hb'
  refine Moves.steps (E' := declared E [(key x', .term (castFor T m))] n scope) ?_ (h.symbol (m := castFor T m) (i := .term r') (okBind_fresh hb hx hn) (.inl (okBind_look hb hx)) ⟨_, rfl, cast_shows hm h7⟩)
  have hrest : Moves E (declared E [(canon (unquote a), .term (castFor T m))] E.sorts scope) (do
      Telos.Frontend.Elab.bindNew (unquote a) (.term (castFor T m))
      modify fun st => { st with commands := E.commands + 1 }
      pure none : M (Option Node)) (· = none) := by
    refine (moves_bindNew hf).bind fun _ _ => ?_
    have := moves_next h (o := none) (es := [(canon (unquote a), .term (castFor T m))]) (m := E.sorts)
      (X := fun _ _ => False) (Later.refl scope)
    rw [ha.canon] at this ⊢
    exact this
  obtain rfl := h.count
  rw [← ha.canon]
  unfold castFor at hrest ⊢
  by_cases hT : T = .Real
  · simp only [hT, decide_true, ite_true, bind_assoc, pure_bind] at hrest ⊢
    refine (yields_toReal m).moves.bind fun m' hm' => ?_
    subst hm'
    exact hrest
  · simp only [hT, decide_false, ite_false, Bool.false_eq_true, bind_assoc, pure_bind] at hrest ⊢
    exact hrest

/-! ## Definitions with parameters -/

/-- The parameters of a definition that the theorem covers. -/
def okParams : List Sexp → Bool
  | [] => true
  | .expr [.atom a, s] :: ps => okBind a && okSort s && okResult s && okParams ps
  | _ => false

/-- What Telos keeps of the parameters: their names, and which are reals. -/
def paramsOf (names : List String) (Ts : List SmtType) : List (String × Bool) :=
  (names.zip Ts).map fun p => (key p.1, decide (p.2 = .Real))

theorem okParams_mem : ∀ {ps : List Sexp}, okParams ps = true → ∀ p ∈ ps, ∃ a s, p = .expr [.atom a, s] ∧ okBind a = true
  | [], _, p, hp => by simp at hp
  | q :: ps, h, p, hp => by
    unfold okParams at h
    split at h <;> try contradiction
    rename_i a s ps' heq
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨a, s, rfl, h.1.1.1⟩
    · exact okParams_mem h.2 p hp

def readParam (upto : Nat) : Telos.Sexp → M (String × Bool)
  | .expr [.atom p, ty] => return (canon (← Telos.Frontend.Elab.symbol p), ← Telos.Frontend.Elab.isReal upto ty)
  | p => throw s!"bad parameter {sexpText p}"

theorem declare_macro (upto : Nat) (f : String) (p : Telos.Sexp) (ps : List Telos.Sexp) (ret body : Telos.Sexp) :
    Telos.Frontend.Elab.command.declare (.expr [.atom "define-fun", .atom f, .expr (p :: ps), ret, body]) upto = (do
      let ps ← (p :: ps).mapM (readParam upto)
      Telos.Frontend.Elab.bindNew f (.macro upto ps (← Telos.Frontend.Elab.isReal upto ret) body)
      pure none) := by
  unfold Telos.Frontend.Elab.command.declare
  dsimp only
  congr 1

/-- A name that a term binds, or that is a parameter. -/
structure Local (x : String) : Prop where
  ok : ∃ a, NameOk a x
  literal : Telos.Frontend.Elab.literal (key x) = none
  look : look (key x) = []
  words : key x ∉ ["forall", "exists", "seq.empty", "set.empty", "and", "or", "+", "*"]

/-- No sort that is covered is one of functions. -/
theorem not_function (h : Top E real scope n items seen taken) {y : Sexp} {s s' : SortExpr} {T : SmtType}
    (hok : okSort y = true) (h1 : SmtLib.Syntax.sort y = some s) (h2 : Expands scope s s')
    (h3 : LogosTheories.readSort s' = some T) : ∀ A B, T ≠ .FunType A B := by
  rintro A B rfl
  have hs := h.inside.sorts
  cases y with
  | expr ys =>
    obtain ⟨f, zs, rfl⟩ : ∃ f zs, ys = .atom f :: zs := by
      unfold SmtLib.Syntax.sort at h1
      split at h1 <;> first | contradiction | exact ⟨_, _, Sexp.expr.inj ‹_›⟩
    rcases expr_sort hs h1 h2 h3 hok with ⟨y, is, rfl, rfl, -, rfl⟩ | ⟨h, -⟩
    · unfold LogosTheories.readSort at h3
      split at h3 <;> try contradiction
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h3
      obtain ⟨w, -, h3⟩ := h3
      split at h3 <;> simp at h3
    · obtain ⟨_, _, -, -, ⟨h4, -⟩ | h4⟩ := h.parts
      · generalize unquote f = g at h4
        cases h4
      · rcases h4.read with ⟨_, h4⟩ | ⟨_, _, h4⟩ <;> cases h4
  | atom a =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp (show SortExpr.name <$> SmtLib.Syntax.symbol a = some s from h1)
    obtain ⟨rfl, x, hx⟩ := symbol_ok ha
    have name : ∀ {b}, LogosTheories.readSort (.name b) ≠ some (.FunType A B) := by
      intro b h4
      simp only [LogosTheories.readSort, Option.bind_eq_bind, Option.bind_eq_some_iff] at h4
      obtain ⟨z, -, h4⟩ := h4
      split at h4 <;> simp at h4
    rcases h2 with h2 | ⟨-, rfl⟩
    · simp only [SortExpr.expand, hx, Option.bind_eq_bind, Option.bind_some] at h2
      cases hl : scope.lookup x with
      | none =>
        rw [hl] at h2
        obtain rfl := Option.some.inj h2
        exact name h3
      | some d =>
        rw [hl] at h2
        cases d with
        | declared k =>
          obtain rfl := Option.some.inj h2
          simp [LogosTheories.readSort] at h3
        | defined ps s =>
          cases ps with
          | nil =>
            obtain rfl := Option.some.inj h2
            obtain ⟨y, block, rfl⟩ := h.closed _ _ hl
            simp only [LogosTheories.readSort] at h3
            split at h3
            · contradiction
            · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq, and_false,
                exists_false] at h3
          | cons => contradiction
        | instances =>
          have := hs.sorts x (h.names x (h.sorts x (by rw [hl]; exact Option.some_ne_none _)))
          rw [hl] at this
          obtain ⟨⟨is, -, rfl⟩, -⟩ := this
          obtain ⟨i, -, -, -, rfl⟩ := find_instance h2
          rcases instance_read h3 with ⟨_, h4⟩ | ⟨_, _, h4⟩ <;> cases h4
    · exact name h3

theorem yields_params (h : Top E real scope n items seen taken) : ∀ {ps : List Sexp} {vars vars' : List SortedVar}
    {names : List String} {Ts : List SmtType}, okParams ps = true → ps.mapM SmtLib.Syntax.sortedVar = some vars →
    ExpandsVars scope vars vars' → SmtLib.paramNames vars' = some names →
    (vars'.map (·.2)).mapM LogosTheories.sort = some Ts →
    Yields E ((ps.map conv).mapM (readParam E.commands)) (· = paramsOf names Ts) ∧ (∀ x ∈ names, Local x) ∧
      names.length = Ts.length ∧ names.length = ps.length ∧ ∀ T ∈ Ts, ∀ A B, T ≠ .FunType A B
  | [], _, _, names, Ts, _, h1, h2, h3, h4 => by
    obtain rfl := Option.some.inj h1
    cases h2
    obtain rfl : [] = names := Option.some.inj h3
    obtain rfl : [] = Ts := Option.some.inj h4
    exact ⟨yields_pure rfl, by simp, rfl, rfl, by simp⟩
  | p :: ps, _, _, names, Ts, hok, h1, h2, h3, h4 => by
    unfold okParams at hok
    split at hok <;> try contradiction
    rename_i a s ps' heq
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hb, hs⟩, hr⟩, hok⟩ := hok
    simp only [List.mapM_cons, SmtLib.Syntax.sortedVar, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h1
    obtain ⟨_, ⟨a', h5, s1, h6, rfl⟩, vars1, h7, rfl⟩ := h1
    obtain ⟨rfl, -⟩ := symbol_ok h5
    obtain _ | @⟨_, ⟨a', s'⟩, _, vars1', ⟨h8, h9⟩, h10⟩ := h2
    obtain rfl : a' = _ := h8.symm
    simp only [SmtLib.paramNames, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h3
    obtain ⟨x, hx, names1, h11, rfl⟩ := h3
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h4
    obtain ⟨T, h12, Ts1, h13, rfl⟩ := h4
    obtain ⟨x', hx', ha, hlit, hlook, hwords⟩ := okBind_ok hb
    obtain rfl := Option.some.inj (hx'.symm.trans hx)
    obtain ⟨h14, h15, h16, h17, h18⟩ := yields_params h hok h7 h10 h11 h13
    refine ⟨?_, ?_, by simp [h16], by simp [h17], ?_⟩
    · rw [List.map_cons, List.mapM_cons, conv_expr (unit_none ha hwords), List.map_cons, List.map_nil]
      unfold readParam
      dsimp only
      simp only [bind_assoc, pure_bind]
      refine (yields_name _).bind fun z hz => ?_
      subst hz
      refine (yields_isReal h hs hr h6 h9 (sort_read h12)).bind fun b hb' => ?_
      subst hb'
      refine h14.bind fun qs hq => yields_pure ?_
      rw [hq, ha.canon]
      rfl
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨⟨_, ha⟩, hlit, hlook, hwords⟩
      · exact h15 y hy
    · intro U hU
      rcases List.mem_cons.mp hU with rfl | hU
      · exact not_function h hs h6 h9 (sort_read h12)
      · exact h18 U hU

/-- Arguments of the sorts `Ts`, with their casts. -/
theorem castReads_shows : ∀ {names : List String} {Ts : List SmtType} {rs rs' : List Read}, names.length = Ts.length →
    LogosTheories.castReads Ts rs = some rs' → rs'.map (·.sort) = Ts ∧
      ∀ ns, List.Forall₂ Shows ns rs → List.Forall₂ Shows (castParams (paramsOf names Ts) ns) rs'
  | [], [], [], rs', _, h => by
    obtain rfl := Option.some.inj h
    exact ⟨rfl, fun ns hns => by cases hns; exact .nil⟩
  | x :: names, T :: Ts, r :: rs, rs', hl, h => by
    simp only [LogosTheories.castReads, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨r', h1, rs1, h2, rfl⟩ := h
    obtain ⟨h3, h4⟩ := castReads_shows (names := names) (by simpa using hl) h2
    have hs : r'.sort = T := by
      unfold castRead at h1
      split at h1 <;> try contradiction
      obtain rfl := Option.some.inj h1
      rfl
    refine ⟨by rw [List.map_cons, hs, h3], fun ns hns => ?_⟩
    obtain _ | ⟨h5, h6⟩ := hns
    refine .cons ?_ (h4 _ h6)
    have := cast_shows h5 h1
    unfold castFor at this
    simpa using this
  | [], [], _ :: _, _, _, h | _ :: _, _ :: _, [], _, _, h => by simp [LogosTheories.castReads] at h
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl

theorem insertArg_eq (l : Telos.Frontend.Elab.Scope) (x : String) (n : Node) :
    (l.insertArg x n).bindings = (l.insert x (.term n)).bindings ∧ (l.insertArg x n).binders = (l.insert x (.term n)).binders := by
  unfold Telos.Frontend.Elab.Scope.insertArg
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

/-- Both put the arguments in place of the parameters. -/
theorem inside_args {bound : List String} : ∀ {names : List String} {Ts : List SmtType} {ns : List Node} {rs : List Read}
    {sc : LogosTheories.Scope} {l : Telos.Frontend.Elab.Scope}, Inside E scope sc l bound → (∀ x ∈ names, Local x) →
    names.length = Ts.length → List.Forall₂ Shows ns rs → rs.map (·.sort) = Ts → (∀ T ∈ Ts, ∀ A B, T ≠ .FunType A B) →
    Inside E scope (sc.replace .value (names.zip rs))
      (((paramsOf names Ts).zip ns).foldl (fun m p => m.insertArg p.1.1 p.2) l) bound
  | [], _, _, _, _, _, h, _, _, _, _, _ => h
  | _ :: _, [], _, _, _, _, _, _, hl, _, _, _ => by simp at hl
  | x :: names, T :: Ts, _, _, sc, l, h, hx, hl, hs, ht, hf => by
    obtain _ | ⟨h1, h2⟩ := hs
    · simp at ht
    rename_i n r ns rs
    obtain ⟨h5, h6⟩ := List.cons.inj ht
    subst h5
    obtain ⟨⟨a, ha⟩, hlit, hlook, hwords⟩ := hx x (by simp)
    obtain ⟨h3, h4⟩ := insertArg_eq l (key x) n
    exact inside_args (names := names) (Ts := Ts) ((h.insert (sc' := { sc with
        items := (x, .value r) :: sc.items, replaced := r.free ++ sc.replaced }) (n := n) (i := .value r) ha hlit hlook hwords
          ⟨n, rfl, .inr (hf _ (by simp)), h1⟩ rfl rfl (fun h => nomatch h)).congr h3 h4 fun h => nomatch h)
      (fun y hy => hx y (by simp [hy])) (by simpa using hl) h2 h6 fun U hU => hf U (by simp [hU])

/-- The scope of a definition is the same wherever it is used, but for the variables that are bound there. -/
theorem inside_use {names : List String} (h : Inside E scope { items } {} taken) {vs : List LogosTheories.Variable}
    {l : Telos.Frontend.Elab.Scope} {B B' : List String} (ht : ∀ y ∈ taken, y ∈ names)
    (hB : ∀ x ∈ B, x ∉ names) (hB' : ∀ x ∈ B', x ∉ names)
    (hl : ∀ v, l.binders.contains v = true → ∃ x ∈ B, ∃ T, v = ⟨.boundVar x T⟩)
    (hv : ∀ v ∈ vs, ∃ x ∈ B', v.1 = native_string_lit x) :
    Inside E scope { items, binders := vs } { binders := l.binders, quantifier := l.quantifier } (taken ++ (B ++ B')) where
  sorts := h.sorts
  items := h.items
  names := h.names
  operators := h.operators
  parts := h.parts
  testers := h.testers
  ascribed := h.ascribed
  readable := h.readable
  terms := h.terms
  binders v hv := by
    obtain ⟨x, hx, hT⟩ := hl v hv
    exact ⟨x, by simp [Bound.all, hx], hT⟩
  vars v hv' := by
    obtain ⟨x, hx, he⟩ := hv v hv'
    exact ⟨x, by simp [Bound.all, hx], he⟩
  again h := nomatch h
  macros x hx u ps re b he := by
    obtain ⟨k, f, ms, h1, h2, h3, -⟩ := h.macros x hx u ps re b he
    exact ⟨k, f, ms, h1, h2, fun y hy => by simp [h3 y hy], ⟨B', fun y hy hm => hB' y hy (ht y (h3 y hm)), hv⟩,
      ⟨B, fun y hy hm => hB y hy (ht y (h3 y hm)), hl⟩⟩
  cached := h.cached
  words := h.words

/-- **Where a definition is used, Telos reads its body as Noesis does.** -/
theorem yields_body (h : Top E real scope n items seen taken) {names : List String} {Ts : List SmtType} {T : SmtType}
    {t : Sexp} {F F' : Expr} (hx : ∀ x ∈ names, Local x) (hl : names.length = Ts.length)
    (hf : ∀ T ∈ Ts, ∀ A B, T ≠ .FunType A B) (ht : okTerm taken t = true) (h4 : SmtLib.Syntax.term t = some F)
    (h5 : ExpandsTerm real scope F F') {E' : Env W} (hs : Same E.commands E E') {l : Telos.Frontend.Elab.Scope}
    {ns : List Node} {vs : List LogosTheories.Variable} {rs : List Read} {r : Read}
    (hK : ApartKeys (quantified t ++ taken) l.binders) (hA : Apart (quantified t ++ taken) vs)
    (hn : List.Forall₂ Shows ns rs) (hsort : rs.map (·.sort) = Ts)
    (hr : (LogosTheories.read (LogosTheories.Scope.replace { items, binders := vs } .value (names.zip rs)) F').bind (castRead T) =
      some r) :
    Yields E' (expansion E.commands (paramsOf names Ts) (decide (T = .Real)) (conv t) l ns) (Shows · r) := by
  obtain ⟨B, hB, hB'⟩ := hK
  obtain ⟨C, hC, hC'⟩ := hA
  obtain ⟨r0, h6, h7⟩ := Option.bind_eq_some_iff.mp hr
  have hin := inside_args (inside_use (names := quantified t ++ taken) (h.inside.view hs) (fun y hy => by simp [hy]) hB hC hB' hC')
    hx hl hn hsort hf
  have hok : okTerm (taken ++ (B ++ C)) t = true := okTerm_more t rfl rfl ht fun y hy => by
    change y ∈ taken ++ (B ++ C) at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact .inl hy
    · refine .inr fun hq => ?_
      rcases List.mem_append.mp hy with hy | hy
      · exact hB y hy (by simp [hq])
      · exact hC y hy (by simp [hq])
  have hreal : (E'.view E.commands).real = real := hs.real.trans h.real
  have key := (yields_term hin hok ⟨F, F', h4, hreal ▸ h5, h6⟩).view
  unfold expansion
  refine key.bind fun m hm => ?_
  have := cast_shows hm h7
  unfold castFor at this
  by_cases hT : T = .Real
  · rw [ite_eq_left hT] at this
    rw [ite_eq_left (by simp [hT])]
    exact (yields_toReal m).mono fun m' hm' => hm' ▸ this
  · rw [ite_eq_right hT] at this
    rw [ite_eq_right (by simp [hT])]
    exact yields_pure this

/-- **Telos reads a definition with parameters as Noesis does**, and expands it as Noesis does. -/
theorem moves_macro (h : Top E real scope n items seen taken) {a x : String} {q : Sexp} {qs : List Sexp} {y t : Sexp}
    {vars vars' : List SortedVar} {names : List String} {Ts : List SmtType} {s s' : SortExpr} {T : SmtType}
    {F F' : Expr} {i : Item} (hb : okBind a = true) (hx : symbolName a = some x) (hn : x ∉ seen)
    (hp : okParams (q :: qs) = true) (hok : okSort y = true) (hr : okResult y = true) (ht : okTerm taken t = true)
    (h1 : (q :: qs).mapM SmtLib.Syntax.sortedVar = some vars) (h2 : ExpandsVars scope vars vars')
    (h3 : SmtLib.paramNames vars' = some names) (h4 : (vars'.map (·.2)).mapM LogosTheories.sort = some Ts)
    (h5 : SmtLib.Syntax.sort y = some s) (h6 : Expands scope s s') (h7 : LogosTheories.sort s' = some T)
    (h8 : SmtLib.Syntax.term t = some F) (h9 : ExpandsTerm real scope F F')
    (hi : LogosTheories.readFunction items names Ts T F' = some i) :
    Steps E (fun E' => Top E' real scope n ((x, i) :: items) (x :: seen) (quantified t ++ taken))
      (Telos.Frontend.Elab.command (.expr [.atom "define-fun", .atom (unquote a), .expr ((q :: qs).map conv), conv y, conv t]))
        (· = none) := by
  obtain ⟨hps, hloc, hlen, hlen', hfun⟩ := yields_params h hp h1 h2 h3 h4
  obtain rfl : i = .function names.length (LogosTheories.applyDefined items names Ts T F') := by
    unfold LogosTheories.readFunction at hi
    split at hi
    · simp at hlen'
    · dsimp only at hi
      split at hi <;> try contradiction
      exact (Option.some.inj hi).symm
  obtain ⟨x', hx', ha, -⟩ := okBind_ok hb
  obtain rfl := Option.some.inj (hx'.symm.trans hx)
  have hfr : Fresh seen x' := okBind_fresh hb hx hn
  have hf := h.fresh ha.name hn
  rw [← ha.canon] at hf
  have hsc : scope.lookup x' = none := by
    by_contra hc
    exact hn (h.sorts _ hc)
  let g : List LogosTheories.Variable → List Read → Option Read := fun vs rs =>
    if rs.map (·.sort) = Ts then
      (LogosTheories.read (LogosTheories.Scope.replace { items, binders := vs } .value (names.zip rs)) F').bind (castRead T)
    else none
  let X : Array Telos.Key → Node → Prop := fun ks m => ∀ ns vs rs r, ks = (ns.map Telos.Key.mk).toArray →
    Apart (quantified t ++ taken) vs → List.Forall₂ Shows ns rs → g vs rs = some r → Shows m r
  let e : Entry := .macro E.commands (paramsOf names Ts) (decide (T = .Real)) (conv t)
  rw [command_eq]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans h.now).moves.bindSteps fun s1 h10 => ?_
  dsimp only
  rw [h10, List.map_cons, declare_macro]
  simp only [bind_assoc, pure_bind]
  refine hps.moves.bindSteps fun ps' hps' => ?_
  subst hps'
  refine (yields_isReal h hok hr h5 h6 (sort_read h7)).moves.bindSteps fun b hb' => ?_
  subst hb'
  have hsame : Same E.commands E (declared E (keyed [(x', e)]) n scope X) :=
    h.same (by simpa using hfr) (by simp)
  refine Moves.steps (E' := declared E (keyed [(x', e)]) n scope X) ?_ (h.extendWith (new := [(x', e)]) n X (by simpa using hfr)
    (by simp) (fun _ _ => rfl) (fun y _ hy => lookup_other (by simpa using hy)) ?_ (fun y hy j hj => .inl ?_) (fun y hy z j hj => .inl ?_)
    h.closed h.inside.readable (by simp)
    (fun y hy => by simp [hy]) ?_)
  · refine (moves_bindNew hf).bind fun _ _ => ?_
    have := moves_next h (o := none) (es := [(canon (unquote a), e)]) (m := E.sorts) (X := X) (Later.refl scope)
    obtain rfl := h.count
    rw [ha.canon] at this ⊢
    exact this
  · simp only [List.mem_singleton, forall_eq]
    exact .inr (.inr ⟨rfl, ⟨.inl (okBind_look hb hx), fun _ => rfl⟩, hsc, _, lookup_same, .inr ⟨_, _, _, _, rfl⟩⟩)
  · rwa [lookup_other (testerName_ne hfr.name)] at hj
  · rwa [lookup_other (name_ascribed hfr.name).symm] at hj
  · simp only [List.mem_singleton, forall_eq]
    intro u ps re b he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Entry.macro.inj he
    refine ⟨_, _, quantified t ++ taken, lookup_same, ⟨Nat.lt_succ_self _, by simp [paramsOf, hlen], g, ?_, ?_, ?_⟩, fun _ h => h⟩
    · intro vs rs r hr'
      simp only [LogosTheories.applyDefined, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr'
      obtain ⟨rs', h11, r0, h12, h13⟩ := hr'
      obtain ⟨h14, h15⟩ := castReads_shows hlen h11
      exact ⟨rs', by simp only [g]; rw [ite_eq_left h14, h12]; exact h13, h15⟩
    · intro ks m
      change (if E.commands = E.commands then X ks m else _) ↔ _
      rw [ite_eq_left rfl]
    · intro E' hs l ns vs rs r hK hA hn' hg
      simp only [g] at hg
      split at hg <;> try contradiction
      rename_i hsort
      exact yields_body h hloc hlen hfun ht h8 h9 (hsame.trans hs) hK hA hn' hsort hg

end Noesis.TelosDefinitions
