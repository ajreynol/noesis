import TelosDeclarations

/-!
# Telos reads the right commands

What Telos's reader does with each command, and then with all of them: the assertions that it reads
have the terms that Noesis gives them.
-/

namespace Noesis.TelosCommands

set_option autoImplicit false

open Smtm SmtEval Eo
open SmtLib (symbolName)
open SmtLib.Syntax (SortScope SortExpr Expr SortedVar)
open ReaderSyntax
open LogosTheories (Read Item build)
open Telos (Node Op Kind TypeNode)
open Telos.Frontend (unquote sexpText)
open Telos.Frontend.Elab (M Entry Globals canon varName readTerm)
open TelosState TelosNodes TelosTable TelosApply TelosFunctions TelosTyping TelosNames TelosAtoms TelosClashes
open TelosApplications TelosConstants TelosQuantifiers TelosScopes TelosVariables TelosTerms TelosDeclarations

attribute [local instance] TelosTheories.style

variable {W : Whole} {E E' : Env W} {scope : SortScope} {items : List (String × Item)} {real : Bool} {n : Nat} {seen taken : List String}

/-- The table with one more entry. It comes before those that the name has. -/
def push (now : Nat) (g : Globals) (d : String × Entry) : Globals :=
  g.insert d.1 ((now, d.2 :: (((g.find? d.1).getD []).head?.map (·.2)).getD []) :: (g.find? d.1).getD [])

theorem moves_push {name : String} {e : Entry} :
    Moves E { E with globals := push E.now E.globals (canon name, e) } (Telos.Frontend.Elab.bind name e) fun _ => True := by
  unfold Telos.Frontend.Elab.bind
  dsimp only
  refine (yields_name _).moves.bind fun _ _ => ?_
  refine (yields_get (P := fun s => s.commands = E.now) fun s hs => hs.commands).moves.bind fun s1 h1 => ?_
  refine (yields_get (P := fun s => s.globals = E.globals) fun s hs => hs.globals).moves.bind fun s2 h2 => ?_
  rw [h1, h2]
  refine moves_ite (fun _ _ _ => trivial) fun _ => moves_ite (fun _ _ _ => trivial) fun _ => ?_
  exact moves_modify fun s hs => ⟨by rw [← hs.globals]; rfl, hs.commands, hs.real, hs.input, hs.sorts, hs.interned, hs.bvars, hs.expansions⟩

theorem moves_bind {name : String} {e : Entry} (hf : E.globals.find? (canon name) = none) :
    Moves E { E with globals := E.globals.insert (canon name) [(E.now, [e])] } (Telos.Frontend.Elab.bind name e)
      fun _ => True := by
  have := moves_push (E := E) (name := name) (e := e)
  unfold push at this
  rw [hf] at this
  exact this

/-- The name that is declared, if the theorem covers it: it is new, and Telos reads it so. -/
def okNew (seen : List String) (a : String) : Option String :=
  match symbolName a with
  | some x => if okBind a && unquote a == unquote ("|" ++ x ++ "|") && !seen.contains x then some x else none
  | none => none

theorem okNew_ok {a x : String} (h : okNew seen a = some x) : okBind a = true ∧ symbolName a = some x ∧
    unquote a = unquote ("|" ++ x ++ "|") ∧ x ∉ seen := by
  unfold okNew at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hx hok
  obtain rfl := Option.some.inj h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
  exact ⟨hok.1.1, hx, hok.1.2, by simpa using hok.2⟩

/-- The same for a name that may be that of an operator. -/
def okFresh (seen : List String) (a : String) : Option String :=
  match symbolName a with
  | some x => if okName a && (Telos.Frontend.Elab.literal (key x)).isNone &&
      !["forall", "exists", "seq.empty", "set.empty", "and", "or", "+", "*"].contains (key x) &&
      unquote a == unquote ("|" ++ x ++ "|") && !seen.contains x then some x else none
  | none => none

theorem okFresh_ok {a x : String} (h : okFresh seen a = some x) : symbolName a = some x ∧ NameOk a x ∧ Fresh seen x ∧
    unquote a = unquote ("|" ++ x ++ "|") := by
  unfold okFresh at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hx hok
  obtain rfl := Option.some.inj h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
  have ha := okName_ok h1 hx
  exact ⟨hx, ha, ⟨ha.name, h2, by simpa using h3, by simpa using h5⟩, h4⟩

/-- The next command. `g` has what this one declares. -/
theorem moves_nextIn (h : Top E real scope n items seen taken) {o : Option Node} {scope' : SortScope} {g : Globals} {m : Nat}
    {X : Array Telos.Key → Node → Prop} (hl : Later W scope scope') : Moves { E with globals := g, sorts := m } (after E g m scope' X)
      (do modify fun st => { st with commands := E.commands + 1 }; pure o) (· = o) := by
  refine (moves_modify (E' := after E g m scope' X) fun s hs => ?_).bind fun _ _ => (yields_pure rfl).moves
  refine ⟨hs.globals, rfl, hs.real, hs.input, hs.sorts, hs.interned, fun k n hk => ?_, fun q u ns n hk => ?_⟩
  · change if k.2.2 ≤ E.commands then _ else _
    split
    · exact hs.bvars k n hk
    · rename_i hu
      exact ((h.later k.2.2 (Nat.le_of_not_le hu) k.1 k.2.1 n).mp (hs.bvars k n hk)).later hl
  · change if u = E.commands then _ else _
    split
    · rename_i hu
      exact absurd (hs.expansions q u ns n hk) (h.unused u (Nat.le_of_eq hu.symm) ns n)
    · exact hs.expansions q u ns n hk

theorem moves_next (h : Top E real scope n items seen taken) {o : Option Node} {scope' : SortScope}
    {es : List (String × Entry)} {m : Nat} {X : Array Telos.Key → Node → Prop} (hl : Later W scope scope') :
    Moves { E with globals := es.foldl (fun g d => g.insert d.1 [(E.now, [d.2])]) E.globals, sorts := m } (declared E es m scope' X)
      (do modify fun st => { st with commands := E.commands + 1 }; pure o) (· = o) := by
  have : es.foldl (fun g d => g.insert d.1 [(E.now, [d.2])]) E.globals =
      es.foldl (fun g d => g.insert d.1 [(E.commands, [d.2])]) E.globals := by rw [h.now]
  rw [this]
  exact moves_nextIn h hl

theorem moves_symbol (h : Top E real scope n items seen taken) {a x : String} {T : SmtType} {F : TypeNode}
    {c : LogosTheories.Constant} {i : Item} {k : Nat} (ha : NameOk a x) (hfr : Fresh seen x)
    (ho : look (key x) = [] ∨ Clash W x (.term (.var (unquote a) F)))
    (hu : unquote a = unquote ("|" ++ x ++ "|")) (hF : F.asTy = T)
    (hd : LogosTheories.declare TelosTheories.naming k x T = some (c, i)) :
    Steps E (fun E' => Top E' real scope n ((x, i) :: items) (x :: seen) taken) (do
        let n ← Telos.Frontend.Elab.intern (.var (unquote a) F)
        Telos.Frontend.Elab.bind (unquote a) (.term n)
        modify fun st => { st with commands := E.commands + 1 }
        pure (some n)) (fun o => ∃ m, o = some m) := by
  subst hF
  obtain rfl := h.count
  have hf := h.fresh ha.name hfr.unseen
  rw [← ha.canon] at hf
  refine Moves.steps ?_ (h.symbol (m := .var (unquote a) F) hfr ho (const_reads hu hd))
  refine (yields_intern _).moves.bind fun m hm => ?_
  subst hm
  refine (moves_bind hf).bind fun _ _ => ?_
  have := moves_next h (o := some (.var (unquote a) F)) (es := [(canon (unquote a), .term (.var (unquote a) F))])
    (m := E.sorts) (X := fun _ _ => False) (Later.refl scope)
  rw [ha.canon] at this ⊢
  exact this.mono fun o ho => ⟨_, ho⟩

/-! ## What Telos does with each command -/

/-- What Telos does with a new sort that takes `k` sorts. -/
def newSort (x : String) (k : Nat) : M (Option Node) := do
  let _ ← (do
    let i := (← get).sorts.size + 1
    modify fun st => { st with
      sorts := st.sorts.push (x, []),
      declaredSorts := if k == 0 then st.declaredSorts.push (x, i) else st.declaredSorts }
    Telos.Frontend.Elab.bind x (if k == 0 then .sort (.sort i) else .sortCons i k) : M PUnit)
  pure none

theorem declare_const (upto : Nat) (x : String) (ty : Telos.Sexp) :
    Telos.Frontend.Elab.command.declare (.expr [.atom "declare-const", .atom x, ty]) upto = (do
      let n ← Telos.Frontend.Elab.intern (.var x (← Telos.Frontend.Elab.readSort upto {} ty))
      Telos.Frontend.Elab.bind x (.term n)
      pure (some n)) := rfl

theorem declare_fun (upto : Nat) (x : String) (args : List Telos.Sexp) (ret : Telos.Sexp) :
    Telos.Frontend.Elab.command.declare (.expr [.atom "declare-fun", .atom x, .expr args, ret]) upto = (do
      let n ← Telos.Frontend.Elab.intern (.var x (Telos.Frontend.Elab.funType
        (← args.mapM (Telos.Frontend.Elab.readSort upto {})) (← Telos.Frontend.Elab.readSort upto {} ret)))
      Telos.Frontend.Elab.bind x (.term n)
      pure (some n)) := rfl

theorem declare_sort' (upto : Nat) (x k : String) :
    Telos.Frontend.Elab.command.declare (.expr [.atom "declare-sort", .atom x, .atom k]) upto =
      match k.toNat? with
      | some k => newSort x k
      | _ => throw s!"bad sort arity {k}" := rfl

theorem declare_sort (upto : Nat) (x : String) :
    Telos.Frontend.Elab.command.declare (.expr [.atom "declare-sort", .atom x, .atom "0"]) upto = newSort x 0 := by
  rw [declare_sort', show "0".toNat? = some 0 from toNat_digits (ds := ['0']) (by simp) (by simp)]

/-- The logic says what a numeral is. -/
def telosReal (l : String) : Bool :=
  match Telos.Preprocess.Logic.parse l with
  | .ok l => l.arith && !l.integers
  | .error _ => false

theorem declare_logic (upto : Nat) (l : String) :
    Telos.Frontend.Elab.command.declare (.expr [.atom "set-logic", .atom l]) upto = (do
      modify fun st => { st with realNumerals := telosReal l }
      pure none) := rfl

theorem command_eq (t : Telos.Sexp) : Telos.Frontend.Elab.command t = (do
    let upto := (← get).commands
    let n ← Telos.Frontend.Elab.command.declare t upto
    modify fun st => { st with commands := upto + 1 }
    pure n) := rfl

/-! ## Declarations -/

/-- A sort with this text is `Bool`, `Int`, `Real` or a declared one, if the text declares no other sorts. -/
def simpleText : Sexp → Bool
  | .atom a => match symbolName a with
    | some x => (a == "Bool" || okName a) && !["String", "RegLan", "UnitTuple"].contains x
    | none => false
  | .expr _ => false

/-- A function with the sorts `ys` and the result `y` can have the name `x`. -/
def Nameable (W : Whole) (x : String) (ys : List Sexp) (y : Sexp) : Prop :=
  look (key x) = [] ∨ W.flat = true ∧ clashes (key x) ys.length = true ∧ ∀ z ∈ y :: ys, simpleText z = true

/-- The name that is declared for a function with the sorts `ys` and the result `y`, if the theorem covers it.
In a text without datatypes (`flat`), it can be that of an operator. -/
def okFunction (flat : Bool) (seen : List String) (a : String) (ys : List Sexp) (y : Sexp) : Option String :=
  (okFresh seen a).filter fun x => (look (key x)).isEmpty || flat && clashes (key x) ys.length && (y :: ys).all simpleText

theorem okFunction_ok {a x : String} {ys : List Sexp} {y : Sexp} (h : okFunction W.flat seen a ys y = some x) :
    okFresh seen a = some x ∧ Nameable W x ys y := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true] at h2
  exact ⟨h1, h2.imp_right fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

theorem simple_sort (h : Top E real scope n items seen taken) (hf : W.flat = true) {y : Sexp} {s s' : SortExpr} {T : SmtType}
    (hy : simpleText y = true) (h1 : SmtLib.Syntax.sort y = some s) (h2 : Expands scope s s')
    (h3 : LogosTheories.sort s' = some T) : simple T = true := by
  cases y with
  | expr => contradiction
  | atom a =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp (show SortExpr.name <$> SmtLib.Syntax.symbol a = some s from h1)
    obtain ⟨rfl, x, hx⟩ := symbol_ok ha
    replace h3 := sort_read h3
    simp only [simpleText, hx, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hy
    obtain ⟨hok, hy⟩ := hy
    have hn : Name x := by
      rcases hok with rfl | hok
      · obtain rfl := symbolName_name (by decide) hx
        decide
      · exact (okName_ok hok hx).name
    have name : ∀ {b}, (∀ z, symbolName b = some z → z = x) → LogosTheories.readSort (.name b) = some T → simple T = true := by
      intro b hb h4
      simp only [LogosTheories.readSort, Option.bind_eq_bind, Option.bind_eq_some_iff] at h4
      obtain ⟨z, hz, h4⟩ := h4
      obtain rfl := hb z hz
      split at h4
      all_goals first
        | contradiction
        | (obtain rfl := Option.some.inj h4; rfl)
    rcases h2 with h2 | ⟨-, rfl⟩
    · simp only [SortExpr.expand, hx, Option.bind_eq_bind, Option.bind_some] at h2
      cases hl : scope.lookup x with
      | none =>
        rw [hl] at h2
        obtain rfl := Option.some.inj h2
        exact name (fun z hz => symbolName_name hn hz) h3
      | some d =>
        obtain ⟨m, rfl⟩ := h.flat hf x d hl
        rw [hl] at h2
        obtain rfl := Option.some.inj h2
        simp only [LogosTheories.readSort, Option.some.injEq] at h3
        subst h3
        rfl
    · exact name (fun z hz => Option.some.inj (hz.symm.trans hx)) h3

theorem moves_const (h : Top E real scope n items seen taken) {a x : String} {y : Sexp} {s s' : SortExpr} {T : SmtType}
    {c : LogosTheories.Constant} {i : Item} {k : Nat} (ha : NameOk a x) (hfr : Fresh seen x) (ho : Nameable W x [] y)
    (hu : unquote a = unquote ("|" ++ x ++ "|")) (hok : okSort y = true)
    (h1 : SmtLib.Syntax.sort y = some s) (h2 : Expands scope s s') (h3 : LogosTheories.sort s' = some T)
    (hd : LogosTheories.declare TelosTheories.naming k x T = some (c, i)) :
    Steps E (fun E' => Top E' real scope n ((x, i) :: items) (x :: seen) taken)
      (Telos.Frontend.Elab.command (.expr [.atom "declare-const", .atom (unquote a), conv y]))
        (fun o => ∃ m, o = some m) := by
  rw [command_eq]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans h.now).moves.bindSteps fun s1 h4 => ?_
  dsimp only
  rw [h4, declare_const]
  simp only [bind_assoc, pure_bind]
  refine (yields_readSort h.inside.sorts h.inside.terms y h1 h2 (sort_read h3) hok).moves.bindSteps fun F hF => ?_
  refine moves_symbol h ha hfr (ho.imp_right fun ⟨h5, h6, h7⟩ => ⟨h5, 0, _, F, rfl, .result ?_, h6⟩) hu hF hd
  exact hF ▸ simple_sort h h5 (h7 y (by simp)) h1 h2 h3

theorem funType_asTy : ∀ (Fs : List TypeNode) (F : TypeNode),
    (Telos.Frontend.Elab.funType Fs F).asTy = (Fs.map TypeNode.asTy).foldr .FunType F.asTy
  | [], F => rfl
  | G :: Fs, F => by
    rw [List.map_cons, List.foldr_cons, ← funType_asTy Fs F]
    rfl

theorem yields_sorts (h : Top E real scope n items seen taken) : ∀ {ys : List Sexp} {ss ss' : List SortExpr} {Ts : List SmtType},
    okSorts ys = true → List.Forall₂ (fun x s => SmtLib.Syntax.sort x = some s) ys ss →
    List.Forall₂ (Expands scope) ss ss' → ss'.mapM LogosTheories.sort = some Ts →
    Yields E ((ys.map conv).mapM (Telos.Frontend.Elab.readSort E.commands {})) (fun Fs => Fs.map TypeNode.asTy = Ts)
  | [], _, _, Ts, _, .nil, .nil, h3 => by
    obtain rfl := Option.some.inj h3
    exact yields_pure rfl
  | y :: ys, _, _, Ts, hok, .cons h1 h1', .cons h2 h2', h3 => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h3
    obtain ⟨T, h3, Ts', h3', rfl⟩ := h3
    rw [okSorts, Bool.and_eq_true] at hok
    rw [List.map_cons, List.mapM_cons]
    refine (yields_readSort h.inside.sorts h.inside.terms y h1 h2 (sort_read h3) hok.1).bind fun F hF => ?_
    refine (yields_sorts h hok.2 h1' h2' h3').bind fun Fs hFs => yields_pure ?_
    rw [List.map_cons, hF, hFs]

theorem simple_sorts (h : Top E real scope n items seen taken) (hf : W.flat = true) : ∀ {ys : List Sexp} {ss ss' : List SortExpr}
    {Ts : List SmtType}, (∀ y ∈ ys, simpleText y = true) → List.Forall₂ (fun x s => SmtLib.Syntax.sort x = some s) ys ss →
    List.Forall₂ (Expands scope) ss ss' → ss'.mapM LogosTheories.sort = some Ts →
    (∀ T ∈ Ts, simple T = true) ∧ ys.length = Ts.length
  | [], _, _, Ts, _, .nil, .nil, h3 => by
    obtain rfl := Option.some.inj h3
    exact ⟨by simp, rfl⟩
  | y :: ys, _, _, Ts, hy, .cons h1 h1', .cons h2 h2', h3 => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h3
    obtain ⟨T, h3, Ts', h3', rfl⟩ := h3
    obtain ⟨h4, h5⟩ := simple_sorts h hf (fun z hz => hy z (by simp [hz])) h1' h2' h3'
    exact ⟨List.forall_mem_cons.mpr ⟨simple_sort h hf (hy y (by simp)) h1 h2 h3, h4⟩, by simp [h5]⟩

theorem takes_function : ∀ {Fs : List TypeNode} {F : TypeNode}, (∀ G ∈ Fs, simple G.asTy = true) → simple F.asTy = true →
    Takes Fs.length (Telos.Frontend.Elab.funType Fs F)
  | [], _, _, h => .result h
  | G :: Fs, F, h, h' => .argument (h G (by simp)) (takes_function (fun H hH => h H (by simp [hH])) h')

theorem moves_fun (h : Top E real scope n items seen taken) {a x : String} {ys : List Sexp} {y : Sexp}
    {ss ss' : List SortExpr} {s s' : SortExpr} {Ts : List SmtType} {T : SmtType}
    {c : LogosTheories.Constant} {i : Item} {k : Nat} (ha : NameOk a x) (hfr : Fresh seen x) (ho : Nameable W x ys y)
    (hu : unquote a = unquote ("|" ++ x ++ "|")) (hoks : okSorts ys = true) (hok : okSort y = true)
    (h1 : SmtLib.Syntax.sorts ys = some ss) (h2 : ExpandsAll scope ss ss') (h3 : ss'.mapM LogosTheories.sort = some Ts)
    (h1' : SmtLib.Syntax.sort y = some s) (h2' : Expands scope s s') (h3' : LogosTheories.sort s' = some T)
    (hd : LogosTheories.declare TelosTheories.naming k x (Ts.foldr .FunType T) = some (c, i)) :
    Steps E (fun E' => Top E' real scope n ((x, i) :: items) (x :: seen) taken)
      (Telos.Frontend.Elab.command (.expr [.atom "declare-fun", .atom (unquote a), .expr (ys.map conv), conv y]))
        (fun o => ∃ m, o = some m) := by
  rw [command_eq]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans h.now).moves.bindSteps fun s1 h4 => ?_
  dsimp only
  rw [h4, declare_fun]
  simp only [bind_assoc, pure_bind]
  refine (yields_sorts h hoks (sorts_list h1) (expands_list h2) h3).moves.bindSteps fun Fs hFs => ?_
  refine (yields_readSort h.inside.sorts h.inside.terms y h1' h2' (sort_read h3') hok).moves.bindSteps fun F hF => ?_
  refine moves_symbol h ha hfr (ho.imp_right fun ⟨h5, h6, h7⟩ => ⟨h5, ys.length, _, _, rfl, ?_, h6⟩) hu (by rw [funType_asTy, hFs, hF]) hd
  obtain ⟨h8, h9⟩ := simple_sorts h h5 (fun z hz => h7 z (by simp [hz])) (sorts_list h1) (expands_list h2) h3
  rw [h9, ← hFs, List.length_map]
  exact takes_function (fun G hG => h8 _ (hFs ▸ List.mem_map.mpr ⟨G, hG, rfl⟩)) (hF ▸ simple_sort h h5 (h7 y (by simp)) h1' h2' h3')

theorem moves_logic (h : Top E real scope n items [] taken) (l : String) :
    Steps E (fun E' => Top E' (telosReal l) scope n items [] taken)
      (Telos.Frontend.Elab.command (.expr [.atom "set-logic", .atom l])) (· = none) := by
  rw [command_eq]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans h.now).moves.bindSteps fun s1 h4 => ?_
  dsimp only
  rw [h4, declare_logic]
  simp only [bind_assoc, pure_bind]
  refine Moves.steps (E' := { E with real := telosReal l, commands := E.commands + 1, now := E.commands + 1 }) ?_ ?_
  · refine (moves_modify (E := E) (E' := { E with real := telosReal l }) fun s hs =>
      by exact ⟨hs.globals, hs.commands, rfl, hs.input, hs.sorts, hs.interned, hs.bvars, hs.expansions⟩).bind fun _ _ => ?_
    refine (moves_modify (E := { E with real := telosReal l }) (E' := { E with real := telosReal l, commands := E.commands + 1, now := E.commands + 1 }) fun s hs =>
      by exact ⟨hs.globals, rfl, hs.real, hs.input, hs.sorts, hs.interned, hs.bvars, hs.expansions⟩).bind fun _ _ => (yields_pure rfl).moves
  · exact h.logic _

theorem moves_sort (hl : W.listed = none) (h : Top E real scope n items seen taken) {a x : String} (ha : NameOk a x)
    (hfr : Fresh seen x) (ht : x ∉ atomSorts) :
    Steps E (fun E' => Top E' real ((x, .declared n) :: scope) (n + 1) items (x :: seen) taken)
      (Telos.Frontend.Elab.command (.expr [.atom "declare-sort", .atom (unquote a), .atom "0"])) (· = none) := by
  obtain ⟨h1, h2⟩ := h.sort hfr ht
  refine Moves.steps ?_ h1
  rw [command_eq]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans h.now).moves.bind fun s1 h4 => ?_
  dsimp only
  rw [h4, declare_sort]
  unfold newSort
  simp only [bind_assoc, pure_bind]
  refine (yields_get (P := fun s => s.sorts.size = n) fun s hs => (hs.sorts hl).trans h.count).moves.bind fun s2 h5 => ?_
  rw [h5]
  refine (moves_modify (E := E) (E' := { E with sorts := n + 1 }) fun s hs =>
      by
        exact ⟨hs.globals, hs.commands, hs.real, hs.input, fun _ => by rw [Array.size_push, hs.sorts hl, h.count],
          hs.interned, hs.bvars, hs.expansions⟩).bind fun _ _ => ?_
  have hf := h.fresh ha.name hfr.unseen
  rw [← ha.canon] at hf
  refine (moves_bind (E := { E with sorts := n + 1 }) hf).bind fun _ _ => ?_
  have := moves_next h (o := none) (es := [(canon (unquote a), .sort (.sort (n + 1)))]) (m := n + 1)
    (X := fun _ _ => False) h2
  rw [ha.canon] at this ⊢
  exact this

theorem newSort_eq (x : String) (k : Nat) : newSort x k = (do
    let i ← (do
      let i := (← get).sorts.size + 1
      modify fun st => { st with
        sorts := st.sorts.push (x, []),
        declaredSorts := if k == 0 then st.declaredSorts.push (x, i) else st.declaredSorts }
      pure i : M Nat)
    let _ ← Telos.Frontend.Elab.bind x (if k == 0 then .sort (.sort i) else .sortCons i k)
    pure none) := by
  unfold newSort
  simp only [bind_assoc, pure_bind]

/-- With a list of instances, a declared sort has some number in Telos, and the list has it. -/
theorem moves_family {is : List SmtLib.Syntax.Instance} (hl : W.listed = some is) (h : Top E real scope n items seen taken)
    {a x k : String} {m : Nat} (ha : NameOk a x) (hfr : Fresh seen x) (ht : x ∉ theorySorts)
    (hk : k.toNat? = some m) :
    Steps E (fun E' => Top E' real ((x, .instances (is.filter (·.symbol = x))) :: scope) n items (x :: seen) taken)
      (Telos.Frontend.Elab.command (.expr [.atom "declare-sort", .atom (unquote a), .atom k])) (· = none) := by
  rw [command_eq]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans h.now).moves.bindSteps fun s1 h4 => ?_
  dsimp only
  rw [h4, declare_sort', hk]
  dsimp only
  rw [newSort_eq, bind_assoc]
  have first : Moves E E (do
      let i := (← get).sorts.size + 1
      modify fun st => { st with
        sorts := st.sorts.push (unquote a, []),
        declaredSorts := if m == 0 then st.declaredSorts.push (unquote a, i) else st.declaredSorts }
      pure i : M Nat) fun i => Makes W x (if m == 0 then .sort (.sort i) else .sortCons i m) := by
    intro s hs hw
    refine ⟨⟨hs.globals, hs.commands, hs.real, hs.input, fun h => by rw [hl] at h; contradiction, hs.interned,
      hs.bvars, hs.expansions⟩, ?_⟩
    have h5 := hw.sorts s.sorts.size (unquote a, []) (by simp)
    split
    · rename_i h6
      have h7 := hw.declared s.declaredSorts.size (unquote a, s.sorts.size + 1) (by simp [h6])
      exact .sort (.declared h7 ha.canon)
    · exact .declared h5 ha.canon
  refine first.bindSteps fun i hi => ?_
  simp only [bind_assoc, pure_bind]
  have hf := h.fresh ha.name hfr.unseen
  rw [← ha.canon] at hf
  obtain rfl := h.count
  obtain ⟨h6, h7⟩ := h.family hl hfr ht hi
  refine Moves.steps ((moves_bind hf).bind fun _ _ => ?_) h6
  have := moves_next h (o := none) (es := [(canon (unquote a), if m == 0 then .sort (.sort i) else .sortCons i m)]) (m := E.sorts)
    (X := fun _ _ => False) h7
  rw [ha.canon] at this ⊢
  exact this

/-- Telos numbers its declared sorts itself. So if one is declared, then the list has a declared sort. -/
theorem moves_uncounted {is : List SmtLib.Syntax.Instance} (hl : W.listed = some is) (hi : ∀ i ∈ is, i.block ≠ [])
    (h : Top E real scope n items seen taken) {x k : String} (hk : k.toNat? = some 0) :
    Steps E (fun _ => False) (Telos.Frontend.Elab.command (.expr [.atom "declare-sort", .atom x, .atom k])) (· = none) := by
  rw [command_eq]
  refine (yields_get (P := fun s => s.commands = E.commands) fun s hs => hs.commands.trans h.now).moves.bindSteps fun s1 h4 => ?_
  dsimp only
  rw [h4, declare_sort', hk]
  dsimp only
  rw [newSort_eq, bind_assoc]
  have first : Moves E E (do
      let i := (← get).sorts.size + 1
      modify fun st => { st with
        sorts := st.sorts.push (x, []),
        declaredSorts := if 0 == 0 then st.declaredSorts.push (x, i) else st.declaredSorts }
      pure i : M Nat) fun _ => False := by
    intro s hs hw
    have h5 := hw.declared s.declaredSorts.size (x, s.sorts.size + 1) (by simp)
    obtain ⟨-, i, h6, -, -, -, h7⟩ := (W.fits is hl).listed _ _ _ (.declared h5 rfl)
    unfold SmtLib.Syntax.Instance.sort at h7
    rw [List.isEmpty_eq_false_iff.mpr (hi i h6)] at h7
    obtain ⟨rows, -, h7⟩ := DatatypeSyntax.read_datatype h7
    simp [TypeNode.asTy] at h7
  exact first.bindSteps fun _ hf => hf.elim

end Noesis.TelosCommands
