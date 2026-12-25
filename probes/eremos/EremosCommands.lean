import EremosNames

/-!
# The commands that Eremos runs

Noesis reads the commands of a text one after another, and so does Eremos. If the names stand for
the same things before a declaration, a definition of a sort or an option, then they do after it
(`step_ok`). Or Eremos stops, and answers `unknown` from there on.
-/

namespace Noesis.EremosCommands

set_option autoImplicit false

open Smtm SmtEval
open LogosTheories hiding Builder Related
open EremosLexer (atomOf ofSexp ofSexps ofSexps_eq)
open EremosNodes EremosSorts EremosNames
open EremosTheories (runCommand naming)
open SmtLib (symbolName numeralValue)
open SmtLib.Syntax (SortExpr SortDef SortScope Command expandCommands)
open Eremos (Srt Builder ReadM Script)

/-! ## Noesis -/

/-- Noesis reads the problem `p` from the commands `cs` on. A file that has no names of sorts is
left as it is. -/
def ReadsFrom (scope : SortScope) (n k : Nat) (items : List (String × Item)) (cs : List Command)
    (p : LogosTheories.Problem) : Prop :=
  ∃ cs', (expandCommands [] scope n cs = some cs' ∨
      scope = [] ∧ cs.any Command.bindsSort = false ∧ cs' = cs) ∧
    readCommands naming k items cs' = some p

/-- The logic has integers, or does not say. In others Eremos reads `1` as a real number. -/
def HasIntegers : Command → Prop
  | .setLogic l => ∀ n, symbolName l = some n →
    (["LRA", "NRA", "RDL"].any fun name => n.endsWith name) = false
  | _ => True

/-- The commands that `step_ok` is about. -/
def Simple : Command → Prop
  | .declareConst .. | .declareFun .. | .declareSort .. | .defineSort .. | .setLogic _
  | .setInfo .. | .setOption .. => True
  | _ => False

section

variable {scope : SortScope} {n k : Nat} {items : List (String × Item)} {cs : List Command}
  {p : LogosTheories.Problem}

theorem reads_const {x : String} {s : SortExpr} (h : ReadsFrom scope n k items (.declareConst x s :: cs) p) :
    ∃ s' T name c item p', Expands scope s s' ∧ sort s' = some T ∧ symbolName x = some name ∧
      declare naming k name T = some (c, item) ∧
      ReadsFrom scope n (k + 1) ((name, item) :: items) cs p' ∧ p'.assertions = p.assertions := by
  obtain ⟨cs', hcs, hp⟩ := h
  obtain ⟨s', rest, rfl, he, hrest⟩ : ∃ s' rest, cs' = .declareConst x s' :: rest ∧
      Expands scope s s' ∧ (expandCommands [] scope n cs = some rest ∨
        scope = [] ∧ cs.any Command.bindsSort = false ∧ rest = cs) := by
    rcases hcs with h | ⟨h0, h1, rfl⟩
    · simp only [expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨s', h1, rest, h2, rfl⟩ := h
      exact ⟨s', rest, rfl, .inl h1, .inl h2⟩
    · exact ⟨s, cs, rfl, .inr ⟨h0, rfl⟩, .inr ⟨h0, by simpa [Command.bindsSort] using h1, rfl⟩⟩
  simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨name, hname, hp⟩ := hp
  split at hp
  · contradiction
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hp
  obtain ⟨T, hT, ⟨c, item⟩, hc, p', hp', rfl⟩ := hp
  exact ⟨s', T, name, c, item, p', he, hT, hname, hc, ⟨rest, hrest, hp'⟩, rfl⟩

theorem reads_fun {x : String} {ss : List SortExpr} {s : SortExpr}
    (h : ReadsFrom scope n k items (.declareFun x ss s :: cs) p) :
    ∃ ss' s' Ts T name c item p', ExpandsAll scope ss ss' ∧ Expands scope s s' ∧
      ss'.mapM sort = some Ts ∧ sort s' = some T ∧ symbolName x = some name ∧
      declare naming k name (Ts.foldr .FunType T) = some (c, item) ∧
      ReadsFrom scope n (k + 1) ((name, item) :: items) cs p' ∧ p'.assertions = p.assertions := by
  obtain ⟨cs', hcs, hp⟩ := h
  obtain ⟨ss', s', rest, rfl, hes, he, hrest⟩ : ∃ ss' s' rest, cs' = .declareFun x ss' s' :: rest ∧
      ExpandsAll scope ss ss' ∧ Expands scope s s' ∧ (expandCommands [] scope n cs = some rest ∨
        scope = [] ∧ cs.any Command.bindsSort = false ∧ rest = cs) := by
    rcases hcs with h | ⟨h0, h1, rfl⟩
    · simp only [expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨ss', h1, s', h2, rest, h3, rfl⟩ := h
      exact ⟨ss', s', rest, rfl, .inl h1, .inl h2, .inl h3⟩
    · exact ⟨ss, s, cs, rfl, .inr ⟨h0, rfl⟩, .inr ⟨h0, rfl⟩,
        .inr ⟨h0, by simpa [Command.bindsSort] using h1, rfl⟩⟩
  simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨name, hname, hp⟩ := hp
  split at hp
  · contradiction
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hp
  obtain ⟨Ts, hTs, T, hT, ⟨c, item⟩, hc, p', hp', rfl⟩ := hp
  exact ⟨ss', s', Ts, T, name, c, item, p', hes, he, hTs, hT, hname, hc, ⟨rest, hrest, hp'⟩, rfl⟩

/-- An option changes nothing. -/
theorem reads_skip {c : Command} (hs : c.bindsSort = false)
    (he : ∀ scope n, expandCommands [] scope n (c :: cs) =
      (expandCommands [] scope n cs).bind fun rest => some (c :: rest))
    (hr : ∀ rest, readCommands naming k items (c :: rest) = readCommands naming k items rest)
    (h : ReadsFrom scope n k items (c :: cs) p) : ReadsFrom scope n k items cs p := by
  obtain ⟨cs', hcs, hp⟩ := h
  rcases hcs with h | ⟨h0, h1, rfl⟩
  · rw [he, Option.bind_eq_some_iff] at h
    obtain ⟨rest, h, h'⟩ := h
    obtain rfl := Option.some.inj h'
    exact ⟨rest, .inl h, (hr _).symm.trans hp⟩
  · exact ⟨cs, .inr ⟨h0, by simpa [hs] using h1, rfl⟩, (hr _).symm.trans hp⟩

theorem reads_sort {x : String} {arity : Nat}
    (h : ReadsFrom scope n k items (.declareSort x arity :: cs) p) (ha : arity = 0) :
    ∃ name, symbolName x = some name ∧
      ReadsFrom ((name, .declared n) :: scope) (n + 1) k items cs p := by
  obtain ⟨cs', hcs, hp⟩ := h
  rcases hcs with h | ⟨-, h1, -⟩
  · simp only [expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨name, hname, h⟩ := h
    split at h
    · contradiction
    simp only [ha, List.not_mem_nil, false_implies, implies_true, and_self, ite_true] at h
    exact ⟨name, hname, cs', .inl h, hp⟩
  · simp [Command.bindsSort] at h1

theorem reads_defineSort {x : String} {s : SortExpr}
    (h : ReadsFrom scope n k items (.defineSort x [] s :: cs) p) :
    ∃ name s', symbolName x = some name ∧ s.expand scope = some s' ∧
      ReadsFrom ((name, .defined [] s') :: scope) n k items cs p := by
  obtain ⟨cs', hcs, hp⟩ := h
  rcases hcs with h | ⟨-, h1, -⟩
  · simp only [expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff, List.mapM_nil,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨name, hname, _, rfl, h⟩ := h
    split at h
    · contradiction
    simp only [Option.bind_eq_some_iff, List.map_nil, List.nil_append] at h
    obtain ⟨s', hs, h⟩ := h
    exact ⟨name, s', hname, hs, cs', .inl h, hp⟩
  · simp [Command.bindsSort] at h1

end

/-! ## Eremos -/

theorem runCommand_inl {s s' : Script} {t : Eremos.Sexp} (h : runCommand s t = .ok (.inl s')) :
    ∃ out, s.step t = .continue s' out := by
  unfold runCommand at h
  split at h
  · split at h <;> cases h
  · split at h
    · contradiction
    · contradiction
    · rename_i s1 out he
      obtain rfl := Sum.inl.inj (Except.ok.inj h)
      exact ⟨out, he⟩

theorem read_continue {α : Type} {s s' : Script} {action : ReadM α}
    {next : α → Script → Script.Outcome} {out : List String} (hb : s.blocked = none)
    (h : s.read action next = .continue s' out) : s'.blocked.isSome ∨ ∃ a b',
      action s.builder = .ok (a, b') ∧
        next a { s with builder := b', last := none } = .continue s' out := by
  unfold Script.read at h
  rw [hb] at h
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i a b' ha
    exact .inr ⟨a, b', ha, by rw [hb]; exact h⟩
  · contradiction
  · obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h
    exact .inl rfl

/-- The same for something that only changes the builder. -/
theorem read_done {s s' : Script} {action : ReadM Unit} {out : List String} (hb : s.blocked = none)
    (h : s.read action (fun _ s => s.done) = .continue s' out) : s'.blocked.isSome ∨
      ∃ b', action s.builder = .ok ((), b') ∧ s' = { s with builder := b', last := none } := by
  rcases read_continue hb h with h | ⟨_, b', ha, h⟩
  · exact .inl h
  · exact .inr ⟨b', ha, (Script.Outcome.continue.inj h).1.symm⟩

/-- What is true after a command that asserts nothing. -/
structure After (s s' : Script) (cs : List Command) (p : LogosTheories.Problem) : Prop where
  state : ∃ scope n k items p', ReadsFrom scope n k items cs p' ∧ p'.assertions = p.assertions ∧
    Agree scope n items s'.builder
  nodes : s'.builder.nodes = s.builder.nodes
  asserts : s'.asserts = s.asserts
  blocked : s'.blocked = none

/-! ## One command -/

/-- How Eremos sees the name that a command declares. -/
theorem name_cases {a a' : String} (h : SmtLib.Syntax.symbol a = some a') :
    a' = a ∧ ∃ n, symbolName a = some n ∧ (atomOf a.toList = .symbol n ∨ atomOf a.toList = .reserved n) := by
  obtain ⟨rfl, n, hn⟩ := symbol_ok h
  exact ⟨rfl, n, hn, (atomOf_symbol hn).imp_right And.left⟩

theorem atomOf_keyword {a : String} (h : a.startsWith ":" = true) :
    atomOf a.toList = .keyword a := by
  rw [String.startsWith_string_iff] at h
  obtain ⟨cs, hcs⟩ := h
  have hl : a.toList = ':' :: cs := hcs.symm
  have ha : String.ofList (':' :: cs) = a := by rw [← hl]; simp
  rw [hl]
  simp [atomOf, ha]

-- With this off, Lean evaluates the long `match` of `Script.command` down to one comparison.
set_option smartUnfolding false in
theorem step_option (s : Script) (k : String) (t : Eremos.Sexp) :
    s.step (.list [.reserved "set-option", .keyword k, t]) = s.block "global declarations" ∨
      s.step (.list [.reserved "set-option", .keyword k, t]) = s.done := by
  change s.command "set-option" [.keyword k, t] = _ ∨ s.command "set-option" [.keyword k, t] = _
  by_cases hk : k = ":global-declarations"
  · subst hk
    cases t with
    | symbol v =>
      by_cases hv : v = "true"
      · subst hv; exact .inl rfl
      · exact .inr (dite_eq_right (c := v = "true") hv)
    | _ => exact .inr rfl
  · exact .inr (dite_eq_right (c := k = ":global-declarations") hk)

/-- **A declaration, a definition of a sort or an option means the same for both.** -/
theorem step_ok {scope : SortScope} {n k : Nat} {items : List (String × Item)} {x : Sexp}
    {c : Command} {cs : List Command} {p : LogosTheories.Problem} {s s' : Script}
    (hx : SmtLib.Syntax.command x = some c) (hc : Simple c) (hi : HasIntegers c)
    (hp : ReadsFrom scope n k items (c :: cs) p) (hr : Agree scope n items s.builder)
    (hb : s.blocked = none) (h : runCommand s (ofSexp x) = .ok (.inl s')) :
    s'.blocked.isSome ∨ After s s' cs p := by
  replace h := runCommand_inl h
  obtain ⟨out, h⟩ := h
  -- An option that Eremos ignores.
  have skip : ∀ s1 : Script, ReadsFrom scope n k items cs p → s1.builder = s.builder →
      s1.asserts = s.asserts → s1.blocked = none → s1.done = .continue s' out →
      s'.blocked.isSome ∨ After s s' cs p := by
    intro s1 hp h1 h2 h3 h4
    obtain rfl := (Script.Outcome.continue.inj h4).1
    exact .inr ⟨⟨scope, n, k, items, p, hp, rfl, h1 ▸ hr⟩, by rw [h1], h2, h3⟩
  unfold SmtLib.Syntax.command at hx
  split at hx
  · -- `declare-const`
    rename_i a y
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨a', ha, e, hy, rfl⟩ := hx
    obtain ⟨rfl, name, hn, hat⟩ := name_cases ha
    obtain ⟨e', T, name', c, item, p', he, hT, hn', hd, hp', heq⟩ := reads_const hp
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    simp only [ofSexp, ofSexps] at h
    rcases hat with hat | hat <;> rw [hat] at h
    · rcases read_done hb h with h | ⟨b', ha', rfl⟩
      · exact .inl h
      · obtain ⟨h1, h2⟩ := EremosNames.declare_ok (xs := []) (ss := []) (ss' := []) hr rfl (.inl rfl) rfl hy he
          hT hd ha'
        exact .inr ⟨⟨_, _, _, _, p', hp', heq, h1⟩, h2, rfl, hb⟩
    · contradiction
  · -- `declare-fun`
    rename_i a ys y
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨a', ha, es, hys, e, hy, rfl⟩ := hx
    obtain ⟨rfl, name, hn, hat⟩ := name_cases ha
    obtain ⟨es', e', Ts, T, name', c, item, p', hes, he, hTs, hT, hn', hd, hp', heq⟩ := reads_fun hp
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    simp only [ofSexp, ofSexps] at h
    rcases hat with hat | hat <;> rw [hat] at h
    · rcases read_done hb h with h | ⟨b', ha', rfl⟩
      · exact .inl h
      · obtain ⟨h1, h2⟩ := EremosNames.declare_ok hr hys hes hTs hy he hT hd ha'
        exact .inr ⟨⟨_, _, _, _, p', hp', heq, h1⟩, h2, rfl, hb⟩
    · contradiction
  · -- `declare-sort`
    rename_i a m
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨a', ha, arity, hm, rfl⟩ := hx
    obtain ⟨rfl, name, hn, hat⟩ := name_cases ha
    simp only [ofSexp, ofSexps, atomOf_numeral hm] at h
    have stop : s.block "declare-sort" = .continue s' out → s'.blocked.isSome ∨ After s s' cs p := by
      intro h
      obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h
      left
      simp [hb]
    rcases hat with hat | hat <;> rw [hat] at h
    · cases arity with
      | zero =>
        obtain ⟨name', hn', hp'⟩ := reads_sort hp rfl
        obtain rfl := Option.some.inj (hn.symm.trans hn')
        rcases read_done hb h with h | ⟨b', ha', rfl⟩
        · exact .inl h
        · obtain ⟨h1, h2⟩ := declareSort_ok hr ha'
          exact .inr ⟨⟨_, _, _, _, p, hp', rfl, h1⟩, h2, rfl, hb⟩
      | succ m => exact stop h
    · exact stop h
  · -- `define-sort`
    rename_i a ps y
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨a', ha, params, hps, e, hy, rfl⟩ := hx
    obtain ⟨rfl, name, hn, hat⟩ := name_cases ha
    simp only [ofSexp, ofSexps] at h
    cases ps with
    | nil =>
      obtain rfl := Option.some.inj hps
      obtain ⟨name', e', hn', he, hp'⟩ := reads_defineSort hp
      obtain rfl := Option.some.inj (hn.symm.trans hn')
      rcases hat with hat | hat <;> rw [hat] at h
      · rcases read_done hb h with h | ⟨b', ha', rfl⟩
        · exact .inl h
        · obtain ⟨h1, h2⟩ := defineSort_ok hr hy he ha'
          exact .inr ⟨⟨_, _, _, _, p, hp', rfl, h1⟩, h2, rfl, hb⟩
      · obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h
        left
        simp [hb]
    | cons q ps =>
      left
      rcases hat with hat | hat <;> rw [hat] at h <;>
        (obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h; simp [hb])
  · -- `declare-datatype`
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨_, _, rfl⟩ := hx
    exact hc.elim
  · -- `declare-datatypes`
    split at hx
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact hc.elim
    · contradiction
  · -- `define-const`
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hx
    exact hc.elim
  · -- `define-fun`
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hx
    exact hc.elim
  · -- `assert`
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact hc.elim
  · -- `set-logic`
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨rfl, name, hn, hat⟩ := name_cases hl
    simp only [ofSexp, ofSexps] at h
    have hp := reads_skip rfl (fun _ _ => rfl) (fun _ => rfl) hp
    rcases hat with hat | hat <;> rw [hat] at h
    · refine skip { s with builder := { s.builder with
        realNumerals := ["LRA", "NRA", "RDL"].any fun l => name.endsWith l } } hp ?_ rfl hb h
      rw [hi name hn, ← hr.numerals]
    · contradiction
  · -- `set-info` without a value
    split at hx
    · rename_i hk
      obtain rfl := Option.some.inj hx
      simp only [ofSexp, ofSexps, atomOf_keyword hk] at h
      exact skip s (reads_skip rfl (fun _ _ => rfl) (fun _ => rfl) hp) rfl rfl hb h
    · contradiction
  · -- `set-info`
    split at hx
    · rename_i hk
      obtain rfl := Option.some.inj hx
      simp only [ofSexp, ofSexps, atomOf_keyword hk] at h
      exact skip s (reads_skip rfl (fun _ _ => rfl) (fun _ => rfl) hp) rfl rfl hb h
    · contradiction
  · -- `set-option`
    split at hx
    · rename_i hk
      obtain rfl := Option.some.inj hx
      have hp := reads_skip rfl (fun _ _ => rfl) (fun _ => rfl) hp
      simp only [ofSexp, ofSexps, atomOf_keyword hk] at h
      rcases step_option s _ (ofSexp _) with h' | h'
      · obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj (h'.symm.trans h)
        left
        simp [hb]
      · exact skip s hp rfl rfl hb (h'.symm.trans h)
    · contradiction
  · -- `check-sat`
    obtain rfl := Option.some.inj hx
    exact hc.elim
  · -- `exit`
    obtain rfl := Option.some.inj hx
    exact hc.elim
  · contradiction

/-! ## The whole text -/

/-- `F'` is `F` without the names of `scope`. -/
def ExpandsTerm (scope : SortScope) (F F' : SmtLib.Syntax.Expr) : Prop :=
  F.expand scope = some F' ∨ scope = [] ∧ F' = F

/-- **This is not proved yet:** an assertion that both read has the same term. -/
def AssertionsAgree : Prop :=
  ∀ {scope : SortScope} {n : Nat} {items : List (String × Item)} {b b' : Builder} {x : Sexp}
    {F F' : SmtLib.Syntax.Expr} {r : Read} {a : Nat}, Agree scope n items b →
    SmtLib.Syntax.term x = some F → ExpandsTerm scope F F' →
    readAssertion { items } F' = some r → r.sort = .Bool →
    Eremos.Reader.readAssertion (ofSexp x) b = .ok (a, b') →
    Agree scope n items b' ∧ Adds b b' ∧ a < b'.nodes.size ∧ term b'.nodes a = r.term

/-- The commands that the theorem below is about. Datatypes and definitions are still missing. -/
def Covered (c : Command) : Prop :=
  (Simple c ∧ HasIntegers c) ∨ (∃ F, c = .assertion F) ∨ c = .checkSat

theorem reads_assertion {scope : SortScope} {n k : Nat} {items : List (String × Item)}
    {cs : List Command} {p : LogosTheories.Problem} {F : SmtLib.Syntax.Expr}
    (h : ReadsFrom scope n k items (.assertion F :: cs) p) : ∃ F' r p',
      ExpandsTerm scope F F' ∧ readAssertion { items } F' = some r ∧ r.sort = .Bool ∧
      ReadsFrom scope n k items cs p' ∧ p.assertions = r.term :: p'.assertions := by
  obtain ⟨cs', hcs, hp⟩ := h
  obtain ⟨F', rest, rfl, he, hrest⟩ : ∃ F' rest, cs' = .assertion F' :: rest ∧
      ExpandsTerm scope F F' ∧ (expandCommands [] scope n cs = some rest ∨
        scope = [] ∧ cs.any Command.bindsSort = false ∧ rest = cs) := by
    rcases hcs with h | ⟨h0, h1, rfl⟩
    · simp only [expandCommands, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨F', h1, rest, h2, rfl⟩ := h
      exact ⟨F', rest, rfl, .inl h1, .inl h2⟩
    · exact ⟨F, cs, rfl, .inr ⟨h0, rfl⟩, .inr ⟨h0, by simpa [Command.bindsSort] using h1, rfl⟩⟩
  simp only [readCommands, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨r, hr, hp⟩ := hp
  split at hp
  · contradiction
  rename_i hs
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  exact ⟨F', r, p', he, hr, Classical.not_not.mp hs, ⟨rest, hrest, hp'⟩, rfl⟩

theorem step_assert (s : Script) (t : Eremos.Sexp) :
    s.step (.list [.reserved "assert", t]) =
      s.read (Eremos.Reader.readAssertion t) fun a s => Script.done { s with asserts := s.asserts.push a } := rfl

theorem agree_start : Agree [] 0 [] EremosTheories.start.builder where
  good := by
    constructor <;> simp [EremosTheories.start, Ordered]
  sorts := ⟨rfl, fun x => by simpa [EremosTheories.start] using .none, by simp⟩
  names := by simp [EremosTheories.start]
  known := by simp
  theory := by simp [EremosTheories.start]
  checking := rfl
  numerals := rfl

theorem command_assertion {x : Sexp} {F : SmtLib.Syntax.Expr}
    (hx : SmtLib.Syntax.command x = some (.assertion F)) :
    ∃ y, SmtLib.Syntax.term y = some F ∧ x = .expr [.atom "assert", y] := by
  unfold SmtLib.Syntax.command at hx
  split at hx
  all_goals first
    | (obtain ⟨F', hF, h⟩ := Option.map_eq_some_iff.mp hx
       obtain rfl := Command.assertion.inj h
       exact ⟨_, hF, rfl⟩)
    | (split at hx <;> simp at hx <;> done)
    | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Option.map_eq_map, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at hx)

theorem read_blocked {α : Type} {s s' : Script} {action : ReadM α}
    {next : α → Script → Script.Outcome} {out : List String} (hb : s.blocked.isSome)
    (h : s.read action next = .continue s' out) : s'.blocked.isSome := by
  unfold Script.read at h
  rw [ite_eq_left hb] at h
  obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h
  exact hb

theorem block_blocked {s s' : Script} {what : String} {out : List String}
    (h : s.block what = .continue s' out) : s'.blocked.isSome := by
  obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h
  cases s.blocked <;> rfl

/-- Once Eremos has stopped, it never asks its engines. -/
theorem stays_blocked {x : Sexp} {c : Command} {s s' : Script}
    (hx : SmtLib.Syntax.command x = some c) (hc : Covered c) (hb : s.blocked.isSome)
    (h : runCommand s (ofSexp x) = .ok (.inl s')) : s'.blocked.isSome := by
  replace h := runCommand_inl h
  obtain ⟨out, h⟩ := h
  have done : ∀ {s1 : Script}, s1.blocked = s.blocked → s1.done = .continue s' out →
      s'.blocked.isSome := by
    intro s1 h1 h
    obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h
    rw [h1]; exact hb
  unfold SmtLib.Syntax.command at hx
  split at hx
  all_goals try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Option.map_eq_map, Option.map_eq_some_iff] at hx
  · -- `declare-const`
    obtain ⟨_, ha, _, _, -⟩ := hx
    obtain ⟨rfl, name, -, hat⟩ := name_cases ha
    simp only [ofSexp, ofSexps] at h
    rcases hat with hat | hat <;> rw [hat] at h
    · exact read_blocked hb h
    · contradiction
  · -- `declare-fun`
    obtain ⟨_, ha, _, _, _, _, -⟩ := hx
    obtain ⟨rfl, name, -, hat⟩ := name_cases ha
    simp only [ofSexp, ofSexps] at h
    rcases hat with hat | hat <;> rw [hat] at h
    · exact read_blocked hb h
    · contradiction
  · -- `declare-sort`
    obtain ⟨_, ha, arity, hm, -⟩ := hx
    obtain ⟨rfl, name, -, hat⟩ := name_cases ha
    simp only [ofSexp, ofSexps, atomOf_numeral hm] at h
    rcases hat with hat | hat <;> rw [hat] at h
    · cases arity with
      | zero => exact read_blocked hb h
      | succ m => exact block_blocked h
    · exact block_blocked h
  · -- `define-sort`
    rename_i ps _
    obtain ⟨_, ha, _, _, _, _, -⟩ := hx
    obtain ⟨rfl, name, -, hat⟩ := name_cases ha
    simp only [ofSexp, ofSexps] at h
    rcases hat with hat | hat <;> rw [hat] at h
    · cases ps with
      | nil => exact read_blocked hb h
      | cons p ps => exact block_blocked h
    · exact block_blocked h
  · -- `declare-datatype`
    obtain ⟨_, _, rfl⟩ := hx
    simp [Covered, Simple] at hc
  · -- `declare-datatypes`
    split at hx
    · simp only [Option.map_eq_some_iff] at hx
      obtain ⟨_, _, rfl⟩ := hx
      simp [Covered, Simple] at hc
    · contradiction
  · -- `define-const`
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hx
    simp [Covered, Simple] at hc
  · -- `define-fun`
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hx
    simp [Covered, Simple] at hc
  · -- `assert`
    exact read_blocked hb ((step_assert s _).symm.trans h)
  · -- `set-logic`
    obtain ⟨l, hl, -⟩ := hx
    obtain ⟨rfl, name, -, hat⟩ := name_cases hl
    simp only [ofSexp, ofSexps] at h
    rcases hat with hat | hat <;> rw [hat] at h
    · obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h
      exact hb
    · contradiction
  · -- `set-info` without a value
    split at hx
    · rename_i hk
      simp only [ofSexp, ofSexps, atomOf_keyword hk] at h
      exact done rfl h
    · contradiction
  · -- `set-info`
    split at hx
    · rename_i hk
      simp only [ofSexp, ofSexps, atomOf_keyword hk] at h
      exact done rfl h
    · contradiction
  · -- `set-option`
    split at hx
    · rename_i hk
      simp only [ofSexp, ofSexps, atomOf_keyword hk] at h
      rcases step_option s _ (ofSexp _) with h' | h'
      · exact block_blocked (h'.symm.trans h)
      · exact done rfl (h'.symm.trans h)
    · contradiction
  · -- `check-sat`
    obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h
    exact hb
  · contradiction
  · contradiction

theorem command_check {x : Sexp} (hx : SmtLib.Syntax.command x = some .checkSat) :
    x = .expr [.atom "check-sat"] := by
  unfold SmtLib.Syntax.command at hx
  split at hx
  all_goals first
    | rfl
    | (split at hx <;> simp at hx <;> done)
    | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Option.map_eq_map, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at hx)

theorem problemOf_cons {s : Script} {t : Eremos.Sexp} {ts : List Eremos.Sexp} {q : Eremos.Problem}
    (h : EremosTheories.problemOf s (t :: ts) = .ok q) : runCommand s t = .ok (.inr q) ∨
      ∃ s', runCommand s t = .ok (.inl s') ∧ EremosTheories.problemOf s' ts = .ok q := by
  rw [EremosTheories.problemOf] at h
  split at h
  · contradiction
  · rename_i hr
    exact .inl (hr.trans (congrArg _ (congrArg _ (Except.ok.inj h))))
  · rename_i s' hr
    exact .inr ⟨s', hr, h⟩

/-- Eremos asks its engines at `check-sat`, if it has not stopped. -/
theorem runCommand_inr {s : Script} {t : Eremos.Sexp} {q : Eremos.Problem}
    (h : runCommand s t = .ok (.inr q)) : t = .list [.reserved "check-sat"] ∧ s.blocked = none ∧
      q = Eremos.Reader.problem s.builder s.asserts := by
  unfold runCommand at h
  split at h
  · split at h
    · contradiction
    · rename_i hb
      exact ⟨rfl, hb, (Sum.inr.inj (Except.ok.inj h)).symm⟩
  · split at h <;> cases h

theorem runCommand_check {s s' : Script} :
    runCommand s (.list [.reserved "check-sat"]) ≠ .ok (.inl s') := by
  intro h
  unfold runCommand at h
  simp only at h
  split at h <;> cases h

theorem problem_cons {x : Sexp} {xs : List Sexp} {cs : List Command}
    (h : SmtLib.Syntax.problem (x :: xs) = some cs) : ∃ c, SmtLib.Syntax.command x = some c ∧
      (c = .checkSat ∧ cs = [.checkSat] ∨
        c ≠ .checkSat ∧ ∃ rest, SmtLib.Syntax.problem xs = some rest ∧ cs = c :: rest) := by
  simp only [SmtLib.Syntax.problem, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  split at h
  · exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · contradiction
  · rename_i hne _
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨rest, hrest, rfl⟩ := h
    exact .inr ⟨hne, rest, hrest, rfl⟩

theorem problemOf_blocked : ∀ {xs : List Sexp} {cs : List Command} {s : Script} {q : Eremos.Problem},
    SmtLib.Syntax.problem xs = some cs → (∀ c ∈ cs, Covered c) → s.blocked.isSome →
    EremosTheories.problemOf s (xs.map ofSexp) ≠ .ok q := by
  intro xs
  induction xs with
  | nil => intro cs s q hx; contradiction
  | cons x xs ih =>
    intro cs s q hx hc hb h
    rcases problemOf_cons h with h | ⟨s', h, h'⟩
    · rw [(runCommand_inr h).2.1] at hb
      contradiction
    · obtain ⟨c, hxc, ⟨rfl, -⟩ | ⟨-, rest, hrest, rfl⟩⟩ := problem_cons hx
      · obtain rfl := command_check hxc
        exact absurd h runCommand_check
      · exact ih hrest (fun c h => hc c (by simp [h]))
          (stays_blocked hxc (hc c (by simp)) hb h) h'

/-- **Eremos solves the terms that Noesis reads**, given that single assertions agree. -/
theorem problemOf_ok (ht : AssertionsAgree) : ∀ {xs : List Sexp} {cs : List Command}
    {scope : SortScope} {n k : Nat} {items : List (String × Item)} {p : LogosTheories.Problem}
    {s : Script} {q : Eremos.Problem}, SmtLib.Syntax.problem xs = some cs →
    (∀ c ∈ cs, Covered c) → ReadsFrom scope n k items cs p → Agree scope n items s.builder →
    s.blocked = none → (∀ a ∈ s.asserts, a < s.builder.nodes.size) →
    EremosTheories.problemOf s (xs.map ofSexp) = .ok q →
    q.asserts.toList.map q.term = s.asserts.toList.map (term s.builder.nodes) ++ p.assertions := by
  intro xs
  induction xs with
  | nil => intro cs scope n k items p s q hx; contradiction
  | cons x xs ih =>
    intro cs scope n k items p s q hx hc hp hr hb ha h
    obtain ⟨c, hxc, ⟨rfl, rfl⟩ | ⟨hne, rest, hrest, rfl⟩⟩ := problem_cons hx
    · obtain rfl := command_check hxc
      have hp' : p.assertions = [] := by
        obtain ⟨cs', hcs, hp⟩ := hp
        obtain rfl : cs' = [.checkSat] := by
          rcases hcs with h | ⟨-, -, rfl⟩
          · simpa [expandCommands] using h.symm
          · rfl
        obtain rfl := Option.some.inj hp
        rfl
      rcases problemOf_cons h with h | ⟨s', h, -⟩
      · obtain ⟨-, -, rfl⟩ := runCommand_inr h
        rw [hp', List.append_nil]
        exact problem_terms hr.good ha
      · exact absurd h runCommand_check
    · have hc' : ∀ c ∈ rest, Covered c := fun c h => hc c (by simp [h])
      rcases problemOf_cons h with h | ⟨s', h, h'⟩
      · refine absurd ?_ hne
        have hx := (runCommand_inr h).1
        cases x with
        | atom a => rw [ofSexp] at hx; exact absurd hx (atomOf_list _)
        | expr ys =>
          rw [ofSexp, ofSexps_eq] at hx
          have hx := Eremos.Sexp.list.inj hx
          rcases ys with _ | ⟨y, _ | _⟩ <;> simp at hx
          obtain rfl := ofSexp_reserved hx
          exact (Option.some.inj hxc).symm
      · rcases hc c (by simp) with ⟨h1, h2⟩ | ⟨F, rfl⟩ | rfl
        · rcases step_ok hxc h1 h2 hp hr hb h with hs | hs
          · exact absurd h' (problemOf_blocked hrest hc' hs)
          · obtain ⟨⟨scope', n', k', items', p', hp', heq, hr'⟩, hn, hsa, hb'⟩ := hs
            have := ih hrest hc' hp' hr' hb' (by rw [hsa, hn]; exact ha) h'
            rw [this, hsa, hn, heq]
        · obtain ⟨F', r, p', he, hF, hs, hp', heq⟩ := reads_assertion hp
          -- What Eremos does with the assertion.
          obtain ⟨y, hy, rfl⟩ : ∃ y, SmtLib.Syntax.term y = some F ∧
              x = .expr [.atom "assert", y] := command_assertion hxc
          obtain ⟨out, h⟩ := runCommand_inl h
          replace h := (step_assert s (ofSexp y)).symm.trans h
          rcases read_continue hb h with hs | ⟨a, b', hact, h⟩
          · exact absurd h' (problemOf_blocked hrest hc' hs)
          · obtain ⟨h1, h2, h3, h4⟩ := ht hr hy he hF hs hact
            obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h
            have := ih hrest hc' hp' h1 hb (s := { s with
              builder := b', last := none, asserts := s.asserts.push a }) ?_ h'
            · rw [this, heq]
              simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil,
                List.append_assoc, List.singleton_append, h4]
              congr 1
              exact List.map_congr_left fun a hm =>
                term_grows h2.nodes hr.good.ordered a (ha a (Array.mem_toList_iff.mp hm))
            · intro a' hm
              rcases Array.mem_push.mp hm with hm | rfl
              · exact Nat.lt_of_lt_of_le (ha a' hm) h2.nodes.size
              · exact h3
        · exact absurd rfl hne

/-- **Eremos solves the terms that Noesis reads in the text**, given that single assertions
agree. The text has only the commands that are covered so far. -/
theorem readProblem?_terms (ht : AssertionsAgree) {text : String} {p : LogosTheories.Problem}
    {q : Eremos.Problem} (hp : readProblem naming text = some p)
    (hc : ∀ xs cs, Lexer.readText .problem text = some xs → SmtLib.Syntax.problem xs = some cs →
      ∀ c ∈ cs, Covered c)
    (h : EremosTheories.readProblem? text = .ok q) :
    EremosTheories.termsOf q = p.assertions := by
  simp only [readProblem, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨xs, hxs, cs, hcs, cs', he, p', hp, h'⟩ := hp
  split at h'
  · obtain rfl := Option.some.inj h'
    have hread : ReadsFrom [] 0 0 [] cs p' := by
      refine ⟨cs', ?_, hp⟩
      unfold SmtLib.Syntax.expandSorts at he
      split at he
      · split at he
        · exact .inl he
        · contradiction
      · rename_i hb
        exact .inr ⟨rfl, by simpa using hb, (Option.some.inj he).symm⟩
    exact problemOf_ok ht hcs (hc xs cs hxs hcs) hread agree_start rfl (by simp [EremosTheories.start])
      (EremosTheories.readProblem?_ok (Lexer.readText_iff.mp hxs) h)
  · contradiction

end Noesis.EremosCommands
