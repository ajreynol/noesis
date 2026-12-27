import EremosAssertions
import EremosBlockCommands

/-!
# The commands that Eremos runs

Noesis reads the commands of a text one after another, and so does Eremos. If the names stand for
the same things before a declaration, a definition of a sort or an option, then they do after it
(`step_ok`). Or Eremos stops, and answers `unknown` from there on. With the theorem on assertions
this gives `readProblem?_terms`: **Eremos solves the terms that Noesis reads in the text.**
-/

namespace Noesis.EremosCommands

set_option autoImplicit false

open Smtm SmtEval
open LogosTheories hiding Builder Related
open EremosLexer (atomOf ofSexp ofSexps ofSexps_eq)
open EremosNodes EremosSorts EremosNames EremosSyntax ReaderSyntax
open EremosTheories (runCommand naming)
open SmtLib (symbolName numeralValue)
open SmtLib.Syntax (SortExpr SortDef SortScope Command expandCommands
  readNumerals realLogic)
open Eremos (Srt Builder ReadM Script)

/-! ## Noesis -/

/-- Noesis and Eremos agree on whether numerals are reals in the logic. Eremos looks only at the end
of the name, so it reads integers in `QF_NRAT`. -/
def SameLogic : Command → Prop
  | .setLogic l => ∀ n, symbolName l = some n →
    (["LRA", "NRA", "RDL"].any fun x => n.endsWith x) = realLogic l
  | _ => True

/-- The commands that `step_ok` is about. Logos writes a name with bars or with a dot in front in
another way than Eremos, so datatypes with such a name are left out. -/
def Simple : Command → Prop
  | .declareDatatypes block => ∀ d ∈ block, ∀ name, symbolName d.name = some name → EremosBlocks.PlainName name
  | .declareConst .. | .declareFun .. | .declareSort .. | .defineSort .. | .setLogic _
  | .setInfo .. | .setOption .. => True
  | _ => False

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
  state : ∃ real scope n k items p', ReadsFrom naming real scope n k items cs p' ∧ p'.assertions = p.assertions ∧
    Agree real scope n items s'.builder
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

theorem datatype_name {a : String} {arity : Nat} {y : Sexp} {d : SmtLib.Syntax.Datatype}
    (h : SmtLib.Syntax.datatype a arity y = some d) : d.name = a ∧ ∃ name, symbolName a = some name := by
  unfold SmtLib.Syntax.datatype at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨a', ha, _, -, rfl⟩ := h
      obtain ⟨rfl, name, hn⟩ := symbol_ok ha
      exact ⟨rfl, name, hn⟩
    · contradiction
  · split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨a', ha, _, -, rfl⟩ := h
      obtain ⟨rfl, name, hn⟩ := symbol_ok ha
      exact ⟨rfl, name, hn⟩
    · contradiction
  · contradiction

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
theorem step_ok {real : Bool} {scope : SortScope} {n k : Nat} {items : List (String × Item)} {x : Sexp}
    {c : Command} {cs : List Command} {p : LogosTheories.Problem} {s s' : Script}
    (hx : SmtLib.Syntax.command x = some c) (hc : Simple c) (hi : SameLogic c)
    (hp : ReadsFrom naming real scope n k items (c :: cs) p) (hr : Agree real scope n items s.builder)
    (hbar : Barless x) (hb : s.blocked = none) (h : runCommand s (ofSexp x) = .ok (.inl s')) :
    s'.blocked.isSome ∨ After s s' cs p := by
  replace h := runCommand_inl h
  obtain ⟨out, h⟩ := h
  -- An option that Eremos ignores.
  have skip : ∀ s1 : Script, ReadsFrom naming real scope n k items cs p → s1.builder = s.builder →
      s1.asserts = s.asserts → s1.blocked = none → s1.done = .continue s' out →
      s'.blocked.isSome ∨ After s s' cs p := by
    intro s1 hp h1 h2 h3 h4
    obtain rfl := (Script.Outcome.continue.inj h4).1
    exact .inr ⟨⟨real, scope, n, k, items, p, hp, rfl, h1 ▸ hr⟩, by rw [h1], h2, h3⟩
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
          hT ((hbar.mem (.tail _ (.head _))).atom hn) hd ha'
        exact .inr ⟨⟨_, _, _, _, _, p', hp', heq, h1⟩, h2, rfl, hb⟩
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
      · obtain ⟨h1, h2⟩ := EremosNames.declare_ok hr hys hes hTs hy he hT
          ((hbar.mem (.tail _ (.head _))).atom hn) hd ha'
        exact .inr ⟨⟨_, _, _, _, _, p', hp', heq, h1⟩, h2, rfl, hb⟩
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
          exact .inr ⟨⟨_, _, _, _, _, p, hp', rfl, h1⟩, h2, rfl, hb⟩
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
          exact .inr ⟨⟨_, _, _, _, _, p, hp', rfl, h1⟩, h2, rfl, hb⟩
      · obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h
        left
        simp [hb]
    | cons q ps =>
      left
      rcases hat with hat | hat <;> rw [hat] at h <;>
        (obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h; simp [hb])
  · -- `declare-datatype`
    rename_i a y
    have hx0 : SmtLib.Syntax.command (.expr [.atom "declare-datatype", .atom a, y]) = some c := hx
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    obtain ⟨hd, name, hn⟩ := datatype_name hd
    simp only [ofSexp, ofSexps] at h
    rcases atomOf_symbol hn with hat | ⟨hat, -⟩ <;> rw [hat] at h
    · rcases read_done hb h with h | ⟨b', ha', rfl⟩
      · exact .inl h
      · obtain ⟨_, _, hp', h1, h2⟩ := EremosBlocks.datatypes_ok (raws := [(a, y)]) hr (fun rs hrs => by
          cases hrs with
          | cons h1 h2 =>
          cases h2
          obtain ⟨h1, xs, h2, h3⟩ := h1
          obtain rfl : y = .expr xs := h2
          have h1 : _ = a := h1
          rw [DatatypeSyntax.rawBlock, h3, ← h1]
          rfl) hx0 hp (.cons ⟨hat, rfl⟩ .nil) (by
            intro d' hd'
            obtain rfl := List.mem_singleton.mp hd'
            exact hc d (.head _) name (hd ▸ hn)) (by
            intro r hr
            obtain rfl := List.mem_singleton.mp hr
            exact hbar.mem (.tail _ (.tail _ (.head _)))) ha'
        exact .inr ⟨⟨_, _, _, _, _, p, hp', rfl, h1⟩, h2, rfl, hb⟩
    · contradiction
  · -- `declare-datatypes`
    rename_i h0 hs ys
    have hx0 : SmtLib.Syntax.command (.expr [.atom "declare-datatypes", .expr (h0 :: hs), .expr ys]) = some c := hx
    split at hx
    · rename_i hl
      obtain ⟨block, hblock, rfl⟩ := Option.map_eq_some_iff.mp hx
      simp only [ofSexp, ofSexps_eq, List.map_cons, List.map_nil] at h
      rcases read_done hb h with h | ⟨b', ha', rfl⟩
      · exact .inl h
      · obtain ⟨-, ha'⟩ := EremosNodes.refuse_ok ha'
        obtain ⟨names, b1, h1, ha'⟩ := bind_ok.mp ha'
        obtain ⟨rfl, h5⟩ := EremosBlocks.mapM_same (R := fun _ t name => t = .list [.symbol name, .numeral 0]) (by
          intro t name b b' h
          split at h
          · obtain ⟨rfl, rfl⟩ := pure_ok.mp h
            exact ⟨rfl, rfl⟩
          · exact (unsupported_ok.mp h).elim
          · exact (malformed_ok.mp h).elim) h1
        obtain ⟨raws, h2, rfl, h3, h4⟩ := EremosBlocks.heads_ok (hs := h0 :: hs) (by
          intro h y d hd
          split at hd
          · rename_i he
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
            obtain ⟨k, hk, hd⟩ := hd
            exact ⟨_, _, k, rfl, hk, datatype_name hd⟩
          · contradiction) hl (DatatypeSyntax.forall_mapM hblock) h5 hc
        obtain ⟨_, _, hp', h1, h2⟩ := EremosBlocks.datatypes_ok hr (fun rs hrs => by
          rw [h2, DatatypeSyntax.rawBlock]
          exact EremosBlocks.raw_bodies hrs) hx0 hp h3 h4 (fun r hr =>
            (hbar.mem (.tail _ (.tail _ (.head _)))).mem (List.mem_map.mpr ⟨r, hr, rfl⟩)) ha'
        exact .inr ⟨⟨_, _, _, _, _, p, hp', rfl, h1⟩, h2, rfl, hb⟩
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
    have hp := reads_skip rfl rfl (fun _ => rfl) (fun _ => rfl) hp
    rcases hat with hat | hat <;> rw [hat] at h
    · obtain rfl := (Script.Outcome.continue.inj h).1
      refine .inr ⟨⟨_, scope, n, k, items, p, hp, rfl, ?_⟩, rfl, rfl, hb⟩
      exact {
        good := ⟨hr.good.1, hr.good.2, hr.good.3, hr.good.4, hr.good.5⟩
        bars := hr.bars
        testers := hr.testers
        ascribed := hr.ascribed
        sorts := ⟨hr.sorts.count, hr.sorts.names, hr.sorts.theory⟩
        names := hr.names
        known := hr.known
        theory := hr.theory
        checking := hr.checking
        numerals := hi name hn
        nodes := hr.nodes }
    · contradiction
  · -- `set-info` without a value
    split at hx
    · rename_i hk
      obtain rfl := Option.some.inj hx
      simp only [ofSexp, ofSexps, atomOf_keyword hk] at h
      exact skip s (reads_skip rfl rfl (fun _ => rfl) (fun _ => rfl) hp) rfl rfl hb h
    · contradiction
  · -- `set-info`
    split at hx
    · rename_i hk
      obtain rfl := Option.some.inj hx
      simp only [ofSexp, ofSexps, atomOf_keyword hk] at h
      exact skip s (reads_skip rfl rfl (fun _ => rfl) (fun _ => rfl) hp) rfl rfl hb h
    · contradiction
  · -- `set-option`
    split at hx
    · rename_i hk
      obtain rfl := Option.some.inj hx
      have hp := reads_skip rfl rfl (fun _ => rfl) (fun _ => rfl) hp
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

/-- The commands that the theorem below is about. Definitions are still missing. -/
def Covered (c : Command) : Prop :=
  (Simple c ∧ SameLogic c) ∨ (∃ F, c = .assertion F) ∨ c = .checkSat

/-- `(assert (! (distinct a b c) …))`. See `NotedDistinct`. -/
def Noted (x : Sexp) : Prop := ∃ y, x = .expr [.atom "assert", y] ∧ NotedDistinct y

theorem step_assert (s : Script) (t : Eremos.Sexp) :
    s.step (.list [.reserved "assert", t]) =
      s.read (Eremos.Reader.readAssertion t) fun a s => Script.done { s with asserts := s.asserts.push a } := rfl

theorem agree_start : Agree false [] 0 [] EremosTheories.start.builder where
  good := by
    constructor <;> simp [EremosTheories.start, Ordered]
  sorts := ⟨rfl, fun x => by simpa [EremosTheories.start] using .none, by simp⟩
  bars := by simp [EremosTheories.start]
  testers := by simp [EremosTheories.start]
  ascribed := by simp
  names := by simp [EremosTheories.start]
  known := by simp
  theory := by simp [EremosTheories.start]
  checking := rfl
  numerals := rfl
  nodes := by simp [EremosTheories.start]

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
    obtain ⟨d, hd, -⟩ := hx
    obtain ⟨-, name, hn⟩ := datatype_name hd
    simp only [ofSexp, ofSexps] at h
    rcases atomOf_symbol hn with hat | ⟨hat, -⟩ <;> rw [hat] at h
    · exact read_blocked hb h
    · contradiction
  · -- `declare-datatypes`
    simp only [ofSexp, ofSexps] at h
    exact read_blocked hb h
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

/-- **Eremos solves the terms that Noesis reads.** -/
theorem problemOf_ok : ∀ {xs : List Sexp} {cs : List Command}
    {real : Bool} {scope : SortScope} {n k : Nat} {items : List (String × Item)}
    {p : LogosTheories.Problem} {s : Script} {q : Eremos.Problem}, SmtLib.Syntax.problem xs = some cs →
    (∀ c ∈ cs, Covered c) → (∀ x ∈ xs, ¬Noted x) → (∀ x ∈ xs, Barless x) → ReadsFrom naming real scope n k items cs p →
    Agree real scope n items s.builder →
    s.blocked = none → (∀ a ∈ s.asserts, a < s.builder.nodes.size) →
    EremosTheories.problemOf s (xs.map ofSexp) = .ok q →
    q.asserts.toList.map q.term = s.asserts.toList.map (term s.builder.nodes) ++ p.assertions := by
  intro xs
  induction xs with
  | nil => intro cs real scope n k items p s q hx; contradiction
  | cons x xs ih =>
    intro cs real scope n k items p s q hx hc hnote hbar hp hr hb ha h
    obtain ⟨c, hxc, ⟨rfl, rfl⟩ | ⟨hne, rest, hrest, rfl⟩⟩ := problem_cons hx
    · obtain rfl := command_check hxc
      have hp' : p.assertions = [] := by
        obtain ⟨cs', hcs, hp⟩ := hp
        obtain rfl : cs' = [.checkSat] := by
          rcases hcs with h | ⟨-, -, rfl⟩
          · simpa [readNumerals, expandCommands] using h.symm
          · rfl
        obtain rfl := Option.some.inj hp
        rfl
      rcases problemOf_cons h with h | ⟨s', h, -⟩
      · obtain ⟨-, -, rfl⟩ := runCommand_inr h
        rw [hp', List.append_nil]
        exact problem_terms hr.good ha
      · exact absurd h runCommand_check
    · have hc' : ∀ c ∈ rest, Covered c := fun c h => hc c (by simp [h])
      have hbar' : ∀ x ∈ xs, Barless x := fun x h => hbar x (by simp [h])
      have hnote' : ∀ x ∈ xs, ¬Noted x := fun x h => hnote x (by simp [h])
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
        · rcases step_ok hxc h1 h2 hp hr (hbar x (.head _)) hb h with hs | hs
          · exact absurd h' (problemOf_blocked hrest hc' hs)
          · obtain ⟨⟨real', scope', n', k', items', p', hp', heq, hr'⟩, hn, hsa, hb'⟩ := hs
            have := ih hrest hc' hnote' hbar' hp' hr' hb' (by rw [hsa, hn]; exact ha) h'
            rw [this, hsa, hn, heq]
        · obtain ⟨F', r, p', he, hF, hs, hp', heq⟩ := reads_assertion hp
          -- What Eremos does with the assertion.
          obtain ⟨y, hy, rfl⟩ : ∃ y, SmtLib.Syntax.term y = some F ∧
              x = .expr [.atom "assert", y] := command_assertion hxc
          obtain ⟨out, h⟩ := runCommand_inl h
          replace h := (step_assert s (ofSexp y)).symm.trans h
          rcases read_continue hb h with hs | ⟨a, b', hact, h⟩
          · exact absurd h' (problemOf_blocked hrest hc' hs)
          · have hn := hnote (.expr [.atom "assert", y]) (by simp)
            obtain ⟨h1, h2, h3, h4⟩ := assertion_same hr ((hbar _ (.head _)).mem (.tail _ (.head _))) (fun h => hn ⟨y, rfl, h⟩) hy he hF hact
            obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h
            have := ih hrest hc' hnote' hbar' hp' h1 hb (s := { s with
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

/-- The commands of `Covered`, as a program. -/
def okCommand : Command → Bool
  | .declareDatatypes block => block.all fun d => (symbolName d.name).all fun name => datatypeName name == native_string_lit name
  | .declareConst .. | .declareFun .. | .declareSort .. | .defineSort .. | .setInfo .. | .setOption ..
  | .assertion _ | .checkSat => true
  | .setLogic l => match symbolName l with
    | some n => (["LRA", "NRA", "RDL"].any fun x => n.endsWith x) == realLogic l
    | none => true
  | _ => false

theorem okCommand_covered {c : Command} (h : okCommand c = true) : Covered c := by
  unfold okCommand at h
  split at h <;> try first
    | contradiction
    | exact .inr (.inl ⟨_, rfl⟩)
    | exact .inr (.inr rfl)
    | exact .inl ⟨trivial, trivial⟩
  · refine .inl ⟨fun d hd name hn => ?_, trivial⟩
    have := List.all_eq_true.mp h d hd
    rw [hn] at this
    exact eq_of_beq this
  · refine .inl ⟨trivial, fun n hn => ?_⟩
    rw [hn] at h
    exact eq_of_beq h

/-- `Noted`, as a program. -/
def noted : Sexp → Bool
  | .expr [.atom "assert", .expr (.atom "!" :: y :: _)] => match SmtLib.Syntax.term y with
    | some (.app f _) => symbolName f == some "distinct"
    | _ => false
  | _ => false

theorem noted_of {x : Sexp} (h : Noted x) : noted x = true := by
  obtain ⟨_, rfl, y, ys, f, args, rfl, hy, hf⟩ := h
  simp [noted, hy, hf]

/-- The scripts that the theorem covers. They have only the commands that are covered so far, and
no assertion that is a `distinct` with annotations. -/
def okScript (xs : List Sexp) : Bool :=
  (SmtLib.Syntax.problem xs).any (·.all okCommand) &&
    xs.all fun x => !noted x

/-- **Eremos solves the terms that Noesis reads in the text**, if `okScript` accepts it. -/
theorem readProblem?_terms {text : String} {p : LogosTheories.Problem}
    {q : Eremos.Problem} (hp : readProblem naming text = some p)
    (hc : ∀ xs, Lexer.readText .problem text = some xs → okScript xs = true)
    (h : EremosTheories.readProblem? text = .ok q) :
    EremosTheories.termsOf q = p.assertions := by
  simp only [readProblem, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨xs, hxs, cs, hcs, cs', he, p', hp, h'⟩ := hp
  split at h'
  · obtain rfl := Option.some.inj h'
    have hread : ReadsFrom naming false [] 0 0 [] cs p' := by
      refine ⟨cs', ?_, hp⟩
      unfold SmtLib.Syntax.resolve SmtLib.Syntax.expandSorts at he
      split at he
      · split at he
        · exact .inl he
        · contradiction
      · rename_i hb
        exact .inr ⟨rfl, by simpa using hb, (Option.some.inj he).symm⟩
    have hok := hc xs hxs
    simp only [okScript, hcs, Option.any_some, Bool.and_eq_true, List.all_eq_true] at hok
    exact problemOf_ok hcs (fun c h => okCommand_covered (hok.1 c h))
      (fun x h hn => by simpa [noted_of hn] using hok.2 x h) (barless_text hxs) hread agree_start rfl (by simp [EremosTheories.start])
      (EremosTheories.readProblem?_ok (Lexer.readText_iff.mp hxs) h)
  · contradiction

end Noesis.EremosCommands
