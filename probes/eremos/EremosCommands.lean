import EremosDefinitions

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
  | .declareConst .. | .declareFun .. | .declareSort .. | .defineSort .. | .defineFun .. | .setLogic _
  | .setInfo .. | .setOption .. => True
  | _ => False

/-- The command defines a function with parameters. -/
def definesFunction : Command → Bool
  | .defineFun _ (_ :: _) _ _ => true
  | _ => false

def setsLogic : Command → Bool
  | .setLogic _ => true
  | _ => false

/-- The logic does not change after the definition of a function. Eremos reads the function's body where the
function is used, and then `1` would no longer be what it was. SMT-LIB does not allow it either. -/
def logicFirst : List Command → Bool
  | [] => true
  | c :: cs => !(definesFunction c && cs.any setsLogic) && logicFirst cs

/-! ## Eremos -/

theorem runCommand_inl {s s' : Script} {t : Eremos.Sexp} (h : runCommand s t = .ok (.inl s')) :
    ∃ out, s.step t = .continue s' out := by
  unfold runCommand at h
  split at h
  · split at h <;> cases h
  · split at h
    · cases h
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

/-- What is true after a command that asserts nothing. `c` says whether it defines a function. -/
structure After (c : Bool) (s s' : Script) (cs : List Command) (p : LogosTheories.Problem) : Prop where
  state : ∃ real scope n k items p', ReadsFrom [] naming real scope n k items cs p' ∧ p'.assertions = p.assertions ∧
    Agree real scope n items s'.builder
  nodes : Grows s.builder.nodes s'.builder.nodes
  scopes : c = false → s'.builder.scopes = s.builder.scopes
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
    (hp : ReadsFrom [] naming real scope n k items (c :: cs) p) (hr : Agree real scope n items s.builder)
    (hlogic : setsLogic c = true → s.builder.scopes.size = 0)
    (hbar : ProperNames x) (hb : s.blocked = none) (h : runCommand s (ofSexp x) = .ok (.inl s')) :
    s'.blocked.isSome ∨ After (definesFunction c) s s' cs p := by
  replace h := runCommand_inl h
  obtain ⟨out, h⟩ := h
  -- An option that Eremos ignores.
  have skip : ∀ (s1 : Script) (c : Bool), ReadsFrom [] naming real scope n k items cs p → s1.builder = s.builder →
      s1.asserts = s.asserts → s1.blocked = none → s1.done = .continue s' out →
      s'.blocked.isSome ∨ After c s s' cs p := by
    intro s1 c hp h1 h2 h3 h4
    obtain rfl := (Script.Outcome.continue.inj h4).1
    exact .inr ⟨⟨real, scope, n, k, items, p, hp, rfl, h1 ▸ hr⟩, h1 ▸ .refl _, fun _ => by rw [h1], h2, h3⟩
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
        exact .inr ⟨⟨_, _, _, _, _, p', hp', heq, h1⟩, h2.1 ▸ .refl _, fun _ => h2.2, rfl, hb⟩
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
        exact .inr ⟨⟨_, _, _, _, _, p', hp', heq, h1⟩, h2.1 ▸ .refl _, fun _ => h2.2, rfl, hb⟩
    · contradiction
  · -- `declare-sort`
    rename_i a m
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨a', ha, arity, hm, rfl⟩ := hx
    obtain ⟨rfl, name, hn, hat⟩ := name_cases ha
    simp only [ofSexp, ofSexps, atomOf_numeral hm] at h
    have stop : ∀ c, s.block "declare-sort" = .continue s' out → s'.blocked.isSome ∨ After c s s' cs p := by
      intro _ h
      obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h
      left
      simp [hb]
    rcases hat with hat | hat <;> rw [hat] at h
    · cases arity with
      | zero =>
        obtain ⟨name', hn', hp'⟩ := reads_sort hp
        obtain rfl := Option.some.inj (hn.symm.trans hn')
        rcases read_done hb h with h | ⟨b', ha', rfl⟩
        · exact .inl h
        · obtain ⟨h1, h2⟩ := declareSort_ok hr ha'
          exact .inr ⟨⟨_, _, _, _, _, p, hp', rfl, h1⟩, h2.1 ▸ .refl _, fun _ => h2.2, rfl, hb⟩
      | succ m => exact stop _ h
    · exact stop _ h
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
          exact .inr ⟨⟨_, _, _, _, _, p, hp', rfl, h1⟩, h2.1 ▸ .refl _, fun _ => h2.2, rfl, hb⟩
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
        exact .inr ⟨⟨_, _, _, _, _, p, hp', rfl, h1⟩, h2.1 ▸ .refl _, fun _ => h2.2, rfl, hb⟩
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
        exact .inr ⟨⟨_, _, _, _, _, p, hp', rfl, h1⟩, h2.1 ▸ .refl _, fun _ => h2.2, rfl, hb⟩
    · contradiction
  · -- `define-const`
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    rename_i a y z
    obtain ⟨a', ha, e, hy, F, hz, rfl⟩ := hx
    obtain ⟨rfl, name, hn, hat⟩ := name_cases ha
    obtain ⟨vs', e', F', name', names, Ts, T, item, hes, he, hF, hn', hnames, hTs, hT, hi, hp'⟩ := reads_defineFun hp
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    simp only [ofSexp, ofSexps] at h
    rcases hat with hat | hat <;> rw [hat] at h
    · rcases read_done hb h with h | ⟨b', ha', rfl⟩
      · exact .inl h
      · obtain ⟨h1, h2, h3⟩ := define_ok (ps := []) hr ((hbar.mem (.tail _ (.head _))).atom hn) rfl hes hy he hz hF
          (hbar.mem (by simp)) (by simp) hnames hTs hT hi ha'
        exact .inr ⟨⟨_, _, _, _, _, p, hp', rfl, h1⟩, h2, fun _ => h3 rfl, rfl, hb⟩
    · contradiction
  · -- `define-fun`
    rename_i a ps y z
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨a', ha, vs, hvs, e, hy, F, hz, rfl⟩ := hx
    obtain ⟨rfl, name, hn, hat⟩ := name_cases ha
    obtain ⟨vs', e', F', name', names, Ts, T, item, hes, he, hF, hn', hnames, hTs, hT, hi, hp'⟩ := reads_defineFun hp
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    simp only [ofSexp, ofSexps] at h
    rcases hat with hat | hat <;> rw [hat] at h
    · have h : s.read (Eremos.Reader.define name (ps.map ofSexp) (ofSexp y) (ofSexp z)) (fun _ s => s.done) =
          .continue s' out := by
        rw [ofSexps_eq] at h
        cases ps <;> exact h
      rcases read_done hb h with h | ⟨b', ha', rfl⟩
      · exact .inl h
      · obtain ⟨h1, h2, h3⟩ := define_ok hr ((hbar.mem (.tail _ (.head _))).atom hn) hvs hes hy he hz hF
          (hbar.mem (by simp)) (fun q hq => (hbar.mem (.tail _ (.tail _ (.head _)))).mem hq) hnames hTs hT hi ha'
        refine .inr ⟨⟨_, _, _, _, _, p, hp', rfl, h1⟩, h2, fun h => h3 ?_, rfl, hb⟩
        cases ps with
        | nil => rfl
        | cons q ps =>
          rw [List.mapM_cons] at hvs
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hvs
          obtain ⟨_, _, _, _, rfl⟩ := hvs
          contradiction
    · contradiction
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
      refine .inr ⟨⟨_, scope, n, k, items, p, hp, rfl, ?_⟩, .refl _, fun _ => rfl, rfl, hb⟩
      have := hi name hn
      rw [← this]
      exact Agree.logic hr (hlogic rfl) _
    · contradiction
  · -- `set-info` without a value
    split at hx
    · rename_i hk
      obtain rfl := Option.some.inj hx
      simp only [ofSexp, ofSexps, atomOf_keyword hk] at h
      exact skip s _ (reads_skip rfl rfl (fun _ => rfl) (fun _ => rfl) hp) rfl rfl hb h
    · contradiction
  · -- `set-info`
    split at hx
    · rename_i hk
      obtain rfl := Option.some.inj hx
      simp only [ofSexp, ofSexps, atomOf_keyword hk] at h
      exact skip s _ (reads_skip rfl rfl (fun _ => rfl) (fun _ => rfl) hp) rfl rfl hb h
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
      · exact skip s _ hp rfl rfl hb (h'.symm.trans h)
    · contradiction
  · -- `check-sat`
    obtain rfl := Option.some.inj hx
    exact hc.elim
  · -- `exit`
    obtain rfl := Option.some.inj hx
    exact hc.elim
  · contradiction

/-! ## The whole text -/

/-- The commands that the theorem below is about. -/
def Covered (c : Command) : Prop :=
  (Simple c ∧ SameLogic c) ∨ (∃ F, c = .assertion F) ∨ c = .checkSat

theorem step_assert (s : Script) (t : Eremos.Sexp) :
    s.step (.list [.reserved "assert", t]) =
      s.read (Eremos.Reader.readAssertion t) fun a s => Script.done { s with asserts := s.asserts.push a } := rfl

theorem agree_start : Agree false [] 0 [] EremosTheories.start.builder where
  good := by
    constructor <;> simp [EremosTheories.start, Ordered]
  count := rfl
  sameSorts := fun x => by simpa [EremosTheories.start] using .none
  theorySorts := by simp
  below := by simp [EremosTheories.start]
  calls := by intro f args d i h; simp [EremosTheories.start] at h
  bars := by simp [EremosTheories.start]
  testers := by simp [EremosTheories.start]
  ascribed := by simp
  names := by simp [EremosTheories.start]
  known := by simp
  theory := by simp [EremosTheories.start]
  checking := rfl
  numerals := rfl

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
    (hx : SmtLib.Syntax.command x = some c) (hb : s.blocked.isSome)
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
    obtain ⟨_, ha, _, _, _, _, -⟩ := hx
    obtain ⟨rfl, name, -, hat⟩ := name_cases ha
    simp only [ofSexp, ofSexps] at h
    rcases hat with hat | hat <;> rw [hat] at h
    · exact read_blocked hb h
    · contradiction
  · -- `define-fun`
    rename_i ps _ _
    obtain ⟨_, ha, _, _, _, _, _, _, -⟩ := hx
    obtain ⟨rfl, name, -, hat⟩ := name_cases ha
    simp only [ofSexp, ofSexps] at h
    rcases hat with hat | hat <;> rw [hat] at h
    · rw [ofSexps_eq] at h
      cases ps <;> exact read_blocked hb h
    · contradiction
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

/-- Eremos asks its engines at a query, if it has not stopped. -/
theorem runCommand_inr {s : Script} {t : Eremos.Sexp} {q : Eremos.Problem}
    (h : runCommand s t = .ok (.inr q)) : s.blocked = none ∧
      (t = .list [.reserved "check-sat"] ∧ q = Eremos.Reader.problem s.builder s.asserts ∨
        ∃ ts as b', t = .list [.reserved "check-sat-assuming", .list ts] ∧
          ts.mapM (Eremos.Reader.readTerm · .bool) s.builder = .ok (as, b') ∧
          q = Eremos.Reader.problem b' (s.asserts ++ as.toArray)) := by
  unfold runCommand at h
  split at h
  · split at h
    · contradiction
    · rename_i hb
      exact ⟨hb, .inl ⟨rfl, (Sum.inr.inj (Except.ok.inj h)).symm⟩⟩
  · split at h
    · contradiction
    · rename_i hb
      split at h
      · contradiction
      · contradiction
      · rename_i as b' hr
        exact ⟨hb, .inr ⟨_, as, b', rfl, hr, (Sum.inr.inj (Except.ok.inj h)).symm⟩⟩
  · split at h <;> cases h

theorem runCommand_assume {s s' : Script} {ts : List Eremos.Sexp} :
    runCommand s (.list [.reserved "check-sat-assuming", .list ts]) ≠ .ok (.inl s') := by
  intro h
  unfold runCommand at h
  simp only at h
  split at h
  · cases h
  · split at h <;> cases h

/-- A command that Noesis reads on its own is not a query to Eremos, unless it is `check-sat`. -/
theorem runCommand_other {s : Script} {x : Sexp} {c : Command} {q : Eremos.Problem}
    (hx : SmtLib.Syntax.command x = some c) (hc : c ≠ .checkSat) : runCommand s (ofSexp x) ≠ .ok (.inr q) := by
  intro h
  have shape : ∀ {r : Eremos.Sexp} {w : String} {rs : List Eremos.Sexp}, ofSexp x = .list (.reserved w :: rs) →
      ∃ ys, x = .expr (.atom w :: ys) ∧ ofSexps ys = rs := by
    intro r w rs hx
    obtain ⟨us, rfl, hus⟩ := ofSexp_list hx
    obtain ⟨u, ys, rfl, hu, hys⟩ := ofSexps_cons hus
    obtain rfl := ofSexp_reserved hu
    exact ⟨ys, rfl, hys⟩
  rcases (runCommand_inr h).2 with ⟨h, -⟩ | ⟨ts, as, b', h, -⟩
  · obtain ⟨ys, rfl, hys⟩ := shape (r := .list []) h
    cases ys with
    | nil => exact hc (Option.some.inj hx).symm
    | cons y ys => simp [ofSexps] at hys
  · obtain ⟨ys, rfl, hys⟩ := shape (r := .list []) h
    obtain ⟨y, zs, rfl, hy, hzs⟩ := ofSexps_cons hys
    obtain ⟨us, rfl, -⟩ := ofSexp_list hy
    cases zs with
    | nil => exact command_not_assuming hx us rfl
    | cons z zs => simp [ofSexps] at hzs

theorem runCommand_check {s s' : Script} :
    runCommand s (.list [.reserved "check-sat"]) ≠ .ok (.inl s') := by
  intro h
  unfold runCommand at h
  simp only at h
  split at h <;> cases h

theorem problemOf_blocked : ∀ {xs : List Sexp} {cs : List Command} {s : Script} {q : Eremos.Problem},
    SmtLib.Syntax.problem xs = some cs → s.blocked.isSome →
    EremosTheories.problemOf s (xs.map ofSexp) ≠ .ok q := by
  intro xs
  induction xs with
  | nil => intro cs s q hx; contradiction
  | cons x xs ih =>
    intro cs s q hx hb h
    rcases problemOf_cons h with h | ⟨s', h, h'⟩
    · rw [(runCommand_inr h).1] at hb
      contradiction
    · rcases problem_cons hx with ⟨ts, Fs, rfl, -⟩ | ⟨c, hxc, ⟨rfl, -⟩ | ⟨-, rest, hrest, rfl⟩⟩
      · exact absurd h runCommand_assume
      · obtain rfl := command_check hxc
        exact absurd h runCommand_check
      · exact ih hrest (stays_blocked hxc hb h) h'

/-! ## The assumptions of a query -/

/-- A `distinct` of three terms or more. Eremos reads it in an assumption as it does inside a term, and in an
assertion in another way. -/
def isDistinct : Eremos.Sexp → Bool
  | .list (.symbol "distinct" :: _ :: _ :: _ :: _) => true
  | _ => false

theorem readTerm_assertion {t : Eremos.Sexp} (h : isDistinct t = false) :
    Eremos.Reader.readTerm t .bool = Eremos.Reader.readAssertion t := by
  unfold Eremos.Reader.readAssertion
  split
  · simp [isDistinct] at h
  · rfl

theorem reads_check {real : Bool} {scope : SortScope} {n k : Nat} {items : List (String × Item)} {p : LogosTheories.Problem}
    (hp : ReadsFrom [] naming real scope n k items [.checkSat] p) : p.assertions = [] := by
  obtain ⟨cs', hcs, hp⟩ := hp
  obtain rfl : cs' = [.checkSat] := by
    rcases hcs with h | ⟨-, -, rfl⟩
    · simpa [readNumerals, expandCommands] using h.symm
    · rfl
  obtain rfl := Option.some.inj hp
  rfl

/-- Eremos reads the assumptions as Noesis reads assertions. -/
theorem assumptions_same {real : Bool} {scope : SortScope} {n k : Nat} {items : List (String × Item)} :
    ∀ {ts : List Sexp} {Fs : List SmtLib.Syntax.Expr} {p : LogosTheories.Problem} {b b' : Builder} {as : List Nat},
    (∀ t ∈ ts, ProperNames t) → (∀ t ∈ ts, isDistinct (ofSexp t) = false) → SmtLib.Syntax.terms ts = some Fs →
    ReadsFrom [] naming real scope n k items (Fs.map .assertion ++ [.checkSat]) p → Agree real scope n items b →
    (ofSexps ts).mapM (Eremos.Reader.readTerm · .bool) b = .ok (as, b') →
    Agree real scope n items b' ∧ Grows b.nodes b'.nodes ∧ (∀ a ∈ as, a < b'.nodes.size) ∧
      as.map (term b'.nodes) = p.assertions
  | [], Fs, p, b, b', as, _, _, hF, hp, ha, h => by
    obtain rfl := Option.some.inj hF
    rw [ofSexps, List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨ha, .refl _, by simp, by rw [reads_check hp]; rfl⟩
  | t :: ts, Fs, p, b, b', as, hn, hd, hF, hp, ha, h => by
    simp only [SmtLib.Syntax.terms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hF
    obtain ⟨F, h1, Fs, h2, rfl⟩ := hF
    rw [ofSexps, List.mapM_cons] at h
    obtain ⟨a, b1, h3, h⟩ := bind_ok.mp h
    obtain ⟨as, b2, h4, h⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    obtain ⟨F', r, p', he, hr, -, hp', heq⟩ := reads_assertion hp
    rw [readTerm_assertion (hd _ (.head _))] at h3
    obtain ⟨h5, h6, h7, h8⟩ := assertion_same ha (hn _ (.head _)) h1 he hr h3
    obtain ⟨h9, h10, h11, h12⟩ := assumptions_same (fun t h => hn t (.tail _ h)) (fun t h => hd t (.tail _ h)) h2 hp' h5 h4
    refine ⟨h9, h6.nodes.trans h10, ?_, ?_⟩
    · intro a' hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Nat.lt_of_lt_of_le h7 h10.size
      · exact h11 a' hm
    · rw [List.map_cons, h12, heq, ← h8, term_grows h10 h5.good.ordered a h7]

/-- The assumptions of a query that are covered. -/
def okQuery (x : Sexp) : Bool :=
  match ofSexp x with
  | .list [.reserved "check-sat-assuming", .list ts] => ts.all fun t => !isDistinct t
  | _ => true

/-- **Eremos solves the terms that Noesis reads.** -/
theorem problemOf_ok : ∀ {xs : List Sexp} {cs : List Command}
    {real : Bool} {scope : SortScope} {n k : Nat} {items : List (String × Item)}
    {p : LogosTheories.Problem} {s : Script} {q : Eremos.Problem}, SmtLib.Syntax.problem xs = some cs →
    (∀ c ∈ cs, Covered c) → logicFirst cs = true → (cs.any setsLogic = true → s.builder.scopes.size = 0) →
    (∀ x ∈ xs, ProperNames x) → (∀ x ∈ xs, okQuery x = true) → ReadsFrom [] naming real scope n k items cs p →
    Agree real scope n items s.builder →
    s.blocked = none → (∀ a ∈ s.asserts, a < s.builder.nodes.size) →
    EremosTheories.problemOf s (xs.map ofSexp) = .ok q →
    q.asserts.toList.map q.term = s.asserts.toList.map (term s.builder.nodes) ++ p.assertions := by
  intro xs
  induction xs with
  | nil => intro cs real scope n k items p s q hx; contradiction
  | cons x xs ih =>
    intro cs real scope n k items p s q hx hc hlf hls hbar hq hp hr hb ha h
    rcases problem_cons hx with ⟨ts, Fs, rfl, hF, rfl⟩ | ⟨c, hxc, ⟨rfl, rfl⟩ | ⟨hne, rest, hrest, rfl⟩⟩
    · rcases problemOf_cons h with h | ⟨s', h, -⟩
      · rcases (runCommand_inr h).2 with ⟨he, -⟩ | ⟨ts', as, b', he, hread, rfl⟩
        · exact absurd (Eremos.Sexp.list.inj he) (by simp [ofSexps])
        · obtain rfl : ofSexps ts = ts' := by
            have := Eremos.Sexp.list.inj he
            simp only [ofSexps, ofSexp, List.cons.injEq, Eremos.Sexp.list.injEq, and_true] at this
            exact this.2
          have hd : ∀ t ∈ ts, isDistinct (ofSexp t) = false := by
            have := hq _ (.head _)
            simp only [okQuery, he, List.all_eq_true, Bool.not_eq_true', ofSexps_eq, List.forall_mem_map] at this
            exact this
          obtain ⟨h1, h2, h3, h4⟩ := assumptions_same
            (fun t ht => ((hbar _ (.head _)).mem (.tail _ (.head _))).mem ht) hd hF hp hr hread
          refine (problem_terms h1.good fun a hm => ?_).trans ?_
          · rcases Array.mem_append.mp hm with hm | hm
            · exact Nat.lt_of_lt_of_le (ha a hm) h2.size
            · exact h3 a (by simpa using hm)
          · rw [Array.toList_append, List.map_append, h4]
            congr 1
            exact List.map_congr_left fun a hm => term_grows h2 hr.good.ordered a (ha a (Array.mem_toList_iff.mp hm))
      · exact absurd h runCommand_assume
    · obtain rfl := command_check hxc
      rcases problemOf_cons h with h | ⟨s', h, -⟩
      · rcases (runCommand_inr h).2 with ⟨-, rfl⟩ | ⟨ts', as, b', he, -⟩
        · rw [reads_check hp, List.append_nil]
          exact problem_terms hr.good ha
        · exact absurd (Eremos.Sexp.list.inj he) (by simp [ofSexps])
      · exact absurd h runCommand_check
    · have hc' : ∀ c ∈ rest, Covered c := fun c h => hc c (by simp [h])
      rw [logicFirst, Bool.and_eq_true] at hlf
      have hbar' : ∀ x ∈ xs, ProperNames x := fun x h => hbar x (by simp [h])
      have hq' : ∀ x ∈ xs, okQuery x = true := fun x h => hq x (by simp [h])
      rcases problemOf_cons h with h | ⟨s', h, h'⟩
      · exact absurd h (runCommand_other hxc hne)
      · rcases hc c (by simp) with ⟨h1, h2⟩ | ⟨F, rfl⟩ | rfl
        · rcases step_ok hxc h1 h2 hp hr (fun h => hls (by simp [h])) (hbar x (.head _)) hb h with hs | hs
          · exact absurd h' (problemOf_blocked hrest hs)
          · obtain ⟨⟨real', scope', n', k', items', p', hp', heq, hr'⟩, hn, hsc, hsa, hb'⟩ := hs
            have := ih hrest hc' hlf.2 (fun h => by
              have h3 : definesFunction c = false := by
                have := hlf.1
                rw [h, Bool.and_true] at this
                simpa using this
              rw [hsc h3]
              exact hls (by rw [List.any_cons, h, Bool.or_true])) hbar' hq' hp' hr' hb'
              (by rw [hsa]; exact fun a h => Nat.lt_of_lt_of_le (ha a h) hn.size) h'
            rw [this, hsa, heq]
            congr 1
            exact List.map_congr_left fun a hm =>
              term_grows hn hr.good.ordered a (ha a (Array.mem_toList_iff.mp hm))
        · obtain ⟨F', r, p', he, hF, hs, hp', heq⟩ := reads_assertion hp
          -- What Eremos does with the assertion.
          obtain ⟨y, hy, rfl⟩ : ∃ y, SmtLib.Syntax.term y = some F ∧
              x = .expr [.atom "assert", y] := command_assertion hxc
          obtain ⟨out, h⟩ := runCommand_inl h
          replace h := (step_assert s (ofSexp y)).symm.trans h
          rcases read_continue hb h with hs | ⟨a, b', hact, h⟩
          · exact absurd h' (problemOf_blocked hrest hs)
          · obtain ⟨h1, h2, h3, h4⟩ := assertion_same hr ((hbar _ (.head _)).mem (.tail _ (.head _))) hy he hF hact
            obtain ⟨rfl, -⟩ := Script.Outcome.continue.inj h
            have := ih hrest hc' hlf.2 (fun h => by
              show b'.scopes.size = 0
              rw [h2.scopes]
              exact hls (by rw [List.any_cons, h, Bool.or_true])) hbar' hq' hp' h1 hb (s := { s with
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
  | .declareConst .. | .declareFun .. | .declareSort .. | .defineSort .. | .defineFun .. | .setInfo .. | .setOption ..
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

/-- The scripts that the theorem covers. They have only the commands that are covered, set the logic before
they define functions, and no `:named` hides a constant such as `re.none`. No assumption is a `distinct` of
three terms or more. -/
def okScript (xs : List Sexp) : Bool :=
  (SmtLib.Syntax.problem xs).any (fun cs => cs.all okCommand && logicFirst cs) &&
    xs.all fun x => !EremosNames.hides (EremosLexer.ofSexp x) && okQuery x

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
    have hread : ReadsFrom [] naming false [] 0 0 [] cs p' := by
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
    exact problemOf_ok hcs (fun c h => okCommand_covered (hok.1.1 c h)) hok.1.2 (fun _ => rfl)
      (proper_text hxs fun x h => by simpa using (hok.2 x h).1) (fun x h => (hok.2 x h).2) hread agree_start rfl (by simp [EremosTheories.start])
      (EremosTheories.readProblem?_ok (Lexer.readText_iff.mp hxs) h)
  · contradiction

end Noesis.EremosCommands
