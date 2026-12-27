import EremosWordOperators

/-!
# How Eremos reads a term, step by step

Eremos keeps a list of what is left to do. We prove what the first step makes of each form of a
term, and what each task does.
-/

namespace Noesis.EremosNodes

set_option autoImplicit false

open Smtm SmtEval
open Eremos (Node Op Srt Builder ReadM Global Item Locals)
open Eremos.Reader (Task start run)
open SmtLib.Syntax (SortScope)
open EremosNames (Top Within Agree SameName)

/-! ## What is left to do for a term -/

section

variable {α : Type} {b b' : Builder}

theorem refuse_ok {c : Prop} [Decidable c] {m : String} {f : PUnit → ReadM α} {r : α × Builder}
    (h : (if c then (Eremos.Reader.malformed m >>= f) else f ()) b = .ok r) : ¬c ∧
       f () b = .ok r := by
  split at h
  · obtain ⟨_, _, h, -⟩ := bind_ok.mp h
    exact (malformed_ok.mp h).elim
  · exact ⟨‹_›, h⟩

theorem decline_ok {c : Prop} [Decidable c] {m : String} {f : PUnit → ReadM α} {r : α × Builder}
    (h : (if c then (Eremos.Reader.unsupported m >>= f) else f ()) b = .ok r) : ¬c ∧
       f () b = .ok r := by
  split at h
  · obtain ⟨_, _, h, -⟩ := bind_ok.mp h
    exact (unsupported_ok.mp h).elim
  · exact ⟨‹_›, h⟩

end

/-- The task that applies `s` to its `n` arguments, below `d` quantified variables. -/
inductive Applies (b : Builder) (s : String) (d n : Nat) : Task → Prop
  | declared {params : List Srt} {result : Srt} (h : b.globals[s]? = some (.declared params result))
      (hn : n = params.length) :
      Applies b s d n (.node (.apply s params result) (Eremos.Sexp.quote s) params.length)
  | constructor {t : Eremos.Datatype} {c : Nat} (h : b.globals[s]? = some (.constructor t c n)) :
      Applies b s d n (.node (.construct t c) (Eremos.Sexp.quote s) n)
  | selector {t : Eremos.Datatype} {c k : Nat} (h : b.globals[s]? = some (.selector t c k)) (hn : n = 1) :
      Applies b s d n (.node (.select t c k) (Eremos.Sexp.quote s) 1)
  /-- `(is-c t)`, which SMT-LIB no longer has. -/
  | tester {t : Eremos.Datatype} {c : Nat} (h : b.globals[s]? = none) (hs : s.startsWith "is-" = true)
      (hn : n = 1) : Applies b s d n (.node (.test t c) (Eremos.Sexp.quote s) 1)
  | text (h : b.globals[s]? = none) (ht : (Eremos.Reader.textOperators.find? (·.1 == s)).isSome) :
      Applies b s d n (.textOperator s n)
  | operator {x : String} {least : Nat} {greatest : Option Nat} (h : b.globals[s]? = none)
      (ho : table.find? (·.1 == s) = some (x, least, greatest)) (hn : allowed least greatest n)
      (hd : ¬(s = "distinct" ∧ 10 ≤ n ∧ d = 0)) :
      Applies b s d n (.operator s n)
  | distinct (h : b.globals[s]? = none) (hs : s = "distinct") (hn : 10 ≤ n) (hd : d = 0) :
      Applies b s d n (.distinct n)
  | call {params : List (String × Srt)} {result : Srt} {body : Eremos.Sexp} {scope : Nat}
      (h : b.globals[s]? = some (.function params result body scope)) (hn : n = params.length) :
      Applies b s d n (.call s params result body scope d)

section

variable {b b' : Builder} {l : Locals} {r : Sum Item (List Task)}

theorem start_app {s : String} {args : List Eremos.Sexp} (hb : b.checking = none)
    (h : start (.list (.symbol s :: args)) l b = .ok (r, b')) :
    b = b' ∧ args ≠ [] ∧ l.names[s]? = none ∧
      ∃ task, r = .inr (args.map (.read · l) ++ [task]) ∧
        Applies b s l.depth args.length task := by
  rw [start] at h
  obtain ⟨ha, h⟩ := refuse_ok h
  obtain ⟨hl, h⟩ := refuse_ok h
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := get_ok.mp h1
  have ha : args ≠ [] := by simpa using ha
  have hl : l.names[s]? = none := by
    simpa [← Std.TreeMap.isSome_getElem?_eq_contains] using hl
  cases hg : b.globals[s]? with
  | some g =>
    rw [hg] at h
    cases g with
    | const | term | regex => exact (malformed_ok.mp h).elim
    | function ps res body k =>
      obtain ⟨hn, h⟩ := refuse_ok h
      obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
      obtain ⟨rfl, rfl⟩ := get_ok.mp h1
      rw [hb] at h
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact ⟨rfl, ha, hl, _, rfl, .call hg (by simpa using hn)⟩
    | declared ps res =>
      obtain ⟨hn, h⟩ := refuse_ok h
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact ⟨rfl, ha, hl, _, rfl, .declared hg (by simpa using hn)⟩
    | constructor d c arity =>
      obtain ⟨hn, h⟩ := refuse_ok h
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      obtain rfl : args.length = arity := by simpa using hn
      exact ⟨rfl, ha, hl, _, rfl, .constructor hg⟩
    | selector d c k =>
      obtain ⟨hn, h⟩ := refuse_ok h
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact ⟨rfl, ha, hl, _, rfl, .selector hg (by simpa using hn)⟩
  | none =>
    rw [hg] at h
    -- The older way to write a tester.
    have key : ∀ {f : ReadM (Sum Item (List Task))} {p : Bool} {g : Eremos.Datatype → Nat → Nat →
      ReadM (Sum Item (List Task))} {Q : Prop}
        {x : String}, (if p = true then do
          let b ← get
          match b.globals[x]? with
          | some (.constructor d c k) => g d c k
          | _ => f
        else f) b = .ok (r, b') → (f b = .ok (r, b') → Q) →
          (∀ d c k, p = true → g d c k b = .ok (r, b') → Q) → Q := by
      intro f p g Q x h h1 h2
      split at h
      · obtain ⟨_, _, h3, h⟩ := bind_ok.mp h
        obtain ⟨rfl, rfl⟩ := get_ok.mp h3
        cases hc : b.globals[x]? with
        | none => rw [hc] at h; exact h1 h
        | some e =>
          rw [hc] at h
          cases e with
          | constructor d c k => exact h2 _ _ _ ‹_› h
          | _ => exact h1 h
      · exact h1 h
    refine key h (fun h => ?_) fun d c k hp h => ?_
    rotate_left
    · obtain ⟨hn, h⟩ := refuse_ok h
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact ⟨rfl, ha, hl, _, rfl, .tester hg hp (by simpa using hn)⟩
    dsimp only at h
    cases ht : Eremos.Reader.textOperators.find? (·.1 == s) with
    | some t =>
      rw [ht] at h
      obtain ⟨_, least, greatest⟩ := t
      obtain ⟨hn, h⟩ := refuse_ok h
      split at h
      · rename_i hd
        simp only [Bool.and_eq_true, beq_iff_eq] at hd
        have : Eremos.Reader.textOperators.find? (·.1 == "distinct") = none := by decide
        rw [hd.1.1, this] at ht
        contradiction
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact ⟨rfl, ha, hl, _, rfl, .text hg (by rw [ht]; rfl)⟩
    | none =>
      rw [ht] at h
      simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, ← table.eq_def] at h
      cases ho : table.find? (·.1 == s) with
      | none =>
        rw [ho] at h
        exact (unsupported_ok.mp h).elim
      | some t =>
        obtain ⟨_, least, greatest⟩ := t
        rw [ho] at h
        obtain ⟨hn, h⟩ := refuse_ok h
        split at h
        · rename_i hd
          obtain ⟨rfl, rfl⟩ := pure_ok.mp h
          simp only [Bool.and_eq_true, beq_iff_eq] at hd
          exact ⟨rfl, ha, hl, _, rfl, .distinct hg hd.1.1 (of_decide_eq_true hd.1.2) hd.2⟩
        rename_i hd
        obtain ⟨rfl, rfl⟩ := pure_ok.mp h
        refine ⟨rfl, ha, hl, _, rfl, .operator hg ho ?_ ?_⟩
        · cases greatest <;> simp [allowed] at hn ⊢ <;> omega
        · simpa [Eremos.Reader.manyTerms, and_assoc] using hd

/-- What the symbol `s` is by itself. -/
inductive Stands (b : Builder) (l : Locals) (s : String) : Item → Builder → Prop
  | bound {i : Item} (h : l.names[s]? = some i) : Stands b l s i b
  | const {srt : Srt} {i : Nat} {b' : Builder} (hl : l.names[s]? = none)
      (h : b.globals[s]? = some (.const srt))
      (hm : Eremos.Reader.mk (.const s srt) [] s b = .ok (i, b')) : Stands b l s (.term i) b'
  | term {i : Nat} (hl : l.names[s]? = none) (h : b.globals[s]? = some (.term i)) :
      Stands b l s (.term i) b
  | expression {e : Eremos.Regex} (hl : l.names[s]? = none) (h : b.globals[s]? = some (.regex e)) :
      Stands b l s (.regex e) b
  | constructor {d : Eremos.Datatype} {c i : Nat} {b' : Builder} (hl : l.names[s]? = none)
      (h : b.globals[s]? = some (.constructor d c 0))
      (hm : Eremos.Reader.mk (.construct d c) [] s b = .ok (i, b')) : Stands b l s (.term i) b'
  | bool {i : Nat} {v : Bool} {b' : Builder} (hl : l.names[s]? = none) (h : b.globals[s]? = none)
      (hs : s = if v then "true" else "false")
      (hm : Eremos.Reader.mk (.bool v) [] s b = .ok (i, b')) : Stands b l s (.term i) b'
  | regex {e : Eremos.Regex} (hl : l.names[s]? = none) (h : b.globals[s]? = none)
      (hs : Eremos.Reader.textConstant? s = some e) : Stands b l s (.regex e) b

theorem start_symbol {s : String} (hb : b.checking = none) (h : start (.symbol s) l b = .ok (r, b')) :
    ∃ i, r = .inl i ∧ Stands b l s i b' := by
  rw [start] at h
  cases hl : l.names[s]? with
  | some i =>
    rw [hl] at h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨i, rfl, .bound hl⟩
  | none =>
    rw [hl] at h
    dsimp only at h
    obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := get_ok.mp h1
    cases hg : b.globals[s]? with
    | some g =>
      rw [hg] at h
      cases g with
      | const srt =>
        obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h
        obtain ⟨rfl, rfl⟩ := pure_ok.mp h
        exact ⟨_, rfl, .const hl hg h1⟩
      | declared | selector | function => exact (malformed_ok.mp h).elim
      | regex e =>
        obtain ⟨rfl, rfl⟩ := pure_ok.mp h
        exact ⟨_, rfl, .expression hl hg⟩
      | term i =>
        obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
        obtain ⟨rfl, rfl⟩ := get_ok.mp h1
        rw [hb] at h
        obtain ⟨rfl, rfl⟩ := pure_ok.mp h
        exact ⟨_, rfl, .term hl hg⟩
      | constructor d c arity =>
        cases arity with
        | zero =>
          obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h
          obtain ⟨rfl, rfl⟩ := pure_ok.mp h
          exact ⟨_, rfl, .constructor hl hg h1⟩
        | succ => exact (malformed_ok.mp h).elim
    | none =>
      rw [hg] at h
      dsimp only at h
      by_cases h1 : s = "true"
      · simp only [h1, beq_self_eq_true, ite_true] at h
        obtain ⟨i, b1, h3, h⟩ := bind_ok.mp h
        obtain ⟨rfl, rfl⟩ := pure_ok.mp h
        exact ⟨_, rfl, .bool (v := true) hl hg h1 (h1 ▸ h3)⟩
      rw [ite_eq_right (by simpa using h1)] at h
      by_cases h2 : s = "false"
      · simp only [h2, beq_self_eq_true, ite_true] at h
        obtain ⟨i, b1, h3, h⟩ := bind_ok.mp h
        obtain ⟨rfl, rfl⟩ := pure_ok.mp h
        exact ⟨_, rfl, .bool (v := false) hl hg ‹_› (‹s = "false"› ▸ h3)⟩
      rw [ite_eq_right (by simpa using h2)] at h
      cases ht : Eremos.Reader.textConstant? s with
      | some e =>
        rw [ht] at h
        obtain ⟨rfl, rfl⟩ := pure_ok.mp h
        exact ⟨_, rfl, .regex hl hg ht⟩
      | none =>
        rw [ht] at h
        obtain ⟨-, h⟩ := refuse_ok h
        exact (unsupported_ok.mp h).elim

end

/-- Bring the variables of a quantifier into scope. The last builder has their nodes. -/
inductive Binds : List Eremos.Sexp → Locals → Builder → Locals → List Srt → Builder → Prop
  | nil (l : Locals) (b : Builder) : Binds [] l b l [] b
  | cons {x : String} {s : Eremos.Sexp} {xs : List Eremos.Sexp} {l l' : Locals} {b b1 b' : Builder}
      {T : Srt}
      {Ts : List Srt} {i : Nat} (hs : Eremos.Reader.readSort s b = .ok (T, b))
      (hm : Eremos.Reader.mk (.var l.depth T) [] x b = .ok (i, b1))
      (h : Binds xs { names := l.names.insert x (.term i), depth := l.depth + 1 } b1 l' Ts b') :
      Binds (.list [.symbol x, s] :: xs) l b l' (T :: Ts) b'

/-- The bindings of a `let`. -/
def binding (x : String × Eremos.Sexp) : Eremos.Sexp := .list [.symbol x.1, x.2]

/-- The value of `(_ bvN w)`, given `bvN`. -/
def wordName (f : String) : Option Nat :=
  f.dropPrefix? "bv" |>.bind fun n => if n.any (· == '_') then none else n.toNat?

/-- The operators with indices. -/
def indexedNames : List String := ["divisible", "extract", "zero_extend", "sign_extend", "repeat",
    "rotate_left",
  "rotate_right", "int_to_bv", "int2bv", "re.^", "re.loop"]

/-- The first step of reading a term. -/
inductive Starts (l : Locals) (b : Builder) : Eremos.Sexp → Sum Item (List Task) → Builder → Prop
  | numeral {n i : Nat} {b' : Builder} (h : (if b.realNumerals then Eremos.Reader.mkReal n
      else Eremos.Reader.mkInt n) b = .ok (i, b')) : Starts l b (.numeral n) (.inl (.term i)) b'
  | symbol {s : String} {i : Item} {b' : Builder} (h : Stands b l s i b') : Starts l b (.symbol s)
      (.inl i) b'
  | string {s : String} {t : Eremos.Text} {i : Nat} {b1 b' : Builder}
      (h1 : Eremos.Reader.parseText s b = .ok (t, b1)) (h2 : Eremos.Reader.mkText t b1 = .ok
         (i, b')) :
      Starts l b (.string s) (.inl (.term i)) b'
  | bits {a : String} {w n i : Nat} {b' : Builder} (h : Eremos.Reader.parseBits a = some (w, n))
      (hm : Eremos.Reader.mkWord w n b = .ok (i, b')) : Starts l b (.other a) (.inl (.term i)) b'
  | decimal {a : String} {q : Rat} {i : Nat} {b' : Builder} (h : Eremos.Reader.parseBits a = none)
      (hq : Eremos.Reader.parseDecimal a = some q) (hm : Eremos.Reader.mkReal q b = .ok (i, b')) :
      Starts l b (.other a) (.inl (.term i)) b'
  | word {f : String} {w n i : Nat} {b' : Builder} (h : wordName f = some n)
      (hm : Eremos.Reader.mkWord w n b = .ok (i, b')) :
      Starts l b (.list [.reserved "_", .symbol f, .numeral w]) (.inl (.term i)) b'
  | char {a : String} {w n i : Nat} {b' : Builder} (hp : Eremos.Reader.parseBits a = some (w, n)) (hm : Eremos.Reader.mkText [n] b = .ok (i, b')) :
      Starts l b (.list [.reserved "_", .symbol "char", .other a]) (.inl (.term i)) b'
  | letE {bs : List (String × Eremos.Sexp)} {body : Eremos.Sexp} (h : bs ≠ []) :
      Starts l b (.list [.reserved "let", .list (bs.map binding), body])
        (.inr (bs.map (.read ·.2 l) ++ [.bind (bs.map (·.1)) body l])) b
  | note {t : Eremos.Sexp} {as : List Eremos.Sexp} : Starts l b (.list (.reserved "!" :: t :: as))
      (.inr [.read t l]) b
  | named {t : Eremos.Sexp} {as : List Eremos.Sexp} {s : String} (hl : l.names.isEmpty)
      (hd : l.depth = 0) (hs : .symbol s ∈ as)
      (hc : EremosNames.hidesAny as = false → Eremos.Reader.textConstant? s = none) :
      Starts l b (.list (.reserved "!" :: t :: as)) (.inr [.read t l, .name s]) b
  | quantifier {exist : Bool} {xs : List Eremos.Sexp} {body body' : Eremos.Sexp}
      {ps : List (List Eremos.Sexp)} {l' : Locals}
      {Ts : List Srt} {b' : Builder} (h : xs ≠ []) (hx : Binds xs l b l' Ts b')
      (hp : Eremos.Reader.splitPatterns body = (body', ps)) :
      Starts l b (.list [.reserved (if exist then "exists" else "forall"), .list xs, body])
        (.inr ((body' :: ps.flatten).map (.read · l') ++
           [.quantify exist l.depth Ts (ps.map (·.length))])) b'
  | as {s : String} {x : Eremos.Sexp} {srt : Srt} (h : Eremos.Reader.readSort x b = .ok (srt, b)) :
      Starts l b (.list [.reserved "as", .symbol s, x]) (.inr [.read (.symbol s) l, .sort srt]) b
  | tester {f : String} {t : Eremos.Sexp} {d : Eremos.Datatype} {c k : Nat}
      (h : b.globals[f]? = some (.constructor d c k)) :
      Starts l b (.list [.list [.reserved "_", .symbol "is", .symbol f], t])
        (.inr [.read t l, .node (.test d c) "is" 1]) b
  | indexed {f : String} {ns : List Nat} {t : Eremos.Sexp} (h : f ∈ indexedNames) :
      Starts l b (.list [.list (.reserved "_" :: .symbol f :: ns.map .numeral), t])
        (.inr [.read t l, .indexed f ns]) b
  | app {s : String} {args : List Eremos.Sexp} {task : Task} (h : args ≠ [])
      (hl : l.names[s]? = none)
      (ht : Applies b s l.depth args.length task) :
      Starts l b (.list (.symbol s :: args)) (.inr (args.map (.read · l) ++ [task])) b

section

variable {b b' : Builder}

theorem attributes_same : ∀ {as : List Eremos.Sexp} {b b' : Builder} {n : Option String},
    Eremos.Reader.readAttributes as b = .ok (n, b') → b = b' := by
  intro as
  induction hk : as.length using Nat.strongRecOn generalizing as with
  | ind k ih =>
  intro b b' n h
  unfold Eremos.Reader.readAttributes at h
  split at h
  · exact (pure_ok.mp h).2
  · obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
    obtain rfl := ih _ (by subst hk; simp) rfl h1
    obtain ⟨-, h⟩ := refuse_ok h
    exact (pure_ok.mp h).2
  · exact (malformed_ok.mp h).elim
  · exact ih _ (by subst hk; simp) rfl h
  · exact ih _ (by subst hk; simp) rfl h
  · exact (pure_ok.mp h).2
  · exact (malformed_ok.mp h).elim

/-- The name that attributes give is one of them. -/
theorem attributes_mem : ∀ {as : List Eremos.Sexp} {b b' : Builder} {s : String},
    Eremos.Reader.readAttributes as b = .ok (some s, b') → .symbol s ∈ as := by
  intro as
  induction hk : as.length using Nat.strongRecOn generalizing as with
  | ind k ih =>
  intro b b' s h
  unfold Eremos.Reader.readAttributes at h
  split at h
  · cases (pure_ok.mp h).1
  · obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨-, h⟩ := refuse_ok h
    cases (pure_ok.mp h).1
    simp
  · exact (malformed_ok.mp h).elim
  · exact .tail _ (ih _ (by subst hk; simp) rfl h)
  · exact .tail _ (.tail _ (ih _ (by subst hk; simp) rfl h))
  · cases (pure_ok.mp h).1
  · exact (malformed_ok.mp h).elim

/-- That name is not a constant of the theory of strings, if no `:named` in the text gives one. -/
theorem attributes_shown : ∀ {as : List Eremos.Sexp} {b b' : Builder} {s : String},
    Eremos.Reader.readAttributes as b = .ok (some s, b') → EremosNames.hidesAny as = false →
      Eremos.Reader.textConstant? s = none := by
  intro as
  induction hk : as.length using Nat.strongRecOn generalizing as with
  | ind k ih =>
  intro b b' s h hs
  unfold Eremos.Reader.readAttributes at h
  split at h
  · cases (pure_ok.mp h).1
  · obtain ⟨m, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨-, h⟩ := refuse_ok h
    cases (pure_ok.mp h).1
    simp only [EremosNames.hidesAny, EremosNames.namesConstant, Bool.or_eq_false_iff] at hs
    simpa using hs.1.2
  · exact (malformed_ok.mp h).elim
  · rw [EremosNames.hidesAny, Bool.or_eq_false_iff] at hs
    exact ih _ (by subst hk; simp) rfl h hs.2
  · rw [EremosNames.hidesAny, Bool.or_eq_false_iff] at hs
    replace hs := hs.2
    rw [EremosNames.hidesAny, Bool.or_eq_false_iff] at hs
    exact ih _ (by subst hk; simp) rfl h hs.2
  · cases (pure_ok.mp h).1
  · exact (malformed_ok.mp h).elim

theorem binds_ok : ∀ {xs : List Eremos.Sexp} {b : Builder} {l l' : Locals} {Ts Ts' : List Srt},
    (forIn xs (l, Ts) fun x s => (match x with
      | .list [.symbol x, srt] => do
        let srt ← Eremos.Reader.readSort srt
        let i ← Eremos.Reader.mk (.var s.1.depth srt) [] x
        pure (ForInStep.yield (({ names := s.1.names.insert x (.term i), depth := s.1.depth + 1 } :
          Locals), srt :: s.2))
      | _ => do
        Eremos.Reader.malformed "expected a variable with its sort"
        pure (ForInStep.yield (s.1, s.2)) : ReadM _)) b = .ok ((l', Ts'), b') →
    ∃ Us, Ts' = Us.reverse ++ Ts ∧ Binds xs l b l' Us b' := by
  intro xs
  induction xs with
  | nil =>
    intro b l l' Ts Ts' h
    obtain ⟨h, rfl⟩ := pure_ok.mp h
    cases h
    exact ⟨[], rfl, .nil _ _⟩
  | cons x xs ih =>
    intro b l l' Ts Ts' h
    rw [List.forIn_cons] at h
    obtain ⟨s, b1, h1, h⟩ := bind_ok.mp h
    split at h1
    · obtain ⟨T, b2, h2, h1⟩ := bind_ok.mp h1
      obtain ⟨i, b3, h3, h1⟩ := bind_ok.mp h1
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h1
      obtain ⟨Us, rfl, hr⟩ := ih h
      obtain ⟨-, rfl⟩ := EremosSorts.form _ h2
      exact ⟨T :: Us, by simp, .cons h2 h3 hr⟩
    · obtain ⟨_, _, h1, -⟩ := bind_ok.mp h1
      exact (malformed_ok.mp h1).elim

theorem mapM_pure {α β : Type} {f : α → ReadM β} {g : β → α}
    (hf : ∀ {x y b b'}, f x b = .ok (y, b') → b = b' ∧ x = g y) : ∀ {xs : List α} {ys : List β}
       {b b' : Builder},
    xs.mapM f b = .ok (ys, b') → b = b' ∧ xs = ys.map g := by
  intro xs
  induction xs with
  | nil =>
    intro ys b b' h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    intro ys b b' h
    rw [List.mapM_cons] at h
    obtain ⟨y, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨ys, b2, h2, h⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    obtain ⟨rfl, rfl⟩ := hf h1
    obtain ⟨rfl, rfl⟩ := ih h2
    exact ⟨rfl, rfl⟩

theorem duplicates_ok {names : List String} {u : Unit}
    (h : Eremos.Reader.readBindings.checkDuplicates names b = .ok (u, b')) : b = b' ∧ names.Nodup := by
  have loop : ∀ (names : List String) (seen s : Std.TreeSet String) (b b' : Builder),
      (forIn names seen fun x seen => (do
        if seen.contains x then Eremos.Reader.malformed s!"{Eremos.Sexp.quote x} is bound twice"
        pure (ForInStep.yield (seen.insert x)) : ReadM _)) b = .ok (s, b') →
      b = b' ∧ names.Nodup ∧ ∀ x ∈ names, seen.contains x = false := by
    intro names
    induction names with
    | nil => intro seen s b b' h; exact ⟨(pure_ok.mp h).2, .nil, by simp⟩
    | cons x names ih =>
      intro seen s b b' h
      rw [List.forIn_cons] at h
      obtain ⟨s, b2, h2, h⟩ := bind_ok.mp h
      obtain ⟨hx, h2⟩ := refuse_ok h2
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h2
      obtain ⟨rfl, h3, h4⟩ := ih _ _ _ _ h
      simp only [Std.TreeSet.contains_insert, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h4
      refine ⟨rfl, List.nodup_cons.mpr ⟨fun hm => (h4 x hm).1 (by simp), h3⟩, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Bool.eq_false_iff.mpr hx
      · exact (h4 y hy).2
  unfold Eremos.Reader.readBindings.checkDuplicates at h
  obtain ⟨s, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨-, rfl⟩ := pure_ok.mp h
  obtain ⟨h2, h3, -⟩ := loop _ _ _ _ _ h1
  exact ⟨h2, h3⟩

theorem readBindings_ok {xs : List Eremos.Sexp} {bs : List (String × Eremos.Sexp)}
    (h : Eremos.Reader.readBindings xs b = .ok (bs, b')) : b = b' ∧ bs ≠ [] ∧
       xs = bs.map binding := by
  obtain ⟨cs, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨hc, h⟩ := refuse_ok h
  obtain ⟨_, b2, h2, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h
  obtain ⟨rfl, -⟩ := duplicates_ok h2
  obtain ⟨rfl, rfl⟩ := mapM_pure (g := binding) (by
    intro x y b b' h
    split at h
    · obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact ⟨rfl, rfl⟩
    · exact (malformed_ok.mp h).elim) h1
  exact ⟨rfl, by simpa using hc, rfl⟩

end

theorem start_ok {b b' : Builder} {l : Locals} {r : Sum Item (List Task)} {t : Eremos.Sexp}
    (hb : b.checking = none)
    (h : start t l b = .ok (r, b')) : Starts l b t r b' := by
  unfold start at h
  split at h
  · obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨_, _, h2, h1⟩ := bind_ok.mp h1
    obtain ⟨rfl, rfl⟩ := get_ok.mp h2
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact .numeral h1
  · rename_i s
    have h : start (.symbol s) l b = .ok (r, b') := by unfold start; exact h
    obtain ⟨i, rfl, h1⟩ := start_symbol hb h
    exact .symbol h1
  · obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨t, b2, h2, h1⟩ := bind_ok.mp h1
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact .string h2 h1
  · rename_i a
    cases hp : Eremos.Reader.parseBits a with
    | some p =>
      rw [hp] at h
      obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact .bits hp h1
    | none =>
      cases hq : Eremos.Reader.parseDecimal a with
      | some q =>
        rw [hp, hq] at h
        obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h
        obtain ⟨rfl, rfl⟩ := pure_ok.mp h
        exact .decimal hp hq h1
      | none =>
        rw [hp, hq] at h
        exact (unsupported_ok.mp h).elim
  · rename_i f w
    rw [← wordName.eq_def] at h
    cases hn : wordName f with
    | some n =>
      rw [hn] at h
      obtain ⟨_, b1, h1, h2⟩ := bind_ok.mp h
      obtain ⟨rfl, -⟩ := checkWidth_ok h1
      obtain ⟨-, h2⟩ := refuse_ok h2
      obtain ⟨i, b1, h1, h2⟩ := bind_ok.mp h2
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h2
      exact .word hn h1
    | none =>
      rw [hn] at h
      exact (unsupported_ok.mp h).elim
  · rename_i a
    cases hp : Eremos.Reader.parseBits a with
    | some p =>
      rw [hp] at h
      obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact .char hp h1
    | none =>
      rw [hp] at h
      exact (malformed_ok.mp h).elim
  · exact (malformed_ok.mp h).elim
  · exact (malformed_ok.mp h).elim
  · obtain ⟨bs, b1, h1, h2⟩ := bind_ok.mp h
    obtain ⟨rfl, hn, rfl⟩ := readBindings_ok h1
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h2
    rw [List.map_map]
    exact .letE hn
  · obtain ⟨-, h1⟩ := refuse_ok h
    obtain ⟨n, b1, h3, h2⟩ := bind_ok.mp h1
    obtain rfl := attributes_same h3
    clear h h1
    rename' h2 => h
    cases n with
    | none =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact .note
    | some n =>
      dsimp only at h
      split at h
      · rename_i hl
        obtain ⟨rfl, rfl⟩ := pure_ok.mp h
        simp only [Bool.and_eq_true, beq_iff_eq] at hl
        exact .named hl.1 hl.2 (attributes_mem h3) (attributes_shown h3)
      · obtain ⟨_, _, h, -⟩ := bind_ok.mp h
        exact (unsupported_ok.mp h).elim
  · rename_i w xs body _ _
    dsimp only at h
    split at h
    · rename_i hw
      obtain ⟨hx, h⟩ := refuse_ok h
      obtain ⟨⟨l', Ts⟩, b1, h1, h⟩ := bind_ok.mp h
      obtain ⟨Us, rfl, hr⟩ := binds_ok h1
      generalize hp : Eremos.Reader.splitPatterns body = p at h
      obtain ⟨body', ps⟩ := p
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      have hx : xs ≠ [] := by simpa using hx
      simp only [Bool.or_eq_true, beq_iff_eq] at hw
      rcases hw with rfl | rfl
      · simpa using Starts.quantifier (exist := false) hx hr hp
      · simpa using Starts.quantifier (exist := true) hx hr hp
    · obtain ⟨_, _, h, -⟩ := bind_ok.mp h
      exact (malformed_ok.mp h).elim
  · obtain ⟨srt, b1, h1, h2⟩ := bind_ok.mp h
    obtain ⟨-, rfl⟩ := EremosSorts.form _ h1
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h2
    exact .as h1
  · obtain ⟨-, h⟩ := decline_ok h
    exact (malformed_ok.mp h).elim
  · rename_i f args
    obtain ⟨_, _, h1, h2⟩ := bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := get_ok.mp h1
    clear h
    cases hg : b.globals[f]? with
    | none => rw [hg] at h2; exact (malformed_ok.mp h2).elim
    | some g =>
      rw [hg] at h2
      cases g with
      | constructor d c k =>
        obtain ⟨hn, h⟩ := refuse_ok h2
        obtain ⟨rfl, rfl⟩ := pure_ok.mp h
        obtain ⟨t, rfl⟩ : ∃ t, args = [t] := List.length_eq_one_iff.mp (by simpa using hn)
        exact .tester hg
      | _ => exact (malformed_ok.mp h2).elim
  · rename_i f is args _
    obtain ⟨ns, b1, h1, h2⟩ := bind_ok.mp h
    clear h
    rename' h2 => h
    obtain ⟨rfl, rfl⟩ : b = b1 ∧ is = ns.map .numeral := by
      refine mapM_pure ?_ h1
      intro x y b b' h
      split at h
      · obtain ⟨rfl, rfl⟩ := pure_ok.mp h
        exact ⟨rfl, rfl⟩
      · exact (unsupported_ok.mp h).elim
    dsimp only at h
    split at h
    · rename_i hf
      obtain ⟨hn, h⟩ := refuse_ok h
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      obtain ⟨t, rfl⟩ : ∃ t, args = [t] := List.length_eq_one_iff.mp (by simpa using hn)
      exact .indexed (by simpa [indexedNames] using hf)
    · obtain ⟨_, _, h, -⟩ := bind_ok.mp h
      exact (unsupported_ok.mp h).elim
  · obtain ⟨-, h⟩ := decline_ok h
    exact (malformed_ok.mp h).elim
  · rename_i f args
    have h : start (.list (.symbol f :: args)) l b = .ok (r, b') := by rw [start]; exact h
    obtain ⟨rfl, ha, hl, task, rfl, ht⟩ := start_app hb h
    exact .app ha hl ht
  · exact (malformed_ok.mp h).elim

variable {real : Bool} {scope : SortScope} {n : Nat} {top : Top} {items : List (String × LogosTheories.Item)}

theorem Within.after {b b' : Builder} (h : Within real scope n top items b) (ha : After b b') :
    Within real scope n top items b' := by
  have hn := ha.names
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := b'
  simp only [SameNames, Builder.mk.injEq, true_and] at hn
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hn
  exact {
    good := ha.good
    count := h.count
    sameSorts := h.sameSorts
    theorySorts := h.theorySorts
    below := h.below
    names := fun x g hx => (h.names x g hx).grow h.good ha.adds.nodes ha.adds.sorts (.refl _) fun _ _ _ h => h
    calls := h.calls.grow h.good ha.adds.nodes ha.adds.sorts rfl fun _ _ _ h => h
    bars := h.bars
    known := h.known
    testers := h.testers
    ascribed := h.ascribed
    theory := h.theory
    checking := h.checking
    numerals := h.numerals }

/-- After some steps the names still agree, and nodes were only added. -/
def Goes (real : Bool) (scope : SortScope) (n : Nat) (top : Top) (items : List (String × LogosTheories.Item))
    (b b' : Builder) : Prop :=
  Within real scope n top items b' ∧ Adds b b'

theorem Goes.trans {b b1 b' : Builder} (h : Goes real scope n top items b b1)
    (h' : Goes real scope n top items b1 b') : Goes real scope n top items b b' := ⟨h'.1, h.2.trans h'.2⟩

theorem After.goes {b b' : Builder} (ha : After b b') (h : Within real scope n top items b) :
    Goes real scope n top items b b' :=
  ⟨Within.after h ha, ha.adds⟩

section

variable {b b' : Builder} {tasks : List Task} {done : List Item} {R : Item × Builder}

theorem popArgs_ok {k : Nat} {is : List Nat} {rest : List Item}
    (h : Eremos.Reader.popArgs k done b = .ok ((is, rest), b')) :
    b = b' ∧ (done.take k).reverse = is.map .term ∧ rest = done.drop k := by
  obtain ⟨js, b1, h1, h2⟩ := bind_ok.mp h
  obtain ⟨h3, rfl⟩ := pure_ok.mp h2
  cases h3
  obtain ⟨rfl, h4⟩ := mapM_pure (g := Item.term) (by
    intro x y b b' h
    split at h
    · obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact ⟨rfl, rfl⟩
    · exact (malformed_ok.mp h).elim) h1
  exact ⟨rfl, h4, rfl⟩

theorem run_read {t : Eremos.Sexp} {l : Locals} (h : run (.read t l :: tasks) done b = .ok R) :
    ∃ r b1, start t l b = .ok (r, b1) ∧ (match r with
      | .inl i => run tasks (i :: done) b1 = .ok R
      | .inr new => run (new ++ tasks) done b1 = .ok R) := by
  rw [run] at h
  obtain ⟨r, b1, h1, h⟩ := bind_ok.mp h
  refine ⟨r, b1, h1, ?_⟩
  cases r <;> exact h

theorem run_node {op : Op} {name : String} {k : Nat} (h : run (.node op name k :: tasks) done b =
    .ok R) :
    ∃ is i b1, (done.take k).reverse = is.map .term ∧ Eremos.Reader.mk op is name b = .ok (i, b1) ∧
      run tasks (.term i :: done.drop k) b1 = .ok R := by
  rw [run] at h
  obtain ⟨⟨is, rest⟩, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hi, rfl⟩ := popArgs_ok h1
  obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h
  exact ⟨is, i, b1, hi, h1, h⟩

theorem run_distinct {k : Nat} (h : run (.distinct k :: tasks) done b = .ok R) :
    ∃ is i b1, (done.take k).reverse = is.map .term ∧
      (Eremos.Reader.mixed is "distinct" >>= Eremos.Reader.mkAllDistinct) b = .ok (i, b1) ∧
      run tasks (.term i :: done.drop k) b1 = .ok R := by
  rw [run] at h
  obtain ⟨⟨is, rest⟩, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hi, rfl⟩ := popArgs_ok h1
  obtain ⟨js, b1, h2, h⟩ := bind_ok.mp h
  obtain ⟨i, b2, h3, h⟩ := bind_ok.mp h
  exact ⟨is, i, b2, hi, bind_ok.mpr ⟨js, b1, h2, h3⟩, h⟩

/-- An operator is applied to terms, or to regular expressions. -/
theorem run_operator {x : String} {k : Nat} (h : run (.operator x k :: tasks) done b = .ok R) :
    ((∃ is i b1, (done.take k).reverse = is.map .term ∧ Eremos.Reader.applyOperator x is b = .ok
        (i, b1) ∧
      run tasks (.term i :: done.drop k) b1 = .ok R) ∨
    ((∃ r, .regex r ∈ done.take k) ∧ ∃ i b1, Eremos.Reader.applyTextOperator x (done.take k).reverse
        b = .ok (i, b1) ∧
      run tasks (i :: done.drop k) b1 = .ok R)) := by
  rw [run] at h
  split at h
  · rename_i hr
    obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h
    refine .inr ⟨?_, i, b1, h1, h⟩
    obtain ⟨r, hr, hm⟩ := List.any_eq_true.mp hr
    cases r with
    | term i => simp at hm
    | regex r => exact ⟨r, hr⟩
  · obtain ⟨⟨is, rest⟩, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨rfl, hi, rfl⟩ := popArgs_ok h1
    obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h
    exact .inl ⟨is, i, b1, hi, h1, h⟩

theorem run_text {x : String} {k : Nat} (h : run (.textOperator x k :: tasks) done b = .ok R) :
    ∃ i b1, Eremos.Reader.applyTextOperator x (done.take k).reverse b = .ok (i, b1) ∧
      run tasks (i :: done.drop k) b1 = .ok R := by
  rw [run] at h
  obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h
  exact ⟨i, b1, h1, h⟩

theorem run_indexed {x : String} {ns : List Nat} {j : Item}
    (h : run (.indexed x ns :: tasks) (j :: done) b = .ok R) :
    (∃ i k b1, j = .term i ∧ Eremos.Reader.applyIndexed x ns i b = .ok (k, b1) ∧
      run tasks (.term k :: done) b1 = .ok R) ∨
    ∃ r s, j = .regex r ∧ ((x = "re.^" ∧ ∃ n, ns = [n] ∧ s = .loop n n r) ∨
        x = "re.loop" ∧ ∃ m n, ns = [m, n] ∧ s = .loop m n r) ∧
      run tasks (.regex s :: done) b = .ok R := by
  cases j with
  | term i =>
    left
    rw [run] at h
    · obtain ⟨⟨is, rest⟩, b1, h1, h2⟩ := bind_ok.mp h
      obtain ⟨rfl, hi, rfl⟩ := popArgs_ok h1
      obtain ⟨k, b1, h1, h3⟩ := bind_ok.mp h2
      obtain rfl : is = [i] := by
        rcases is with _ | ⟨a, _ | ⟨b, is⟩⟩ <;> simp at hi ⊢
        exact hi.symm
      exact ⟨i, k, b1, rfl, h1, h3⟩
    · intro r _ _ h; cases h
    · intro r _ _ _ h; cases h
  | regex r =>
    right
    by_cases h1 : x = "re.^" ∧ ∃ n, ns = [n]
    · obtain ⟨rfl, n, rfl⟩ := h1
      rw [run] at h
      exact ⟨r, _, rfl, .inl ⟨rfl, n, rfl, rfl⟩, h⟩
    by_cases h2 : x = "re.loop" ∧ ∃ m n, ns = [m, n]
    · obtain ⟨rfl, m, n, rfl⟩ := h2
      rw [run] at h
      exact ⟨r, _, rfl, .inr ⟨rfl, m, n, rfl, rfl⟩, h⟩
    rw [run] at h
    · obtain ⟨⟨is, rest⟩, b1, h1, h⟩ := bind_ok.mp h
      obtain ⟨rfl, hi, rfl⟩ := popArgs_ok h1
      rcases is with _ | ⟨a, is⟩ <;> simp at hi
    · intro _ _ n _ hx hn; exact h1 ⟨hx, n, hn⟩
    · intro _ _ m n _ hx hn; exact h2 ⟨hx, m, n, hn⟩

theorem run_sort {srt : Srt} {j : Item} (h : run (.sort srt :: tasks) (j :: done) b = .ok R) :
    ∃ i, j = .term i ∧ b.sorts[i]? = some srt ∧ run tasks (j :: done) b = .ok R := by
  rw [run] at h
  obtain ⟨⟨is, rest⟩, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, hi, rfl⟩ := popArgs_ok h1
  obtain ⟨_, _, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := get_ok.mp h1
  rcases is with _ | ⟨a, _ | ⟨b, is⟩⟩ <;> simp at hi
  subst hi
  obtain ⟨hs, h2⟩ := refuse_ok h
  exact ⟨_, rfl, by simpa using hs, h2⟩

/-- The names in scope after a `let` of `names`. -/
def Locals.bind (l : Locals) (names : List String) (is : List Item) : Locals :=
  { l with names := (names.zip is).foldl (fun l x => l.insert x.1 x.2) l.names }

theorem run_let {names : List String} {body : Eremos.Sexp} {l : Locals}
    (h : run (.bind names body l :: tasks) done b = .ok R) :
    run (.read body (Locals.bind l names (done.take names.length).reverse) :: tasks)
      (done.drop names.length) b = .ok R := by
  rw [run] at h
  exact h

/-- What the name of a term stands for. -/
def named : Item → Global
  | .term i => .term i
  | .regex r => .regex r

/-- A term with `:named` declares a name. -/
theorem run_name {s : String} {j : Item} (h : run (.name s :: tasks) (j :: done) b = .ok R) :
    Eremos.Reader.isTheorySymbol s = false ∧ b.globals[s]? = none ∧
      run tasks (j :: done) { b with globals := b.globals.insert s (named j) } = .ok R := by
  rw [run] at h
  obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨rfl, ht, hg⟩ := EremosNames.checkFresh_ok h1
  obtain ⟨_, b1, h1, h⟩ := bind_ok.mp h
  obtain rfl := modify_ok.mp h1
  refine ⟨ht, hg, ?_⟩
  cases j <;> exact h

end

variable {b b' : Builder} {tasks : List Task} {done : List Item} {R : Item × Builder}

/-- Quantify over the variables, of which the last one comes first. -/
def closeAll (depth : Nat) (name : String) (xs : List (Srt × Nat)) (i : Nat) : ReadM Nat :=
  forIn xs i fun x i => do
    let i ← Eremos.Reader.mk (.forall (depth + x.2) x.1) [i] name
    pure (ForInStep.yield i)

theorem close_keeps {depth : Nat} {name : String} : ∀ {args : List Nat} (xs : List (Srt × Nat))
    {i : Nat}, i ∈ args →
    Keeps args oneNode (closeAll depth name xs i)
  | _, [], _, h => .pure (by simpa using h)
  | _, x :: xs, i, _ => by
    unfold closeAll
    rw [List.forIn_cons]
    refine .bind (Q := fun s => match s with | .yield i => [i] | .done i => [i])
      (.bind .mk fun _ => .pure (by simp)) fun s => ?_
    cases s
    · exact .pure (by simp)
    · exact close_keeps xs (by simp)

/-- The term `t` under quantifiers. -/
def closed (depth : Nat) : List (Srt × Nat) → SmtTerm → SmtTerm
  | [], t => t
  | x :: xs, t => closed depth xs (.forall (Eremos.boundName (depth + x.2)) x.1.toSmt t)

theorem close_ok {depth : Nat} {name : String} : ∀ {xs : List (Srt × Nat)} {b b' : Builder}
    {i k : Nat} {t : SmtTerm}, Good b →
    Is b i (.bool, t) → closeAll depth name xs i b = .ok (k, b') →
      Gives b b' k (.bool, closed depth xs t) := by
  intro xs
  induction xs with
  | nil =>
    intro b b' i k t hb hi h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨.refl hb, hi⟩
  | cons x xs ih =>
    intro b b' i k t hb hi h
    unfold closeAll at h
    rw [List.forIn_cons] at h
    obtain ⟨s, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨j, b2, h2, h1⟩ := bind_ok.mp h1
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h1
    obtain ⟨s, hs, ha, hj⟩ := mk1 hb hi h2
    obtain rfl := Option.some.inj hs
    obtain ⟨ha2, hk⟩ := ih ha.good hj h
    exact ⟨ha.trans ha2, hk⟩

theorem patterns_ok {i : Nat} : ∀ {ks : List Nat} {ts us : List Nat} {b b' : Builder},
    (forIn ks ts fun n ts => do
      if n == 0 || (← get).patterns.contains (i, ts.take n) then pure (ForInStep.yield (ts.drop n))
      else
        modify fun b => { b with patterns := b.patterns.push (i, ts.take n) }
        pure (ForInStep.yield (ts.drop n)) : ReadM _) b = .ok (us, b') →
    Good b → (∀ t ∈ ts, t < b.nodes.size) → After b b' := by
  intro ks
  induction ks with
  | nil =>
    intro ts us b b' h hb ht
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact .refl hb
  | cons k ks ih =>
    intro ts us b b' h hb ht
    rw [List.forIn_cons] at h
    obtain ⟨s, b1, h1, h⟩ := bind_ok.mp h
    obtain ⟨_, _, h2, h1⟩ := bind_ok.mp h1
    obtain ⟨rfl, rfl⟩ := get_ok.mp h2
    split at h1
    · obtain ⟨rfl, rfl⟩ := pure_ok.mp h1
      exact ih h hb fun t h => ht t (List.mem_of_mem_drop h)
    · obtain ⟨_, b2, h2, h1⟩ := bind_ok.mp h1
      obtain rfl := modify_ok.mp h2
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h1
      have : After b { b with patterns := b.patterns.push (i, ts.take k) } :=
        ⟨⟨hb.1, hb.2, hb.3, hb.4, by
          intro p hp t h
          rcases Array.mem_push.mp hp with hp | rfl
          · exact hb.5 p hp t h
          · exact ht t (List.mem_of_mem_take h)⟩, ⟨.refl _, .refl _, rfl⟩, rfl⟩
      exact this.trans (ih h this.good fun t h => ht t (List.mem_of_mem_drop h))

/-- The name of a quantifier. -/
def quantifierName (exist : Bool) : String := if exist then "exists" else "forall"

/-- The end of a quantifier: `i` is the body, `ts` are the terms of its patterns. -/
def close (exist : Bool) (depth : Nat) (Ts : List Srt) (ks ts : List Nat) (i : Nat) : ReadM Nat :=
    do
  let i' ← closeAll depth (quantifierName exist) Ts.zipIdx.reverse i
  let _ ← (forIn ks ts fun n ts => do
    if n == 0 || (← get).patterns.contains (i', ts.take n) then pure (ForInStep.yield (ts.drop n))
    else
      modify fun b => { b with patterns := b.patterns.push (i', ts.take n) }
      pure (ForInStep.yield (ts.drop n)) : ReadM _)
  if exist then Eremos.Reader.mkNot i' (quantifierName exist) else pure i'

theorem run_quantify {exist : Bool} {depth : Nat} {Ts : List Srt} {ks : List Nat} {ps : List Item}
    {j : Item}
    (hk : ps.length = ks.sum) (h : run (.quantify exist depth Ts ks :: tasks) (ps ++ j :: done) b =
       .ok R) :
    ∃ a ts i k b1 b2, j = .term a ∧ ps.reverse = ts.map .term ∧
      (if exist then Eremos.Reader.mkNot a (quantifierName exist) else pure a) b = .ok (i, b1) ∧
      close exist depth Ts ks ts i b1 = .ok (k, b2) ∧ run tasks (.term k :: done) b2 = .ok R := by
  rw [run] at h
  obtain ⟨⟨ts, rest⟩, b1, h1, h2⟩ := bind_ok.mp h
  clear h
  obtain ⟨rfl, ht, rfl⟩ := popArgs_ok h1
  rw [← hk, List.drop_left] at h2
  rw [← hk, List.take_left] at ht
  obtain ⟨⟨is, rest⟩, b1, h1, h3⟩ := bind_ok.mp h2
  clear h2
  obtain ⟨rfl, hi, rfl⟩ := popArgs_ok h1
  rcases is with _ | ⟨a, _ | ⟨_, is⟩⟩ <;> simp at hi
  subst hi
  cases exist with
  | true =>
    obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h3
    obtain ⟨i', b2, h2, h⟩ := bind_ok.mp h
    obtain ⟨us, b3, h4, h⟩ := bind_ok.mp h
    obtain ⟨k, b4, h5, h⟩ := bind_ok.mp h
    exact ⟨a, ts, i, k, b1, b4, rfl, ht, h1, bind_ok.mpr ⟨_, _, h2, bind_ok.mpr ⟨_, _, h4, h5⟩⟩, h⟩
  | false =>
    obtain ⟨i, b1, h1, h⟩ := bind_ok.mp h3
    obtain ⟨i', b2, h2, h⟩ := bind_ok.mp h
    obtain ⟨us, b3, h4, h⟩ := bind_ok.mp h
    exact ⟨a, ts, i, i', b1, b3, rfl, ht, h1,
      bind_ok.mpr ⟨_, _, h2, bind_ok.mpr ⟨_, _, h4, pure_ok.mpr ⟨rfl, rfl⟩⟩⟩, h⟩

theorem close_after {exist : Bool} {depth : Nat} {Ts : List Srt} {ks ts : List Nat} {i k : Nat}
    (hb : Good b)
    (hi : i < b.nodes.size) (ht : ∀ t ∈ ts, t < b.nodes.size) (h : close exist depth Ts ks ts i b =
       .ok (k, b')) :
    After b b' ∧ k < b'.nodes.size := by
  obtain ⟨i', b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, b2, h2, h⟩ := bind_ok.mp h
  obtain ⟨ha1, hi1⟩ := (close_keeps _ (List.mem_singleton_self i)).after hb (by simpa using hi) h1
  have ha2 := patterns_ok h2 ha1.good (ha1.lt ht)
  cases exist with
  | true =>
    obtain ⟨ha3, hk⟩ := (keeps_not (args := [])).after ha2.good (by simp) h
    exact ⟨(ha1.trans ha2).trans ha3, by simpa using hk⟩
  | false =>
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨ha1.trans ha2, by simpa using ha2.lt hi1⟩

/-- The term of a quantifier. -/
theorem close_term {exist : Bool} {depth : Nat} {Ts : List Srt} {ks ts : List Nat} {i k : Nat}
    {t : SmtTerm} (hb : Good b)
    (hi : Is b i (.bool, t)) (ht : ∀ t ∈ ts, t < b.nodes.size) (h : close exist depth Ts ks ts i b =
       .ok (k, b')) :
    Gives b b' k (.bool, let u := closed depth Ts.zipIdx.reverse t; if exist then .not u else
      u) := by
  obtain ⟨i', b1, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, b2, h2, h⟩ := bind_ok.mp h
  obtain ⟨ha1, hi1⟩ := close_ok hb hi h1
  have ha2 := patterns_ok h2 ha1.good (ha1.lt ht)
  have hi2 := hi1.after ha1.good ha2
  cases exist with
  | true =>
    obtain ⟨-, ha3, hk⟩ := mkNot_ok ha2.good hi2 h
    exact ⟨(ha1.trans ha2).trans ha3, hk⟩
  | false =>
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨ha1.trans ha2, hi2⟩

end Noesis.EremosNodes
