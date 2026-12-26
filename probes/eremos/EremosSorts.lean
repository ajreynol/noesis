import Std.Data.String.ToNat
import EremosNodes
import EremosTheories

/-!
# The sorts that Eremos reads

If Noesis reads a sort, and Eremos does too, then it is the same sort (`readSort_ok`). This holds
where the names of sorts stand for the same (`SortNames`).
-/

namespace Noesis.EremosSorts

set_option autoImplicit false

open Smtm SmtEval
open EremosLexer (atomOf ofSexp ofSexps ofSexps_eq)
open EremosNodes (bind_ok pure_ok get_ok modify_ok malformed_ok unsupported_ok)
open SmtLib (symbolName numeralValue)
open SmtLib.Syntax (SortExpr SortDef SortScope)
open Eremos (Srt Builder ReadM)

/-! ## Atoms -/

theorem isDigit_eq (c : Char) : Lexer.isDigit c = c.isDigit := by
  rw [Bool.eq_iff_iff, Char.isDigit_iff_toNat]
  simp only [Lexer.isDigit, Lexer.inRange, Bool.and_eq_true, decide_eq_true_eq]

/-- A symbol is one for Eremos too, or else a word that Eremos reserves for a command. -/
theorem atomOf_symbol {a n : String} (h : symbolName a = some n) :
    atomOf a.toList = .symbol n ∨ atomOf a.toList = .reserved n ∧ a = n := by
  unfold symbolName at h
  split at h
  · rename_i rest hl
    rw [hl]
    split at h
    · rename_i inner hr
      obtain rfl := Option.some.inj h
      have : rest = inner.reverse ++ ['|'] := by
        have := congrArg List.reverse hr
        simpa using this
      left
      rw [this]
      simp [atomOf]
    · contradiction
  · rename_i c s _ hl
    split at h
    · contradiction
    · rename_i hc
      obtain rfl := Option.some.inj h
      simp only [not_or] at hc
      obtain ⟨h1, h2, h3, h4, -⟩ := hc
      rename_i hbar
      have h5 : c ≠ '|' := hbar
      have ha : String.ofList (c :: s) = a := by rw [← hl]; simp
      rw [hl]
      simp only [atomOf, h2, h3, h4, h5, isDigit_eq, h1, ite_false, ha, Bool.false_eq_true]
      split
      · exact .inr (by simp)
      · exact .inl rfl
  · contradiction

/-- A word that Eremos reserves is written without bars. -/
theorem atomOf_reserved {a n : String} (h : atomOf a.toList = .reserved n) : a = n := by
  generalize hl : a.toList = l at h
  have ha : String.ofList l = a := by rw [← hl]; simp
  cases l with
  | nil => contradiction
  | cons c s =>
    simp only [atomOf] at h
    repeat' split at h
    all_goals first | contradiction | exact ha.symm.trans (Eremos.Sexp.reserved.inj h)

theorem atomOf_numeral {a : String} {n : Nat} (h : numeralValue a = some n) :
    atomOf a.toList = .numeral n := by
  have key : ∀ (c : Char) (s : List Char), a.toList = c :: s → c.isDigit = true →
      s.all Char.isDigit = true →
      (c :: s).foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0 = n →
      atomOf a.toList = .numeral n := by
    intro c s hl hc hs hn
    have ha : String.ofList (c :: s) = a := by rw [← hl]; simp
    have hd : ∀ x ∈ a.toList, x.isDigit = true := by
      rw [hl]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact List.all_eq_true.mp hs x hx
    have hnat : a.toNat? = some n := by
      have hu : a.toList.filter (· != '_') = a.toList := List.filter_eq_self.mpr fun x hx => by
        have := hd x hx
        simp only [bne_iff_ne]
        rintro rfl
        exact absurd this (by decide)
      rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit (by rintro rfl; simp at hl) hd),
        hu, Nat.ofDigitChars_eq_foldl, hl, hn]
    have hne : ∀ d : Char, d.isDigit = false → c ≠ d := fun d hd e => by rw [e, hd] at hc; contradiction
    rw [hl]
    simp only [atomOf, hne '|' (by decide), hne '"' (by decide), hne ':' (by decide),
      hne '#' (by decide), isDigit_eq, hc, ite_true, ite_false, ha, hnat]
    rw [ite_eq_left]
    · rfl
    · simpa [isDigit_eq] using hs
  unfold numeralValue at h
  split at h
  · rename_i hl
    obtain rfl := Option.some.inj h
    exact key '0' [] hl (by decide) rfl (by decide)
  · rename_i c cs _ hl
    split at h
    · rename_i hc
      exact key c cs hl hc.1 hc.2.2 (Option.some.inj h)
    · contradiction
  · contradiction

/-! ## What the names of sorts stand for -/

/-- The sorts that have names from the start. -/
def theorySorts : List String := ["Bool", "Int", "Real", "BitVec", "Array", "String", "RegLan"]

/-- What Noesis knows about a name, and what Eremos does. -/
inductive SameSort : Option SortDef → Option Srt → Prop
  | none : SameSort none none
  | declared (k : Nat) : SameSort (some (.declared k)) (some (.declared (k + 1)))
  | defined (body : SortExpr) (srt : Srt)
      (h : ∀ T, LogosTheories.readSort body = some T → T = srt.toSmt)
      (hd : ∀ x block, body ≠ .datatype x block) :
      SameSort (some (.defined [] body)) (some srt)

/-- Names of sorts stand for the same. `n` sorts are declared so far. -/
structure SortNames (scope : SortScope) (n : Nat) (b : Builder) : Prop where
  count : b.declaredSorts = n + 1
  names : ∀ x, SameSort (scope.lookup x) b.sortNames[x]?
  theory : ∀ x ∈ theorySorts, scope.lookup x = none

/-- `s'` is `s` without the names of `scope`. A file without such names is left as it is. -/
def Expands (scope : SortScope) (s s' : SortExpr) : Prop :=
  s.expand scope = some s' ∨ scope = [] ∧ s' = s

theorem sort_form {x : Sexp} {s : SortExpr} (h : SmtLib.Syntax.sort x = some s) :
    (∃ a, s = .name a) ∨ (∃ f a as, s = .app f (a :: as)) ∨ ∃ f is, s = .indexed f is := by
  unfold SmtLib.Syntax.sort at h
  split at h
  · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inl ⟨a, rfl⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨f, -, is, -, rfl⟩ := h
    exact .inr (.inr ⟨f, is, rfl⟩)
  · simp only [SmtLib.Syntax.sorts, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨f, -, _, ⟨a, -, as, -, rfl⟩, rfl⟩ := h
    exact .inr (.inl ⟨f, a, as, rfl⟩)
  · contradiction

/-- No name of a sort stands for a datatype yet, and no text writes one. -/
theorem expands_plain {scope : SortScope} {n : Nat} {b : Builder} {x : Sexp} {s s' : SortExpr}
    (hn : SortNames scope n b) (hs : SmtLib.Syntax.sort x = some s) (he : Expands scope s s')
    (y : String) (block : List (String × List (List SortExpr))) : s' ≠ .datatype y block := by
  rintro rfl
  rcases sort_form hs with ⟨a, rfl⟩ | ⟨f, a, as, rfl⟩ | ⟨f, is, rfl⟩ <;>
    rcases he with he | ⟨-, he⟩ <;> try contradiction
  · simp only [SortExpr.expand, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨m, -, he⟩ := he
    have := hn.names m
    generalize scope.lookup m = o at he this
    generalize b.sortNames[m]? = o' at this
    cases this with
    | none => simp at he
    | declared => simp at he
    | defined body _ _ hd =>
      simp only [ite_true, Option.some.injEq] at he
      exact hd _ _ he
  · simp only [SortExpr.expand, SortExpr.expandAll, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at he
    obtain ⟨m, -, _, ⟨c, -, cs, -, rfl⟩, he⟩ := he
    have := hn.names m
    generalize scope.lookup m = o at he this
    generalize b.sortNames[m]? = o' at this
    cases this with
    | none =>
      simp only [Option.some.injEq] at he
      unfold SortExpr.apply at he
      split at he
      · split at he <;> contradiction
      · contradiction
    | declared => simp at he
    | defined => simp at he
  · simp [SortExpr.expand] at he

theorem checkWidth_ok {w : Nat} {b b' : Builder} {u : Unit}
    (h : Eremos.Reader.checkWidth w b = .ok (u, b')) : w ≠ 0 ∧ b = b' := by
  unfold Eremos.Reader.checkWidth at h
  split at h
  · simp [bind_ok, malformed_ok] at h
  · rename_i hw
    split at h
    · simp [unsupported_ok] at h
    · exact ⟨hw, ((pure_ok ..).mp h).2⟩

/-- The forms of sorts that Eremos reads. -/
inductive Form (b : Builder) : Eremos.Sexp → Srt → Prop
  | bool : Form b (.symbol "Bool") .bool
  | int : Form b (.symbol "Int") .int
  | real : Form b (.symbol "Real") .real
  | string : Form b (.symbol "String") .string
  | name {x : String} {srt : Srt} (h : b.sortNames[x]? = some srt) : Form b (.symbol x) srt
  | word {w : Nat} (h : w ≠ 0) : Form b (.list [.reserved "_", .symbol "BitVec", .numeral w]) (.word w)
  | array {t1 t2 : Eremos.Sexp} {s1 s2 : Srt} (h1 : Eremos.Reader.readSort t1 b = .ok (s1, b))
      (h2 : Eremos.Reader.readSort t2 b = .ok (s2, b)) :
      Form b (.list [.symbol "Array", t1, t2]) (.array s1 s2)

theorem form : ∀ (x : Eremos.Sexp) {b b' : Builder} {srt : Srt},
    Eremos.Reader.readSort x b = .ok (srt, b') → Form b x srt ∧ b = b' := by
  intro x
  induction hx : sizeOf x using Nat.strongRecOn generalizing x with
  | ind k ih =>
  intro b b' srt h
  have he := Eremos.Reader.readSort.eq_def x
  split at he <;> rw [he] at h
  · obtain ⟨rfl, rfl⟩ := pure_ok.mp h; exact ⟨.bool, rfl⟩
  · obtain ⟨rfl, rfl⟩ := pure_ok.mp h; exact ⟨.int, rfl⟩
  · obtain ⟨rfl, rfl⟩ := pure_ok.mp h; exact ⟨.real, rfl⟩
  · obtain ⟨rfl, rfl⟩ := pure_ok.mp h; exact ⟨.string, rfl⟩
  · rename_i y _ _ _ _
    simp only [bind_ok, get_ok] at h
    obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
    cases hs : b.sortNames[y]? with
    | none => simp only [hs, unsupported_ok] at h
    | some t =>
      simp only [hs, pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨.name hs, rfl⟩
  · simp only [bind_ok, pure_ok] at h
    obtain ⟨_, _, hw, rfl, rfl⟩ := h
    obtain ⟨hw', rfl⟩ := checkWidth_ok hw
    exact ⟨.word hw', rfl⟩
  · simp only [bind_ok] at h
    obtain ⟨s1, b1, h1, s2, b2, h2, h⟩ := h
    obtain ⟨-, rfl⟩ := ih _ (by simp at hx; omega) _ rfl h1
    obtain ⟨-, rfl⟩ := ih _ (by simp at hx; omega) _ rfl h2
    split at h
    · simp only [bind_ok, unsupported_ok, false_and, exists_false] at h
    · obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact ⟨.array h1 h2, rfl⟩
  · simp only [unsupported_ok] at h
  · simp only [malformed_ok] at h

theorem symbol_ok {a s : String} (h : SmtLib.Syntax.symbol a = some s) :
    s = a ∧ ∃ n, symbolName a = some n := by
  unfold SmtLib.Syntax.symbol at h
  split at h
  · rename_i hs
    exact ⟨(Option.some.inj h).symm, Option.isSome_iff_exists.mp hs⟩
  · contradiction

theorem atomOf_list {a : List Char} (xs : List Eremos.Sexp) : atomOf a ≠ .list xs := by
  cases a with
  | nil => simp [atomOf]
  | cons c s =>
    simp only [atomOf]
    repeat' split
    all_goals simp

theorem ofSexp_reserved {x : Sexp} {n : String} (h : ofSexp x = .reserved n) : x = .atom n := by
  cases x with
  | atom a => rw [ofSexp] at h; rw [atomOf_reserved h]
  | expr xs => rw [ofSexp] at h; contradiction

/-- An atom that Noesis reads as a symbol, and Eremos as `n`. -/
theorem ofSexp_symbol {x : Sexp} {n : String} (h : ofSexp x = .symbol n) :
    ∃ a, x = .atom a ∧ ∀ m, symbolName a = some m → m = n := by
  cases x with
  | atom a =>
    rw [ofSexp] at h
    refine ⟨a, rfl, fun m hm => ?_⟩
    rcases atomOf_symbol hm with h' | ⟨h', -⟩ <;> rw [h'] at h
    · exact Eremos.Sexp.symbol.inj h
    · contradiction
  | expr xs => rw [ofSexp] at h; contradiction

theorem ofSexps_three {xs : List Sexp} {a b c : Eremos.Sexp} (h : ofSexps xs = [a, b, c]) :
    ∃ x y z, xs = [x, y, z] ∧ ofSexp x = a ∧ ofSexp y = b ∧ ofSexp z = c := by
  rw [ofSexps_eq] at h
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at h
  exact ⟨x, y, z, rfl, h⟩

/-- A name that the file does not declare stands for itself. -/
theorem expands_name {scope : SortScope} {a n : String} {s' : SortExpr} (ha : symbolName a = some n)
    (hn : symbolName n = some n) (hs : scope.lookup n = none) (h : Expands scope (.name a) s') :
    ∃ m, s' = .name m ∧ symbolName m = some n := by
  rcases h with h | ⟨-, rfl⟩
  · simp only [SortExpr.expand, ha, hs, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq] at h
    exact ⟨n, h.symm, hn⟩
  · exact ⟨a, rfl, ha⟩

/-- **If Noesis reads a sort and Eremos does too, then it is the same one.** -/
theorem readSort_ok : ∀ (x : Sexp) {scope : SortScope} {n : Nat} {b b' : Builder} {s s' : SortExpr}
    {T : SmtType} {srt : Srt}, SortNames scope n b → SmtLib.Syntax.sort x = some s →
    Expands scope s s' → LogosTheories.readSort s' = some T →
    Eremos.Reader.readSort (ofSexp x) b = .ok (srt, b') → T = srt.toSmt ∧ b = b' := by
  intro x
  induction hz : sizeOf x using Nat.strongRecOn generalizing x with
  | ind k ih =>
  intro scope n b b' s s' T srt hn hs he hT h
  obtain ⟨hf, rfl⟩ := form _ h
  refine ⟨?_, rfl⟩
  clear h
  -- A sort of the theory.
  have theory : ∀ m, ofSexp x = .symbol m → m ∈ theorySorts → symbolName m = some m →
      ∃ k, s' = .name k ∧ symbolName k = some m := by
    intro m hx hm hmm
    obtain ⟨a, rfl, ha⟩ := ofSexp_symbol hx
    simp only [SmtLib.Syntax.sort, Option.map_eq_map, Option.map_eq_some_iff] at hs
    obtain ⟨a', ha', rfl⟩ := hs
    obtain ⟨rfl, k, hk⟩ := symbol_ok ha'
    obtain rfl := ha k hk
    exact expands_name hk hmm (hn.theory _ hm) he
  generalize ho : ofSexp x = o at hf
  cases hf with
  | bool =>
    obtain ⟨k, rfl, hk⟩ := theory _ ho (by decide) (by decide)
    simpa [LogosTheories.readSort, hk, Srt.toSmt] using hT.symm
  | int =>
    obtain ⟨k, rfl, hk⟩ := theory _ ho (by decide) (by decide)
    simpa [LogosTheories.readSort, hk, Srt.toSmt] using hT.symm
  | real =>
    obtain ⟨k, rfl, hk⟩ := theory _ ho (by decide) (by decide)
    simpa [LogosTheories.readSort, hk, Srt.toSmt] using hT.symm
  | string =>
    obtain ⟨k, rfl, hk⟩ := theory _ ho (by decide) (by decide)
    simpa [LogosTheories.readSort, hk, Srt.toSmt] using hT.symm
  | name h =>
    rename_i y
    obtain ⟨a, rfl, ha⟩ := ofSexp_symbol ho
    simp only [SmtLib.Syntax.sort, Option.map_eq_map, Option.map_eq_some_iff] at hs
    obtain ⟨a', ha', rfl⟩ := hs
    obtain ⟨rfl, k, hk⟩ := symbol_ok ha'
    obtain rfl := ha k hk
    have hsame := hn.names k
    rw [h] at hsame
    have he : SortExpr.expand scope (.name a') = some s' := by
      rcases he with he | ⟨rfl, -⟩
      · exact he
      · cases hsame
    simp only [SortExpr.expand, hk, Option.bind_eq_bind, Option.bind_some] at he
    generalize scope.lookup k = d at hsame he
    cases hsame with
    | declared j =>
      obtain rfl := Option.some.inj he
      exact (Option.some.inj hT).symm
    | defined body _ hb _ =>
      simp only [ite_true, Option.some.injEq] at he
      exact hb T (he ▸ hT)
  | word hw =>
    rename_i w
    obtain ⟨xs, rfl⟩ : ∃ xs, x = .expr xs := by
      cases x with
      | atom a => rw [ofSexp] at ho; exact absurd ho (atomOf_list _)
      | expr xs => exact ⟨xs, rfl⟩
    rw [ofSexp] at ho
    obtain ⟨x1, x2, x3, rfl, h1, h2, h3⟩ := ofSexps_three (Eremos.Sexp.list.inj ho)
    obtain rfl := ofSexp_reserved h1
    obtain ⟨a, rfl, ha⟩ := ofSexp_symbol h2
    simp only [SmtLib.Syntax.sort, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
    obtain ⟨a', ha', is, ⟨i, hi, _, rfl, rfl⟩, rfl⟩ := hs
    obtain ⟨rfl, -⟩ := symbol_ok ha'
    obtain rfl : s' = .indexed a' [i] := by
      rcases he with he | ⟨-, he⟩
      · simpa [SortExpr.expand] using he.symm
      · exact he
    obtain ⟨c, rfl⟩ : ∃ c, x3 = .atom c := by
      cases x3 with
      | atom c => exact ⟨c, rfl⟩
      | expr xs => simp [SmtLib.Syntax.index] at hi
    have hi : c = i := by
      simp only [SmtLib.Syntax.index] at hi
      split at hi
      · exact Option.some.inj hi
      · contradiction
    subst hi
    rw [LogosTheories.readSort.eq_def] at hT
    split at hT <;> try contradiction
    rename_i j hj
    obtain ⟨rfl, hj'⟩ := SortExpr.indexed.inj hj
    obtain rfl := (List.cons.inj hj').1
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hT
    obtain ⟨v, hv, hT⟩ := hT
    rw [ofSexp, atomOf_numeral hv] at h3
    obtain rfl := Eremos.Sexp.numeral.inj h3
    rw [ite_eq_right hw] at hT
    exact (Option.some.inj hT).symm
  | array h1 h2 =>
    rename_i t1 t2 s1 s2
    obtain ⟨xs, rfl⟩ : ∃ xs, x = .expr xs := by
      cases x with
      | atom a => rw [ofSexp] at ho; exact absurd ho (atomOf_list _)
      | expr xs => exact ⟨xs, rfl⟩
    rw [ofSexp] at ho
    obtain ⟨x1, x2, x3, rfl, hx1, rfl, rfl⟩ := ofSexps_three (Eremos.Sexp.list.inj ho)
    obtain ⟨a, rfl, ha⟩ := ofSexp_symbol hx1
    have hne : a ≠ "_" := by rintro rfl; rw [ofSexp] at hx1; contradiction
    rw [SmtLib.Syntax.sort.eq_3 _ _ _ (by simp [hne])] at hs
    simp only [SmtLib.Syntax.sorts, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hs
    obtain ⟨a', ha', _, ⟨e1, he1, _, ⟨e2, he2, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hs
    obtain ⟨rfl, k, hk⟩ := symbol_ok ha'
    obtain rfl := ha k hk
    obtain ⟨f, e1', e2', rfl, hf, he1', he2'⟩ : ∃ f e1' e2', s' = .app f [e1', e2'] ∧
        symbolName f = some "Array" ∧ Expands scope e1 e1' ∧ Expands scope e2 e2' := by
      rcases he with he | ⟨rfl, rfl⟩
      · have hl := hn.theory "Array" (by decide)
        simp only [SortExpr.expand, hk, SortExpr.expandAll, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at he
        obtain ⟨_, rfl, _, ⟨e1', h1', _, ⟨e2', h2', _, rfl, rfl⟩, rfl⟩, he⟩ := he
        rw [hl] at he
        obtain rfl := Option.some.inj he
        exact ⟨"Array", e1', e2', rfl, by decide, .inl h1', .inl h2'⟩
      · exact ⟨a', e1, e2, rfl, hk, .inr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩
    rw [LogosTheories.readSort.eq_def] at hT
    split at hT <;> try contradiction
    · rename_i hj
      obtain ⟨rfl, -⟩ := SortExpr.app.inj hj
      exact absurd hf (by decide)
    · rename_i hj
      simp only [SortExpr.app.injEq, List.cons.injEq, and_true] at hj
      obtain ⟨-, rfl, rfl⟩ := hj
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hT
      obtain ⟨T1, hT1, T2, hT2, rfl⟩ := hT
      obtain ⟨rfl, -⟩ := ih _ (by simp at hz; omega) x2 rfl hn he1 he1' hT1 h1
      obtain ⟨rfl, -⟩ := ih _ (by simp at hz; omega) x3 rfl hn he2 he2' hT2 h2
      rfl
    · rename_i hj
      simp at hj
    · rename_i hj
      simp at hj
    · rename_i hj
      obtain ⟨rfl, -⟩ := SortExpr.app.inj hj
      exact absurd hf (by decide)

end Noesis.EremosSorts
