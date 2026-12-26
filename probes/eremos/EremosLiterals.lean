import EremosSorts
import Batteries.Data.String.Lemmas
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.IntervalCases

/-!
# The constants that Eremos reads

A constant that Noesis reads as a bit-vector, a decimal or a string has the same value for Eremos.
-/

namespace Noesis.EremosSyntax

set_option autoImplicit false

open SmtLib (literalValue numeralValue symbolName digitsValue stringCodes escape)
open EremosLexer (atomOf)
open EremosNodes (bind_ok pure_ok unsupported_ok)
open Eremos.Reader (parseBits parseDecimal)
open String (Slice)
open String.Slice.Pattern (SearchStep ToForwardSearcher)
open String.Slice.Pattern.Model (IsValidSearchFrom
  ForwardStringSearcher.matchesAt_iff_splits ForwardStringSearcher.isLongestMatchAt_iff)

/-! ## Bit-vectors -/

/-- Eremos's value of a digit. -/
def digit (base : Nat) (d : Char) : Nat :=
  if d.isDigit then d.toNat - '0'.toNat
  else if 'a' ≤ d ∧ d ≤ 'f' then d.toNat - 'a'.toNat + 10
  else if 'A' ≤ d ∧ d ≤ 'F' then d.toNat - 'A'.toNat + 10
  else base

theorem digits_ok {base : Nat} (g : Char → Nat) : ∀ (ds : List Char) (n : Nat),
    (∀ d ∈ ds, digit base d = g d ∧ g d < base) →
    (ds.foldlM (init := n) fun n d => if digit base d < base then some (base * n + digit base d)
       else none) =
      some (ds.foldl (fun n d => base * n + g d) n)
  | [], _, _ => rfl
  | d :: ds, n, h => by
    obtain ⟨h1, h2⟩ := h d (by simp)
    rw [List.foldlM_cons, h1, ite_eq_left h2]
    exact digits_ok g ds _ fun d h' => h d (by simp [h'])

/-- Noesis's value of a digit. -/
def digit' (d : Char) : Nat := if d.isDigit then d.toNat - '0'.toNat else d.toLower.toNat -
    'a'.toNat + 10

theorem char_toNat (d : Char) : Char.ofNat d.toNat = d := Char.ofNat_toNat d

theorem hex_digit {d : Char} (h : (d.isDigit || ('a' ≤ d && d ≤ 'f') || ('A' ≤ d && d ≤ 'F')) =
    true) :
    digit 16 d = digit' d ∧ digit' d < 16 := by
  have hd : (48 ≤ d.toNat ∧ d.toNat ≤ 57) ∨ (97 ≤ d.toNat ∧ d.toNat ≤ 102) ∨ (65 ≤ d.toNat ∧
    d.toNat ≤ 70) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Char.isDigit_iff_toNat] at h
    rcases h with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hc := char_toNat d
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> generalize d.toNat = k at h1 h2 hc <;>
    subst hc <;>
    interval_cases k <;> decide

theorem parse_digits {base bits w : Nat} {ds : List Char} {o : Option (Nat × Nat)} (hd : ds ≠ [])
    (h : ∀ d ∈ ds, digit base d = digit' d ∧ digit' d < base)
    (ho : o = (do
      guard (!ds.isEmpty)
      let n ← ds.foldlM (init := 0) fun n d => if digit base d < base then some
        (base * n + digit base d) else none
      return (bits * ds.length, n))) (hw : w = bits * ds.length) :
        o = some (w, digitsValue base ds) := by
  subst ho hw
  rw [digits_ok digit' ds 0 h]
  have : ds.isEmpty = false := by simpa using hd
  simp only [this, guard, Bool.not_false, ite_true]
  rfl

open private isHexDigit from Noesis.SmtLib.Syntax

theorem bits_ok {a : String} {w n : Nat} (h : literalValue a = some (.bits w n)) :
    parseBits a = some (w, n) ∧ atomOf a.toList = .other a := by
  unfold literalValue at h
  split at h
  · rename_i ds hl
    split at h
    · rename_i hd
      cases h
      have ha : String.ofList ('#' :: 'b' :: ds) = a := by rw [← hl]; simp
      refine ⟨?_, by rw [hl]; simp [atomOf, ha]⟩
      have hds : ∀ d ∈ ds, digit 2 d = digit' d ∧ digit' d < 2 := by
        intro d hd'
        have := List.all_eq_true.mp hd.2 d hd'
        simp only [decide_eq_true_eq] at this
        rcases this with rfl | rfl <;> decide
      exact parse_digits hd.1 hds (by unfold parseBits; rw [hl]; rfl) (by simp)
    · contradiction
  · rename_i ds hl
    split at h
    · rename_i hd
      cases h
      have ha : String.ofList ('#' :: 'x' :: ds) = a := by rw [← hl]; simp
      refine ⟨?_, by rw [hl]; simp [atomOf, ha]⟩
      have hds : ∀ d ∈ ds, digit 16 d = digit' d ∧ digit' d < 16 := by
        intro d hd'
        exact hex_digit (List.all_eq_true.mp hd.2 d hd')
      exact parse_digits hd.1 hds (by unfold parseBits; rw [hl]; rfl) rfl
    · contradiction
  · split at h <;> cases h
  · dsimp only at h
    split at h
    · split at h <;> cases h
    · cases h

/-! ## Decimals -/

open String in
theorem split_digits {l r : List Char} {b : Pos.Raw} {acc : List String} :
    ∀ (m : List Char) (k : List Char), '.' ∉ m →
    splitOnAux (ofList (l ++ (k ++ m) ++ r)) "." b ⟨utf8Len (l ++ k)⟩ 0 acc =
      splitOnAux (ofList (l ++ (k ++ m) ++ r)) "." b ⟨utf8Len (l ++ (k ++ m))⟩ 0 acc
  | [], k, _ => by simp
  | c :: m, k, h => by
    have h1 : l ++ (k ++ c :: m) ++ r = (l ++ k) ++ c :: (m ++ r) := by simp
    have h2 : l ++ (k ++ c :: m) = l ++ ((k ++ [c]) ++ m) := by simp
    have hc : (c == '.') = false := by
      simp only [beq_eq_false_iff_ne]; rintro rfl; simp at h
    conv => lhs; unfold splitOnAux
    rw [ite_eq_right (by rw [h1, atEnd_of_valid]; simp)]
    rw [ite_eq_right (by
      rw [h1, get_of_valid, show Pos.Raw.get "." 0 = '.' by decide]
      simpa using hc)]
    have hn : Pos.Raw.next (ofList (l ++ (k ++ c :: m) ++ r)) (Pos.Raw.unoffsetBy ⟨utf8Len (l ++ k)⟩
      0) = ⟨utf8Len (l ++ (k ++ [c]))⟩ := by
      rw [h1]
      have : Pos.Raw.unoffsetBy ⟨utf8Len (l ++ k)⟩ 0 = (⟨utf8Len (l ++ k)⟩ : Pos.Raw) := by
        simp [Pos.Raw.unoffsetBy]
      rw [this, next_of_valid]
      simp [Nat.add_assoc]
    rw [hn, h2]
    exact split_digits m (k ++ [c]) (by simp at h; exact h.2)

open String in
theorem split_point {l r : List Char} (hl : '.' ∉ l) (hr : '.' ∉ r) :
    (ofList (l ++ '.' :: r)).splitOn "." = [ofList l, ofList r] := by
  unfold splitOn
  rw [ite_eq_right (by decide)]
  have h1 := split_digits (l := []) (r := '.' :: r) (b := 0) (acc := []) l [] hl
  simp only [List.nil_append, utf8Len_nil] at h1
  rw [show (0 : Pos.Raw) = ⟨0⟩ from rfl] at h1 ⊢
  rw [h1]
  unfold splitOnAux
  rw [ite_eq_right (by rw [atEnd_of_valid]; simp)]
  rw [ite_eq_left (by rw [get_of_valid]; rfl)]
  have h2 : Pos.Raw.next (ofList (l ++ '.' :: r)) ⟨utf8Len l⟩ = ⟨utf8Len (l ++ ['.'])⟩ := by
    rw [next_of_valid]; simp
  have h3 : Pos.Raw.next "." ⟨0⟩ = ⟨1⟩ := by decide
  have h4 : (Pos.Raw.unoffsetBy ⟨utf8Len (l ++ ['.'])⟩ ⟨1⟩ : Pos.Raw) = ⟨utf8Len l⟩ := by
    have : '.'.utf8Size = 1 := by decide
    simp [Pos.Raw.unoffsetBy, this]
  dsimp only
  rw [h2, h3, h4, ite_eq_left (by decide)]
  have h5 := extract_of_valid [] l ('.' :: r)
  simp only [List.nil_append, utf8Len_nil, Nat.zero_add] at h5
  rw [h5]
  have h6 := split_digits (l := l ++ ['.']) (r := []) (b := ⟨utf8Len (l ++ ['.'])⟩)
    (acc := [ofList l]) r [] hr
  simp only [List.nil_append, List.append_nil, List.append_assoc, List.singleton_append] at h6
  have h7 : l ++ '.' :: r = (l ++ ['.']) ++ r := by simp
  rw [h6]
  unfold splitOnAux
  rw [ite_eq_left (by have := atEnd_of_valid (l ++ '.' :: r) []; simpa using this)]
  have h8 := extract_of_valid (l ++ ['.']) r []
  simp only [List.append_nil] at h8
  have h9 : utf8Len (l ++ ['.'] ++ r) = utf8Len (l ++ ['.']) + utf8Len r := utf8Len_append _ _
  rw [h7, h9, h8]
  rfl

theorem toNat_digits {ds : List Char} (hn : ds ≠ []) (hd : ∀ d ∈ ds, d.isDigit = true) :
    (String.ofList ds).toNat? = some (digitsValue 10 ds) := by
  have hu : ds.filter (· != '_') = ds := List.filter_eq_self.mpr fun x hx => by
    have := hd x hx
    simp only [bne_iff_ne]
    rintro rfl
    exact absurd this (by decide)
  rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit (by simpa using hn)
    (by simpa using hd)),
    String.toList_ofList, hu, Nat.ofDigitChars_eq_foldl, digitsValue]
  refine congrArg some (List.foldl_ext _ _ _ fun n d h => ?_)
  rw [ite_eq_left (hd d h)]

theorem decimal_ok {a : String} {d p : Nat} (h : literalValue a = some (.decimal d p)) :
    parseBits a = none ∧ parseDecimal a = some (mkRat d (10 ^ p)) ∧ atomOf a.toList = .other a := by
  unfold literalValue at h
  split at h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  dsimp only at h
  split at h
  · rename_i places hp
    split at h
    · rename_i hd
      cases h
      obtain ⟨t, ht⟩ := List.takeWhile_prefix (p := Char.isDigit) (l := a.toList)
      have hw : ∀ d ∈ a.toList.takeWhile Char.isDigit, d.isDigit = true :=
        List.all_eq_true.mp List.all_takeWhile
      generalize a.toList.takeWhile Char.isDigit = whole at *
      rw [← ht, List.drop_left] at hp
      subst hp
      have hq : ∀ d ∈ places, d.isDigit = true := List.all_eq_true.mp hd.2.2
      have hn : whole ≠ [] := by
        rintro rfl
        simp [numeralValue] at hd
      have point : ∀ {l : List Char}, (∀ d ∈ l, d.isDigit = true) → '.' ∉ l := fun h h' => by
        have := h _ h'
        contradiction
      have ha : a = String.ofList (whole ++ '.' :: places) := by rw [ht]; simp
      obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hn
      have hc := hw c (by simp)
      have hne : ∀ d : Char, d.isDigit = false → c ≠ d := fun d hd e => by
        rw [e, hd] at hc; contradiction
      refine ⟨?_, ?_, ?_⟩
      · unfold parseBits
        rw [← ht]
        split
        · rename_i h
          exact absurd (List.cons.inj h).1 (hne '#' (by decide))
        · rename_i h
          exact absurd (List.cons.inj h).1 (hne '#' (by decide))
        · rfl
      · unfold parseDecimal
        rw [ha, split_point (point hw) (point hq)]
        have h1 : (String.ofList (c :: cs) ++ String.ofList places).toNat? = some
          (digitsValue 10 (c :: cs ++ places)) := by
          rw [← String.ofList_append]
          exact toNat_digits (by simp) (List.forall_mem_append.mpr ⟨hw, hq⟩)
        have h2 : (String.ofList (c :: cs)).isEmpty = false := by simp
        have h3 : (String.ofList places).isEmpty = false := by simpa using hd.2.1
        change (do
          guard (!(String.ofList (c :: cs)).isEmpty && !(String.ofList places).isEmpty)
          return mkRat ((← (String.ofList (c :: cs) ++ String.ofList places).toNat?) : Nat)
            (10 ^ (String.ofList places).length)) = _
        rw [h1, h2, h3]
        simp [guard]
      · rw [← ht, List.cons_append]
        have ha : String.ofList (c :: (cs ++ '.' :: places)) = a := by rw [ha]; rfl
        simp only [atomOf, hne '|' (by decide), hne '"' (by decide), hne ':' (by decide),
          hne '#' (by decide),
          EremosSorts.isDigit_eq, hc, ite_true, ite_false, ha]
        rw [ite_eq_right]
        simp [EremosSorts.isDigit_eq]
    · cases h
  · cases h

theorem string_atom {a : String} {cs : List Nat} (h : literalValue a = some (.string cs)) :
    ∃ inner, atomOf a.toList = .string ((String.ofList inner).replace "\"\"" "\"") ∧
      cs = stringCodes inner.length inner := by
  unfold literalValue at h
  split at h
  · split at h <;> cases h
  · split at h <;> cases h
  · rename_i rest hl
    split at h
    · rename_i inner hr
      cases h
      have : rest = inner.reverse ++ ['"'] := by simpa using congrArg List.reverse hr
      refine ⟨inner.reverse, ?_, by simp⟩
      rw [hl, this]
      simp [atomOf]
    · contradiction
  · dsimp only at h
    split at h
    · split at h <;> cases h
    · cases h

/-! ## Quotes -/

/-- `""` stands for a quote. -/
def unquote : List Char → List Char
  | [] => []
  | '"' :: '"' :: cs => '"' :: unquote cs
  | c :: cs => c :: unquote cs

theorem unquote_cons {c : Char} {cs : List Char} (h : ∀ u, c :: cs ≠ '"' :: '"' :: u) :
    unquote (c :: cs) = c :: unquote cs := by
  rw [unquote]
  intro u hc hu
  exact h u (by rw [hc, hu])

theorem unquote_skip : ∀ (w r : List Char), (∀ a b, w = a ++ b → b ≠ [] → ∀ u,
    b ++ r ≠ '"' :: '"' :: u) →
    unquote (w ++ r) = w ++ unquote r
  | [], _, _ => rfl
  | c :: w, r, h => by
    have h1 : ∀ u, c :: (w ++ r) ≠ '"' :: '"' :: u := h [] (c :: w) rfl (by simp)
    change unquote (c :: (w ++ r)) = _
    rw [unquote_cons h1,
      unquote_skip w r fun a b hw hb => h (c :: a) b (by rw [hw]; rfl) hb]
    rfl

theorem unquote_digits {w r : List Char} (h : ∀ c ∈ w, c ≠ '"') : unquote (w ++ r) = w ++ unquote
    r := by
  refine unquote_skip w r fun a b hw hb u hu => ?_
  obtain ⟨c, b, rfl⟩ := List.exists_cons_of_ne_nil hb
  exact h c (by simp [hw]) (List.cons.inj hu).1

theorem unquote_prefix : ∀ {w r cs : List Char}, (∀ c ∈ w, c ≠ '"') → unquote r = w ++ cs →
    ∃ r', r = w ++ r' ∧ unquote r' = cs
  | [], r, cs, _, h => ⟨r, rfl, h⟩
  | c :: w, r, cs, hw, h => by
    unfold unquote at h
    split at h
    · contradiction
    · exact absurd (List.cons.inj h).1.symm (hw c (by simp))
    · obtain ⟨rfl, h2⟩ := List.cons.inj h
      obtain ⟨r', rfl, hr⟩ := unquote_prefix (w := w) (fun d hd => hw d (by simp [hd])) h2
      exact ⟨r', rfl, hr⟩

/-- What `String.replace` does, step by step. -/
theorem replace_from {s : Slice} {pos : s.Pos} {l : List (SearchStep s)}
    (h : IsValidSearchFrom "\"\"" pos l) :
    ∀ {u : String} {cs : List Char} {acc : String}, pos.Splits u (String.ofList cs) →
      l.foldl (fun acc x => match x with
        | .matched _ _ => acc ++ "\""
        | .rejected start stop => acc ++ (s.slice! start stop).copy) acc = acc ++ String.ofList
            (unquote cs) := by
  induction h with
  | endPos =>
    intro u cs acc h
    have := h.eq_right s.splits_endPos
    obtain rfl : cs = [] := by simpa using this
    simp [unquote]
  | @matched l p q hm hv ih =>
    intro u cs acc h
    obtain ⟨t1, t2, h1, h2⟩ := Slice.copy_slice_eq_iff_splits.mp
      (ForwardStringSearcher.isLongestMatchAt_iff.mp hm)
    have hc := h.eq_right h1
    obtain rfl : cs = '"' :: '"' :: t2.toList := by simpa using congrArg String.toList hc
    rw [List.foldl_cons, ih (cs := t2.toList) (by simpa using h2), unquote]
    rw [String.append_assoc, ← String.toList_inj]
    simp
  | @mismatched l p q hlt hno hv ih =>
    intro u cs acc h
    obtain ⟨w, hw, h1, h2⟩ := (h.lt_iff_exists_eq_append q.splits).mp hlt
    have hle := Std.le_of_lt hlt
    have hslice : (s.slice! p q).copy = w := by
      rw [← Slice.slice_eq_slice! (h := hle)]
      obtain ⟨_, h3⟩ : ∃ h, (s.slice p q h).copy = w :=
        Slice.copy_slice_eq_iff_splits.mpr ⟨u, (s.sliceFrom q).copy, h2 ▸ h, h1 ▸ q.splits⟩
      exact h3
    have hcs : cs = w.toList ++ (s.sliceFrom q).copy.toList := by
      simpa using congrArg String.toList h2
    rw [List.foldl_cons, ih (cs := (s.sliceFrom q).copy.toList) (by simpa using q.splits)]
    dsimp only
    rw [hslice, hcs, unquote_skip, String.append_assoc, ← String.toList_inj]
    · simp
    · intro a b hab hb v hv'
      have hs : s.copy = (u ++ String.ofList a) ++ String.ofList ('"' :: '"' :: v) := by
        rw [h.eq_append, hcs, ← hv', hab, ← String.toList_inj]
        simp
      have hr := Slice.Pos.splits_ofEqAppend hs
      refine hno (Slice.Pos.ofEqAppend hs) ?_ ?_ (ForwardStringSearcher.matchesAt_iff_splits.mpr
        ⟨u ++ String.ofList a, String.ofList v, ?_⟩)
      · refine (h.le_iff_exists_eq_append hr).mpr ⟨String.ofList a, rfl, ?_⟩
        rw [hcs, ← hv', hab, ← String.toList_inj]
        simp
      · refine (hr.lt_iff_exists_eq_append q.splits).mpr ⟨String.ofList b, by
          simpa using hb, ?_, ?_⟩
        · rw [h1, ← String.toList_inj]
          simp [hab]
        · rw [← hv', ← String.toList_inj]
          simp
      · have : "\"\"" ++ String.ofList v = String.ofList ('"' :: '"' :: v) := by
          rw [← String.toList_inj]
          simp
        rw [this]
        exact hr

theorem replace_quotes (cs : List Char) : (String.ofList cs).replace "\"\"" "\"" = String.ofList
    (unquote cs) := by
  unfold String.replace Slice.replace
  rw [← Std.Iter.foldl_toList]
  have h := (String.Slice.Pattern.Model.ForwardStringSearcher.lawfulToForwardSearcherModel
    (pat := "\"\"")
    (by decide)).isValidSearchFrom_toList (String.ofList cs).toSlice
  have h2 := replace_from h (u := "") (cs := cs) (acc := "") (by simp)
  rw [String.empty_append] at h2
  rw [← h2]
  congr 1
  funext acc x
  cases x <;> simp [show (String.ToSlice.toSlice "\"").copy = "\"" from String.copy_toSlice]

/-! ## Characters that are written with a code -/

open Eremos.Reader (parseText.digit parseText.number parseText.code? parseText.go)

theorem hex_iff {d : Char} : isHexDigit d = true ↔ ∃ v, parseText.digit d = some v := by
  unfold isHexDigit parseText.digit
  by_cases h1 : d.isDigit = true
  · simp [h1]
  by_cases h2 : 'a' ≤ d ∧ d ≤ 'f'
  · simp [h1, h2]
  by_cases h3 : 'A' ≤ d ∧ d ≤ 'F'
  · simp [h1, h2, h3]
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, h1, h2, h3, or_false,
      Bool.false_eq_true]
    simp

theorem hex_value {d : Char} (h : isHexDigit d = true) : parseText.digit d = some (digit' d) := by
  have hd : (48 ≤ d.toNat ∧ d.toNat ≤ 57) ∨ (97 ≤ d.toNat ∧ d.toNat ≤ 102) ∨ (65 ≤ d.toNat ∧
    d.toNat ≤ 70) := by
    simp only [isHexDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Char.isDigit_iff_toNat] at h
    rcases h with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hc := char_toNat d
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> generalize d.toNat = k at h1 h2 hc <;>
    subst hc <;>
    interval_cases k <;> decide

theorem digits_value : ∀ (ds : List Char) (n : Nat), (∀ d ∈ ds, isHexDigit d = true) →
    ds.foldlM (fun n d => (parseText.digit d).map (16 * n + ·)) n = some
      (ds.foldl (fun n d => 16 * n + digit' d) n)
  | [], _, _ => rfl
  | d :: ds, n, h => by
    rw [List.foldlM_cons, hex_value (h d (by simp))]
    exact digits_value ds _ fun d h' => h d (by simp [h'])

theorem digits_hex : ∀ {ds : List Char} {n m : Nat},
    ds.foldlM (fun n d => (parseText.digit d).map (16 * n + ·)) n = some m → ∀ d ∈ ds,
      isHexDigit d = true
  | [], _, _, _ => by simp
  | d :: ds, n, m, h => by
    rw [List.foldlM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hex_iff.mpr ⟨v, hv⟩
    · exact digits_hex h c hc

theorem number_ok {ds : List Char} (hn : ds ≠ []) (h : ∀ d ∈ ds, isHexDigit d = true) :
    parseText.number ds = some (digitsValue 16 ds) := by
  unfold parseText.number
  rw [ite_eq_right (by simpa using hn), digits_value ds 0 h]
  rfl

theorem number_hex {ds : List Char} {n : Nat} (h : parseText.number ds = some n) : ds ≠ [] ∧
    ∀ d ∈ ds, isHexDigit d = true := by
  unfold parseText.number at h
  split at h
  · contradiction
  · rename_i hn
    exact ⟨by simpa using hn, digits_hex h⟩

theorem hex_ne {d c : Char} (h : isHexDigit d = true) (hc : isHexDigit c = false) : d ≠ c := by
  rintro rfl
  rw [h] at hc
  contradiction

theorem hex_quote : isHexDigit '"' = false := by decide
theorem hex_brace : isHexDigit '}' = false := by decide

theorem takeWhile_prefix {p : Char → Bool} {c : Char} (hc : p c = false) : ∀ {ds r : List Char},
    (∀ d ∈ ds, p d = true) →
    (ds ++ c :: r).takeWhile p = ds
  | [], r, _ => by simp [hc]
  | d :: ds, r, h => by
    rw [List.cons_append, List.takeWhile_cons_of_pos (h d (by simp)), takeWhile_prefix hc fun d
      h' => h d (by simp [h'])]

/-- Eremos's reading of `\u{…}`. -/
theorem code_braces (cs : List Char) : parseText.code? ('\\' :: 'u' :: '{' :: cs) =
    (if ((cs.take 6).takeWhile (· != '}')).length ≤ 5 ∧
       cs[((cs.take 6).takeWhile (· != '}')).length]? = some '}' then
      (parseText.number ((cs.take 6).takeWhile (· != '}'))).bind fun n =>
        if n ≤ Eremos.Text.maxChar then some (n, ((cs.take 6).takeWhile (· != '}')).length + 4) else
          none
    else none) := by
  have key : ∀ ds : List Char, (do
      guard (ds.length ≤ 5 && cs[ds.length]? == some '}')
      let n ← parseText.number ds
      guard (n ≤ Eremos.Text.maxChar)
      return (n, ds.length + 4) : Option (Nat × Nat)) =
      (if ds.length ≤ 5 ∧ cs[ds.length]? = some '}' then
        (parseText.number ds).bind fun n => if n ≤ Eremos.Text.maxChar then some (n, ds.length + 4)
           else none
      else none) := by
    intro ds
    by_cases h1 : ds.length ≤ 5 ∧ cs[ds.length]? = some '}'
    · simp only [h1, guard, Option.bind_eq_bind, and_self, ite_true, beq_self_eq_true, decide_true,
        Bool.and_self]
      cases parseText.number ds with
      | none => rfl
      | some n =>
        simp only [Option.bind_some, Option.pure_def]
        split <;> rfl
    · rw [ite_eq_right h1]
      have : (decide (ds.length ≤ 5) && cs[ds.length]? == some '}') = false := by
        cases h : (decide (ds.length ≤ 5) && cs[ds.length]? == some '}') with
        | false => rfl
        | true => exact absurd (by simpa using h) h1
      simp only [this, guard, Option.bind_eq_bind, Bool.false_eq_true, ite_false]
      rfl
  exact key _

/-- Where Noesis reads a character's code, Eremos does. -/
theorem code_some {r rest : List Char} {n : Nat} (h : escape r = some (n, rest)) :
    ∃ k, parseText.code? ('\\' :: unquote r) = some (n, k + 1) ∧ (unquote r).drop k = unquote rest ∧
      rest.length < r.length := by
  unfold escape at h
  split at h
  · rename_i cs
    dsimp only at h
    obtain ⟨t, ht⟩ := List.takeWhile_prefix (p := isHexDigit) (l := cs)
    have hd : ∀ d ∈ cs.takeWhile isHexDigit, isHexDigit d = true :=
      List.all_eq_true.mp List.all_takeWhile
    generalize cs.takeWhile isHexDigit = ds at *
    subst ht
    rw [List.drop_left] at h
    split at h
    · rename_i rest'
      split at h
      · rename_i hc
        cases h
        have hu : unquote ('u' :: '{' :: (ds ++ '}' :: rest)) = 'u' :: '{' ::
          (ds ++ '}' :: unquote rest) := by
          have := unquote_digits (w := 'u' :: '{' :: (ds ++ ['}'])) (r := rest) (by
            intro c hc'
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc'
            rcases hc' with rfl | rfl | hc' | rfl
            · decide
            · decide
            · exact hex_ne (hd c hc') hex_quote
            · decide)
          simpa using this
        have htake : ((ds ++ '}' :: unquote rest).take 6).takeWhile (· != '}') = ds := by
          rw [List.take_append, List.take_of_length_le (by omega)]
          obtain ⟨j, hj⟩ : ∃ j, 6 - ds.length = j + 1 := ⟨5 - ds.length, by omega⟩
          rw [hj, List.take_succ_cons]
          exact takeWhile_prefix (by simp) fun d h' => by simpa using hex_ne (hd d h') hex_brace
        refine ⟨ds.length + 3, ?_, ?_, by simp; omega⟩
        · rw [hu, code_braces, htake, ite_eq_left ⟨hc.2.1, by simp⟩,
            number_ok (by rintro rfl; simp at hc) hd]
          have : digitsValue 16 ds ≤ Eremos.Text.maxChar := by
            have := hc.2.2
            change _ ≤ 0x2FFFF
            omega
          simp [this]
        · rw [hu]
          have : 'u' :: '{' :: (ds ++ '}' :: unquote rest) = ('u' :: '{' :: (ds ++ ['}'])) ++
            unquote rest := by simp
          rw [this, List.drop_left' (by simp)]
      · contradiction
    · contradiction
  · rename_i a b c d rest' hne
    split at h
    · rename_i hall
      cases h
      have hd : ∀ x ∈ [a, b, c, d], isHexDigit x = true := List.all_eq_true.mp hall
      have hu : unquote ('u' :: a :: b :: c :: d :: rest) = 'u' :: a :: b :: c :: d :: unquote
        rest := by
        have := unquote_digits (w := ['u', a, b, c, d]) (r := rest) (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · decide
          · exact hex_ne (hd x hx) hex_quote)
        simpa using this
      refine ⟨5, ?_, by rw [hu]; rfl, by simp; omega⟩
      rw [hu]
      have ha : a ≠ '{' := hex_ne (hd a (by simp)) (by decide)
      unfold parseText.code?
      split
      · rename_i heq
        simp only [List.cons.injEq] at heq
        exact absurd heq.2.2.1 ha
      · rename_i heq
        simp only [List.cons.injEq, true_and] at heq
        subst heq
        have := number_ok (ds := [a, b, c, d]) (by simp) hd
        simp [guard, this]
      · rename_i h2
        exact (h2 _ rfl).elim
    · contradiction
  · contradiction

/-- Where Eremos reads a character's code, Noesis does. -/
theorem code_none {r : List Char} (h : escape r = none) : parseText.code? ('\\' :: unquote r) =
    none := by
  cases hc : parseText.code? ('\\' :: unquote r) with
  | none => rfl
  | some p =>
    exfalso
    generalize hu : unquote r = us at hc
    by_cases hbr : ∃ cs, us = 'u' :: '{' :: cs
    · obtain ⟨cs, rfl⟩ := hbr
      rw [code_braces] at hc
      split at hc
      · rename_i h1
        simp only [Option.bind_eq_some_iff] at hc
        obtain ⟨n, hn, hc⟩ := hc
        split at hc
        · rename_i hmax
          obtain ⟨hne, hd⟩ := number_hex hn
          obtain ⟨t, ht⟩ := (List.takeWhile_prefix (p := (· != '}')) (l := cs.take 6)).trans
            (List.take_prefix 6 cs)
          generalize (cs.take 6).takeWhile (· != '}') = ds at *
          subst ht
          obtain ⟨t, rfl⟩ : ∃ t', t = '}' :: t' := by
            have := h1.2
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at this
            cases t with
            | nil => simp at this
            | cons c t => exact ⟨t, by simpa using this⟩
          obtain ⟨r', rfl, -⟩ := unquote_prefix (w := 'u' :: '{' :: (ds ++ ['}'])) (cs := t) (by
            intro c hc'
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc'
            rcases hc' with rfl | rfl | hc' | rfl
            · decide
            · decide
            · exact hex_ne (hd c hc') hex_quote
            · decide) (by simpa using hu)
          have hval := number_ok hne hd
          rw [hn] at hval
          obtain rfl := Option.some.inj hval
          have hlt : digitsValue 16 ds < 0x30000 := by
            change _ ≤ 0x2FFFF at hmax
            omega
          have htw : (ds ++ '}' :: r').takeWhile isHexDigit = ds := takeWhile_prefix hex_brace hd
          have : 1 ≤ ds.length := List.length_pos_iff.mpr hne
          simp [escape, htw, h1.1, hlt, this] at h
        · contradiction
      · contradiction
    · unfold parseText.code? at hc
      split at hc
      · rename_i heq
        exact hbr ⟨_, (List.cons.inj heq).2⟩
      · rename_i cs hne heq
        obtain rfl := (List.cons.inj heq).2
        simp only [guard, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
        obtain ⟨_, hl, n, hn, -⟩ := hc
        have hl : 4 ≤ cs.length := by
          split at hl
          · rename_i h; simpa using h
          · contradiction
        obtain ⟨a, b, c, d, cs, rfl⟩ : ∃ a b c d cs', cs = a :: b :: c :: d :: cs' := by
          match cs, hl with
          | a :: b :: c :: d :: cs, _ => exact ⟨a, b, c, d, cs, rfl⟩
        obtain ⟨-, hd⟩ := number_hex hn
        simp only [List.take_succ_cons, List.take_zero] at hd
        obtain ⟨r', rfl, -⟩ := unquote_prefix (w := ['u', a, b, c, d]) (cs := cs) (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · decide
          · exact hex_ne (hd x hx) hex_quote) hu
        have ha : a ≠ '{' := hex_ne (hd a (by simp)) (by decide)
        have hall : [a, b, c, d].all isHexDigit = true := List.all_eq_true.mpr hd
        unfold escape at h
        split at h
        · rename_i heq
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          exact ha heq.2.1
        · rename_i heq
          simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
          rw [ite_eq_left hall] at h
          contradiction
        · rename_i h2
          exact h2 _ _ _ _ _ rfl
      · contradiction

/-! ## The code points of a string -/

theorem go_skip : ∀ (cs : List Char) (done : List Nat) (k : Nat), parseText.go cs done k =
    parseText.go (cs.drop k) done 0
  | [], done, k => by
    rw [List.drop_nil]
    cases k <;> (unfold parseText.go; rfl)
  | c :: cs, done, 0 => rfl
  | c :: cs, done, k + 1 => by
    rw [List.drop_succ_cons, ← go_skip cs done k]
    conv => lhs; unfold parseText.go

theorem stringCodes_nil (n : Nat) : stringCodes n [] = [] := by cases n <;> rfl

/-- **Eremos reads the same string,** if it reads one. -/
theorem go_codes : ∀ (n : Nat) (cs : List Char) (done : List Nat) {b b' : Eremos.Builder}
    {t : Eremos.Text}, cs.length ≤ n →
    parseText.go (unquote cs) done 0 b = .ok (t, b') → b = b' ∧ t = done.reverse ++ stringCodes n cs
  | n, [], done, b, b', t, _, h => by
    unfold unquote parseText.go at h
    obtain ⟨rfl, rfl⟩ := pure_ok.mp h
    exact ⟨rfl, by simp [stringCodes_nil]⟩
  | 0, c :: cs, _, _, _, _, hn, _ => by simp at hn
  | n + 1, c :: cs, done, b, b', t, hn, h => by
    -- A character that has no code.
    have plain {c : Char} {r : List Char} (hc : parseText.code? (c :: unquote r) = none)
      (hr : r.length ≤ n)
        (h : parseText.go (c :: unquote r) done 0 b = .ok (t, b')) :
        b = b' ∧ t = done.reverse ++ c.toNat :: stringCodes n r := by
      unfold parseText.go at h
      simp only [hc] at h
      split at h
      · obtain ⟨rfl, rfl⟩ := go_codes n r _ hr h
        exact ⟨rfl, by simp⟩
      · obtain ⟨_, _, h, -⟩ := bind_ok.mp h
        exact (unsupported_ok.mp h).elim
    have none_of {c : Char} {r : List Char} (hc : c ≠ '\\') : parseText.code? (c :: r) = none := by
      unfold parseText.code?
      split
      · rename_i heq; exact absurd (List.cons.inj heq).1 hc
      · rename_i heq; exact absurd (List.cons.inj heq).1 hc
      · rfl
    by_cases hq : ∃ u, c :: cs = '"' :: '"' :: u
    · obtain ⟨u, hu⟩ := hq
      obtain ⟨rfl, rfl⟩ := List.cons.inj hu
      rw [unquote] at h
      exact plain (none_of (by decide)) (by simp at hn; omega) h
    · rw [unquote_cons fun u hu => hq ⟨u, hu⟩] at h
      by_cases hb : c = '\\'
      · subst hb
        have hs : stringCodes (n + 1) ('\\' :: cs) = match escape cs with
          | some (code, rest) => code :: stringCodes n rest
          | none => '\\'.toNat :: stringCodes n cs := by
          rw [stringCodes]
          cases escape cs <;> rfl
        rw [hs]
        cases he : escape cs with
        | none => exact plain (code_none he) (by simpa using hn) h
        | some p =>
          obtain ⟨m, rest⟩ := p
          obtain ⟨k, h1, h2, h3⟩ := code_some he
          unfold parseText.go at h
          simp only [h1, Nat.add_sub_cancel] at h
          rw [go_skip, h2] at h
          obtain ⟨rfl, rfl⟩ := go_codes n rest _ (by simp at hn; omega) h
          exact ⟨rfl, by simp⟩
      · have hs : stringCodes (n + 1) (c :: cs) = c.toNat :: stringCodes n cs := by
          rw [stringCodes]
          · intro u hc hu; exact hq ⟨u, by rw [hc, hu]⟩
          · exact hb
        rw [hs]
        exact plain (none_of hb) (by simpa using hn) h

theorem text_ok {inner : List Char} {b b' : Eremos.Builder} {t : Eremos.Text}
    (h : Eremos.Reader.parseText ((String.ofList inner).replace "\"\"" "\"") b = .ok (t, b')) :
    b = b' ∧ t = stringCodes inner.length inner := by
  unfold Eremos.Reader.parseText at h
  rw [replace_quotes, String.toList_ofList] at h
  simpa using go_codes inner.length inner [] (Nat.le_refl _) h

end Noesis.EremosSyntax
