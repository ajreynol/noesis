import TelosNodes
import TelosLexer
import ReaderSyntax

/-!
# The constants that Telos reads

A constant that Noesis reads is a constant with the same term for Telos.
-/

namespace Noesis.TelosLiterals

set_option autoImplicit false

open SmtLib (literalValue numeralValue symbolName digitsValue escape)
open ReaderSyntax
open Telos (Node Const)
open Telos.Lex (At at_start)
open private isHexDigit from Noesis.SmtLib.Syntax
open private digit escape? bits number from Telos.Frontend.Atom
open Telos.Frontend.Elab (literal)
open private stringCodes from Telos.Frontend.Atom

/-! ## Digits -/

theorem hex_eq (c : Char) : c.isHexDigit = isHexDigit c := by
  unfold Char.isHexDigit isHexDigit
  rfl

theorem digit_eq (c : Char) : digit c = digit' c := rfl

/-- A loop over digits that stops at one that is not `ok`. -/
theorem digits_loop {ok : Char → Bool} {f : Nat → Char → Nat} : ∀ (ds : List Char) (v : Nat),
    (∀ d ∈ ds, ok d = true) →
    (forIn (m := Option) ds v fun c v => do
      guard (ok c = true)
      pure (ForInStep.yield (f v c))) = some (ds.foldl f v)
  | [], _, _ => rfl
  | d :: ds, v, h => by
    rw [List.forIn_cons, h d (by simp)]
    exact digits_loop ds _ fun d h' => h d (by simp [h'])

theorem ascii_size : ∀ {ds : List Char}, (∀ d ∈ ds, isHexDigit d = true) →
    (String.ofList ds).utf8ByteSize = ds.length
  | [], _ => rfl
  | d :: ds, h => by
    have hd : d.utf8Size = 1 := by
      have := h d (by simp)
      simp only [isHexDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Char.isDigit_iff_toNat] at this
      rw [Char.utf8Size_eq_one_iff]
      have h1 : d.toNat ≤ 127 := by
        rcases this with (h | h) | h
        all_goals exact Nat.le_trans h.2 (by decide)
      exact h1
    rw [String.ofList_cons, String.utf8ByteSize_append, ascii_size fun d h' => h d (by simp [h'])]
    simp [hd, Nat.add_comm]

theorem bits_eq {a : String} {width : Nat} {ds : List Char} (hd : ds ≠ [])
    (hl : (a.drop 2).copy.toList = ds) (hx : ∀ d ∈ ds, isHexDigit d = true)
    (h : ∀ d ∈ ds, (if (width == 1) = true then d == '0' || d == '1' else d.isHexDigit) = true) :
    bits (a.drop 2) width =
      some (.const (.bitVector ((width * ds.length : Nat) : Int) (digitsValue (2 ^ width) ds : Nat))) := by
  have hc : (a.drop 2).copy = String.ofList ds := by rw [← hl, String.ofList_toList]
  have h1 : (a.drop 2).isEmpty = false := by
    rw [← String.Slice.isEmpty_copy, hc]
    simpa using hd
  have h2 : (a.drop 2).utf8ByteSize = ds.length := by
    rw [← String.Slice.utf8ByteSize_copy, hc, ascii_size hx]
  unfold bits
  dsimp only
  rw [String.Slice.forIn_eq_forIn_toList, hl, h1, h2]
  have key := digits_loop (ok := fun c => if (width == 1) = true then c == '0' || c == '1' else c.isHexDigit)
    (f := fun v c => v <<< width + digit c) ds 0 h
  beta_reduce at key
  have hv : ds.foldl (fun v c => v <<< width + digit c) 0 = digitsValue (2 ^ width) ds := by
    unfold digitsValue
    refine List.foldl_ext _ _ _ fun v c _ => ?_
    rw [Nat.shiftLeft_eq, Nat.mul_comm, digit_eq, digit']
  rw [key, hv]
  simp [guard]

/-! ## Numbers -/

theorem front_eq {a : String} {c : Char} {cs : List Char} (hl : a.toList = c :: cs) : a.front = c := by
  rw [String.front_eq, String.front?_eq, hl]; rfl

theorem isEmpty_false {a : String} {c : Char} {cs : List Char} (hl : a.toList = c :: cs) :
    a.isEmpty = false := by
  cases h : a.isEmpty with
  | false => rfl
  | true =>
    rw [String.isEmpty_iff.mp h] at hl
    contradiction

/-- An atom that starts with a digit is a number. -/
theorem literal_digit {a : String} {c : Char} {cs : List Char} (hl : a.toList = c :: cs)
    (hc : c.isDigit = true) : literal a = number a := by
  unfold literal
  rw [isEmpty_false hl, front_eq hl, hc]
  rfl

theorem toInt_digits {ds : List Char} (hn : ds ≠ []) (hd : ∀ d ∈ ds, d.isDigit = true) :
    (String.ofList ds).toInt? = some (digitsValue 10 ds : Nat) :=
  String.toInt?_eq_some_iff.mpr (.inl ⟨_, toNat_digits hn hd, rfl⟩)

theorem numeral_ok {a : String} {n : Nat} (h : numeralValue a = some n) :
    literal a = some (.const (.integer n)) := by
  obtain ⟨c, cs, hl, hd, rfl⟩ := numeral_digits h
  rw [literal_digit hl (hd c (by simp))]
  have ha : a = String.ofList (c :: cs) := by rw [← hl, String.ofList_toList]
  unfold number
  rw [ha, toInt_digits (by simp) hd]
  rfl

theorem not_prefix {s : String} {c : Char} {cs : List Char} (hl : s.toList = c :: cs) (hc : c ≠ '-') :
    s.startsWith "-" = false := by
  cases h : s.startsWith "-" with
  | false => rfl
  | true =>
    rw [String.startsWith_string_iff, hl] at h
    exact absurd (List.cons_prefix_cons.mp h).1.symm hc

theorem digitsValue_append (ds es : List Char) :
    digitsValue 10 (ds ++ es) = digitsValue 10 ds * 10 ^ es.length + digitsValue 10 es := by
  unfold digitsValue
  rw [List.foldl_append]
  generalize List.foldl _ 0 ds = v
  have : ∀ (es : List Char) (v w : Nat) (f : Char → Nat),
      es.foldl (fun n d => 10 * n + f d) (v + w) =
        v * 10 ^ es.length + es.foldl (fun n d => 10 * n + f d) w := by
    intro es
    induction es with
    | nil => intro v w f; simp
    | cons e es ih =>
      intro v w f
      rw [List.foldl_cons, List.foldl_cons, List.length_cons,
        show 10 * (v + w) + f e = 10 * v + (10 * w + f e) by omega, ih, Nat.pow_succ]
      ring
  exact this es v 0 _

theorem decimal_ok {a : String} {d p : Nat} (h : literalValue a = some (.decimal d p)) :
    literal a = some (.const (.rational (mkRat d (10 ^ p)))) := by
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
      have other : ∀ {e : Char} {l : List Char}, e.isDigit = false → (∀ d ∈ l, d.isDigit = true) → e ∉ l :=
        fun he h h' => by rw [h _ h'] at he; contradiction
      have ha : a = String.ofList (whole ++ '.' :: places) := by rw [ht]; simp
      obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hn
      have hc := hw c (by simp)
      have hne : ∀ d : Char, d.isDigit = false → c ≠ d := fun d hd e => by
        rw [e, hd] at hc; contradiction
      rw [literal_digit (a := a) (by rw [← ht]; rfl) hc]
      have none_of : ∀ e : Char, e.isDigit = false → e ≠ '.' → e ∉ c :: cs ++ '.' :: places := by
        intro e he hd h
        rcases List.mem_append.mp h with h | h
        · exact other he hw h
        · rcases List.mem_cons.mp h with h | h
          · exact hd h
          · exact other he hq h
      have h0 : a.toInt? = none := by
        cases hi : a.toInt? with
        | none => rfl
        | some i =>
          rcases String.toInt?_eq_some_iff.mp hi with ⟨b, hb, -⟩ | ⟨t, hb, -⟩
          · have := String.isNat_iff.mp (String.isSome_toNat? ▸ (by rw [hb]; rfl : a.toNat?.isSome = true))
            exact absurd (this.2.1 '.' (by rw [← ht]; simp)) (by decide)
          · exact absurd (by rw [ht, hb]; simp : '-' ∈ c :: cs ++ '.' :: places)
              (none_of '-' (by decide) (by decide))
      have h1 : a.splitOn "/" = [a] := by
        rw [ha]
        exact split_none (e := '/') (by decide) (by decide) (none_of '/' (by decide) (by decide))
      have h2 : a.splitOn "." = [String.ofList (c :: cs), String.ofList places] := by
        rw [ha]
        exact split_point (other (by decide) hw) (other (by decide) hq)
      have h3 : a.contains '_' = false := by
        rw [String.contains_char_eq, ← ht]
        simpa using none_of '_' (by decide) (by decide)
      have h4 : (String.ofList (c :: cs)).startsWith "-" = false :=
        not_prefix (c := c) (cs := cs) (by simp) (hne '-' (by decide))
      have h5 : ((String.ofList (c :: cs)).dropPrefix "-") = (String.ofList (c :: cs)).toSlice := by
        change ((String.ofList (c :: cs)).toSlice.dropPrefix? "-").getD _ = _
        rw [String.Slice.dropPrefix?_eq_none_iff.mpr h4]
        rfl
      have h6 : (String.ofList (c :: cs)).toSlice.toNat? = some (digitsValue 10 (c :: cs)) :=
        toNat_digits (by simp) hw
      unfold number
      rw [h0, h1, h2, h3]
      dsimp only
      rw [h4, h5, h6, toNat_digits hd.2.1 hq]
      have hv : digitsValue 10 (c :: cs) * 10 ^ places.length + digitsValue 10 places =
          digitsValue 10 (c :: cs ++ places) := by
        rw [digitsValue_append]
      simp only [guard, String.length_ofList, hv, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
        Option.pure_def, Option.bind_eq_bind, Option.bind_some, Int.one_mul]
    · cases h
  · cases h

/-! ## Escapes in strings -/

/-- The loop of `escape?` over the hexadecimal digits, on the characters. -/
def hexes (braced : Bool) : List Nat → List Char → Nat → Option (List Char × Nat)
  | [], cs, n => some (cs, n)
  | _ :: _, [], _ => none
  | i :: is, c :: cs, n =>
    if braced && decide (i > 0) && c == '}' then some (c :: cs, n)
    else if isHexDigit c then hexes braced is cs (16 * n + digit' c) else none

theorem hexes_loop {s : String} {braced : Bool} {f : Nat → s.Pos × Nat → Option (ForInStep (s.Pos × Nat))}
    (h0 : ∀ i p n, p.get? = none → f i (p, n) = none)
    (h1 : ∀ i p n c, p.get? = some c → f i (p, n) =
      if braced && decide (i > 0) && c == '}' then some (.done (p, n))
      else if isHexDigit c then some (.yield (p.next!, 16 * n + digit' c)) else none) :
    ∀ (is : List Nat) (cs a : List Char) (p : s.Pos) (n : Nat), At p a cs →
      match hexes braced is cs n with
      | none => forIn is (p, n) f = none
      | some (cs', n') => ∃ p' a', forIn is (p, n) f = some (p', n') ∧ At p' a' cs'
  | [], cs, a, p, n, h => ⟨p, a, rfl, h⟩
  | i :: is, [], a, p, n, h => by
    rw [hexes, List.forIn_cons, h0 _ _ _ h.get_nil]
    rfl
  | i :: is, c :: cs, a, p, n, h => by
    rw [hexes, List.forIn_cons, h1 _ _ _ _ h.get_cons]
    by_cases hb : (braced && decide (i > 0) && c == '}') = true
    · rw [ite_eq_left hb, ite_eq_left hb]
      exact ⟨p, a, rfl, h⟩
    · rw [ite_eq_right hb, ite_eq_right hb]
      by_cases hc : isHexDigit c = true
      · rw [ite_eq_left hc, ite_eq_left hc]
        exact hexes_loop h0 h1 is cs _ _ _ h.next
      · rw [ite_eq_right hc, ite_eq_right hc]
        rfl

/-- The number in braces, read with a limit of so many more digits. -/
theorem hexes_braces : ∀ (is : List Nat) (cs : List Char) (n : Nat), (∀ i ∈ is, i > 0) →
    ((hexes true is cs n).bind fun (cs, n) => match cs with
      | '}' :: r => if n < 0x30000 then some (n, r) else none
      | _ => none) =
    if (cs.takeWhile isHexDigit).length ≤ is.length then
      match cs.drop (cs.takeWhile isHexDigit).length with
      | '}' :: r =>
        if (cs.takeWhile isHexDigit).foldl (fun n d => 16 * n + digit' d) n < 0x30000 then
          some ((cs.takeWhile isHexDigit).foldl (fun n d => 16 * n + digit' d) n, r) else none
      | _ => none
    else none
  | [], cs, n, _ => by
    cases cs with
    | nil => rfl
    | cons c cs =>
      by_cases hc : isHexDigit c = true
      · have : c ≠ '}' := hex_ne hc hex_brace
        simp [hexes, hc, this]
      · simp [hexes, hc]
  | i :: is, [], n, _ => rfl
  | i :: is, c :: cs, n, h => by
    have hi : decide (i > 0) = true := by simpa using h i (by simp)
    by_cases hb : c = '}'
    · subst hb
      simp [hexes, hi, hex_brace]
    · by_cases hc : isHexDigit c = true
      · have := hexes_braces is cs (16 * n + digit' c) fun i h' => h i (by simp [h'])
        simp only [hexes, hb, hc, hi, Bool.true_and, beq_iff_eq, ite_false, ite_true, this,
          List.takeWhile_cons_of_pos hc, List.length_cons, List.drop_succ_cons, List.foldl_cons,
          Nat.add_le_add_iff_right]
      · simp [hexes, hb, hc]

/-- A step of the loop of `escape?`. -/
def step {s : String} (braced : Bool) (i : Nat) (x : s.Pos × Nat) : Option (ForInStep (s.Pos × Nat)) :=
  x.1.get?.bind fun c =>
    if braced && decide (i > 0) && c == '}' then some (.done x)
    else if isHexDigit c then some (.yield (x.1.next!, 16 * x.2 + digit' c)) else none

theorem escape_eq {s : String} (p : s.Pos) : escape? p =
    if p.get? = some 'u' then
      if p.next!.get? = some '{' then
        (forIn [0, 1, 2, 3, 4] (p.next!.next!, 0) (step true)).bind fun (p, n) =>
          if n < 0x30000 ∧ p.get? = some '}' then some (n, p.next!) else none
      else (forIn [0, 1, 2, 3] (p.next!, 0) (step false)).bind fun (p, n) => some (n, p)
    else none := by
  have loop : ∀ (braced : Bool) (is : List Nat) (x : s.Pos × Nat),
      (forIn is x fun i x => do
        let c ← x.1.get?
        if (braced && decide (i > 0) && c == '}') = true then pure (ForInStep.done (x.1, x.2))
        else do
          guard (c.isHexDigit = true)
          pure (ForInStep.yield (x.1.next!, 16 * x.2 + digit c))) = forIn is x (step braced) := by
    intro braced is x
    congr 1
    funext i x
    unfold step
    cases x.1.get? with
    | none => rfl
    | some c =>
      simp only [Option.bind_eq_bind, Option.bind_some, hex_eq, digit_eq]
      split
      · rfl
      · split
        · rename_i h; rw [h]; rfl
        · rename_i h; simp [guard, h]
  unfold escape?
  dsimp only
  by_cases h : p.get? = some 'u'
  · rw [ite_eq_left h, h]
    by_cases hb : p.next!.get? = some '{'
    · rw [ite_eq_left hb, hb]
      rw [← loop true]
      simp only [Std.Legacy.Range.forIn_eq_forIn_range', beq_self_eq_true, ite_true]
      change Option.bind (forIn _ _ _) _ = Option.bind (forIn _ _ _) _
      congr 1
      funext x
      by_cases h1 : x.2 < 0x30000 ∧ x.1.get? = some '}'
      · simp [guard, h1.1, h1.2]
      · rw [ite_eq_right h1]
        have : (decide (x.2 < 0x30000) && x.1.get? == some '}') = false := by
          simpa using h1
        change Option.bind (guard ((decide (x.2 < 0x30000) && x.1.get? == some '}') = true)) _ = _
        rw [this]
        rfl
    · rw [ite_eq_right hb, ← loop false]
      have : (p.next!.get? == some '{') = false := by simpa using hb
      rw [this]
      simp only [Std.Legacy.Range.forIn_eq_forIn_range', beq_self_eq_true, Bool.false_eq_true, ite_false]
      rfl
  · rw [ite_eq_right h]
    have : (p.get? == some 'u') = false := by simpa using h
    rw [this]
    rfl

theorem escape_braces (cs : List Char) : escape ('u' :: '{' :: cs) =
    (hexes true [0, 1, 2, 3, 4] cs 0).bind fun (cs, n) => match cs with
      | '}' :: r => if n < 0x30000 then some (n, r) else none
      | _ => none := by
  have hv : ∀ ds, digitsValue 16 ds = ds.foldl (fun n d => 16 * n + digit' d) 0 := fun ds => rfl
  cases cs with
  | nil => rfl
  | cons c cs =>
    by_cases hc : isHexDigit c = true
    · have := hexes_braces [1, 2, 3, 4] cs (16 * 0 + digit' c) (by simp)
      simp only [hexes, hc, Nat.lt_irrefl, gt_iff_lt, decide_false, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ite_false, ite_true, this]
      unfold escape
      simp only [List.takeWhile_cons_of_pos hc, List.length_cons, List.length_nil, List.drop_succ_cons, hv, List.foldl_cons]
      generalize List.foldl _ _ _ = v
      split
      · rename_i he
        by_cases h1 : (cs.takeWhile isHexDigit).length ≤ 4
        · simp [h1, he]
        · simp [h1]
      · simp
    · have : hexes true [0, 1, 2, 3, 4] (c :: cs) 0 = none := by simp [hexes, hc]
      rw [this]
      unfold escape
      simp only [List.takeWhile_cons_of_neg hc, List.length_nil, List.drop_zero]
      split
      · simp
      · rfl

theorem escape_digits {c : Char} {cs : List Char} (hc : c ≠ '{') : escape ('u' :: c :: cs) =
    (hexes false [0, 1, 2, 3] (c :: cs) 0).map fun (cs, n) => (n, cs) := by
  have hv : ∀ ds, digitsValue 16 ds = ds.foldl (fun n d => 16 * n + digit' d) 0 := fun ds => rfl
  unfold escape
  split
  · rename_i h; exact absurd (List.cons.inj (List.cons.inj h).2).1 hc
  · rename_i h
    obtain ⟨rfl, rfl⟩ := List.cons.inj (List.cons.inj h).2
    rename_i b d e r _
    simp only [hexes, Bool.false_and, Bool.false_eq_true, ite_false, List.all_cons, List.all_nil, hv,
      List.foldl_cons, List.foldl_nil]
    cases isHexDigit c <;> cases isHexDigit b <;> cases isHexDigit d <;> cases isHexDigit e <;> simp
  · rename_i h1 h2
    rcases cs with _ | ⟨b, _ | ⟨d, _ | ⟨e, r⟩⟩⟩
    · simp [hexes]
    · simp [hexes]
    · simp [hexes]
    · exact absurd rfl (h2 _ _ _ _ _)

theorem escape_ok {s : String} {p : s.Pos} {a cs : List Char} (h : At p a cs) :
    match escape cs with
    | none => escape? p = none
    | some (n, r) => ∃ q a', escape? p = some (n, q) ∧ At q a' r := by
  rw [escape_eq]
  cases cs with
  | nil =>
    rw [h.get_nil]
    simp [escape]
  | cons c cs =>
    by_cases hc : c = 'u'
    · subst hc
      have h1 := h.next
      rw [h.get_cons, ite_eq_left rfl]
      cases cs with
      | nil =>
        rw [h1.get_nil]
        have := hexes_loop (f := step false) (braced := false) (fun i p n h => by simp [step, h])
          (fun i p n c h => by simp [step, h]) [0, 1, 2, 3] _ _ _ 0 h1
        simp only [hexes] at this
        simp [escape, this]
      | cons c cs =>
        by_cases hb : c = '{'
        · subst hb
          have key := hexes_loop (f := step true) (braced := true) (fun i p n h => by simp [step, h])
            (fun i p n c h => by simp [step, h]) [0, 1, 2, 3, 4] _ _ _ 0 h1.next
          rw [h1.get_cons, ite_eq_left rfl, escape_braces]
          cases hx : hexes true [0, 1, 2, 3, 4] cs 0 with
          | none =>
            rw [hx] at key
            rw [key]
            rfl
          | some x =>
            obtain ⟨cs', n⟩ := x
            rw [hx] at key
            obtain ⟨q, a', h2, h3⟩ := key
            rw [h2]
            simp only [Option.bind_some]
            by_cases hr : ∃ r, cs' = '}' :: r
            · obtain ⟨r, rfl⟩ := hr
              rw [h3.get_cons]
              by_cases hn : n < 0x30000
              · simp only [hn, true_and, ite_true]
                exact ⟨_, _, rfl, h3.next⟩
              · simp [hn]
            · have h4 : ¬(n < 0x30000 ∧ q.get? = some '}') := by
                rintro ⟨-, h4⟩
                cases cs' with
                | nil => rw [h3.get_nil] at h4; contradiction
                | cons d r =>
                  rw [h3.get_cons] at h4
                  exact hr ⟨r, by rw [Option.some.inj h4]⟩
              rw [ite_eq_right h4]
              have : (match cs' with
                  | '}' :: r => if n < 0x30000 then some (n, r) else none
                  | _ => none) = none := by
                split
                · exact absurd ⟨_, rfl⟩ hr
                · rfl
              rw [this]
        · have key := hexes_loop (f := step false) (braced := false) (fun i p n h => by simp [step, h])
            (fun i p n c h => by simp [step, h]) [0, 1, 2, 3] _ _ _ 0 h1
          rw [h1.get_cons, ite_eq_right (by simpa using hb), escape_digits hb]
          cases hx : hexes false [0, 1, 2, 3] (c :: cs) 0 with
          | none =>
            rw [hx] at key
            rw [key]
            rfl
          | some x =>
            rw [hx] at key
            obtain ⟨q, a', h2, h3⟩ := key
            rw [h2]
            exact ⟨q, a', rfl, h3⟩
    · have : escape (c :: cs) = none := by
        unfold escape
        split
        · rename_i h; exact absurd (List.cons.inj h).1 hc
        · rename_i h; exact absurd (List.cons.inj h).1 hc
        · rfl
      rw [this, h.get_cons, ite_eq_right (by simpa using hc)]

/-! ## Strings -/

theorem forIn_id {β : Type} (f : Unit → β → Id (ForInStep β)) (b : β) :
    forIn (m := Id) Lean.Loop.mk b f = match f () b with
      | .done b => b
      | .yield b => forIn (m := Id) Lean.Loop.mk b f := by
  change Lean.Loop.forIn _ _ _ = _
  rw [Lean.Loop.forIn_eq_of_monadTail]
  change (match f () b with | .done b => _ | .yield b => _) = _
  cases f () b <;> rfl

theorem escape_length {cs r : List Char} {n : Nat} (h : escape cs = some (n, r)) :
    r.length ≤ cs.length := by
  unfold escape at h
  split at h
  · rename_i rest
    dsimp only at h
    split at h
    · rename_i r' hd
      split at h
      · obtain rfl := (Prod.mk.inj (Option.some.inj h)).2
        have := congrArg List.length hd
        simp only [List.length_drop, List.length_cons] at this ⊢
        omega
      · contradiction
    · contradiction
  · split at h
    · obtain rfl := (Prod.mk.inj (Option.some.inj h)).2
      simp only [List.length_cons]
      omega
    · contradiction
  · contradiction

theorem codes_plain {c : Char} {cs : List Char} {n : Nat} (hb : c ≠ '\\')
    (hq : ∀ r, c = '"' → cs ≠ '"' :: r) :
    SmtLib.stringCodes (n + 1) (c :: cs) = c.toNat :: SmtLib.stringCodes n cs := by
  rw [SmtLib.stringCodes.eq_def]
  generalize hx : c :: cs = xs
  generalize hm : n + 1 = m
  split
  · contradiction
  · contradiction
  · obtain ⟨rfl, rfl⟩ := List.cons.inj hx
    exact absurd rfl (hq _ rfl)
  · exact absurd (List.cons.inj hx).1 hb
  · obtain ⟨rfl, rfl⟩ := List.cons.inj hx
    obtain rfl := Nat.succ.inj hm
    rfl

theorem strings_loop {s : String} {f : Unit → s.Pos × List Nat → Id (ForInStep (s.Pos × List Nat))}
    (h0 : ∀ p codes, p.get? = none → f () (p, codes) = .done (p, codes))
    (h1 : ∀ p codes c, p.get? = some c → f () (p, codes) =
      match (if c = '\\' then escape? p.next! else none) with
      | some (n, q) => .yield (q, n :: codes)
      | none => if c = '"' ∧ p.next!.get? = some '"' then .yield (p.next!.next!, c.toNat :: codes)
        else .yield (p.next!, c.toNat :: codes)) :
    ∀ (n : Nat) (cs a : List Char) (p : s.Pos) (codes : List Nat), cs.length ≤ n → At p a cs →
      (forIn (m := Id) Lean.Loop.mk (p, codes) f).2 = (SmtLib.stringCodes n cs).reverse ++ codes := by
  intro n
  induction n with
  | zero =>
    intro cs a p codes hn h
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hn)
    rw [forIn_id, h0 _ _ h.get_nil]
    simp [stringCodes_nil]
  | succ n ih =>
    intro cs a p codes hn h
    cases cs with
    | nil =>
      rw [forIn_id, h0 _ _ h.get_nil]
      simp [stringCodes_nil]
    | cons c cs =>
      rw [forIn_id, h1 _ _ _ h.get_cons]
      replace hn : cs.length ≤ n := by simpa using hn
      by_cases hb : c = '\\'
      · subst hb
        have he := escape_ok h.next
        rw [ite_eq_left rfl]
        rw [SmtLib.stringCodes.eq_def]
        cases hx : escape cs with
        | none =>
          rw [hx] at he
          rw [he]
          dsimp only
          rw [ite_eq_right (fun h => absurd h.1 (by decide))]
          dsimp only
          rw [ih _ _ _ _ hn h.next]
          simp [hx]
        | some x =>
          obtain ⟨k, r⟩ := x
          rw [hx] at he
          obtain ⟨q, a', h2, h3⟩ := he
          rw [h2]
          dsimp only
          rw [ih _ _ _ _ (Nat.le_trans (escape_length hx) hn) h3]
          simp [hx]
      · rw [ite_eq_right hb]
        dsimp only
        by_cases hq : c = '"' ∧ p.next!.get? = some '"'
        · rw [ite_eq_left hq]
          obtain ⟨rfl, h2⟩ := hq
          cases cs with
          | nil => rw [h.next.get_nil] at h2; contradiction
          | cons d cs =>
            rw [h.next.get_cons] at h2
            obtain rfl := Option.some.inj h2
            dsimp only
            rw [ih _ _ _ _ (Nat.le_of_succ_le (by simpa using hn)) h.next.next]
            simp [SmtLib.stringCodes]
        · rw [ite_eq_right hq]
          dsimp only
          rw [ih _ _ _ _ hn h.next]
          rw [codes_plain hb fun r h1 h2 => hq ⟨h1, by subst h2; exact h.next.get_cons⟩]
          simp

theorem stringCodes_eq (body : String) :
    stringCodes body = SmtLib.stringCodes body.toList.length body.toList := by
  unfold stringCodes
  change (Prod.snd (forIn (m := Id) Lean.Loop.mk (body.startPos, []) _)).reverse = _
  rw [strings_loop ?_ ?_ body.toList.length body.toList [] body.startPos [] (Nat.le_refl _) (at_start body)]
  · simp
  · intro p codes h
    dsimp only
    rw [h]
    rfl
  · intro p codes c h
    dsimp only
    rw [h]
    dsimp only
    by_cases hb : c = '\\'
    · subst hb
      simp only [beq_self_eq_true, ite_true]
      cases escape? p.next! with
      | some x => rfl
      | none => rfl
    · have h1 : (c == '\\') = false := by simpa using hb
      rw [h1, ite_eq_right hb]
      simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq]
      split <;> rfl

theorem string_ok {a : String} {cs : List Nat} (h : literalValue a = some (.string cs)) :
    literal a = some (.const (.string cs)) := by
  unfold literalValue at h
  split at h
  · split at h <;> cases h
  · split at h <;> cases h
  · rename_i rest hl
    split at h
    · rename_i inner hr
      cases h
      have hr : rest = inner.reverse ++ ['"'] := by simpa using congrArg List.reverse hr
      subst hr
      have h1 : ((a.drop 1).dropEnd 1).toString = String.ofList inner.reverse := by
        change ((a.drop 1).dropEnd 1).copy = _
        rw [← String.ofList_toList (s := ((a.drop 1).dropEnd 1).copy), String.Slice.toList_copy_dropEnd,
          String.toList_copy_drop, hl]
        simp
      have h2 : a.back = '"' := by
        rw [String.back_eq, String.back?_eq, hl, ← List.cons_append, List.getLast?_concat]
        rfl
      have h3 : 2 ≤ a.length := by
        rw [← String.length_toList, hl]
        simp
      unfold literal
      rw [isEmpty_false hl, front_eq hl, h1, h2, stringCodes_eq]
      have h4 : ∀ x : Char, x ≠ '"' → a.startsWith (String.ofList ['#', x]) = false := by
        intro x hx
        cases h : a.startsWith (String.ofList ['#', x]) with
        | false => rfl
        | true =>
          rw [String.startsWith_string_iff, hl] at h
          simp at h
      have h5 : a.startsWith "#b" = false := h4 'b' (by decide)
      have h6 : a.startsWith "#x" = false := h4 'x' (by decide)
      rw [h5, h6]
      have h7 : (('"' == '"' && '"' == '"' && decide (a.length ≥ 2)) = true) := by simpa using h3
      simp only [guard, Bool.not_false, ite_true, show Char.isDigit '"' = false from rfl,
        show ('"' == '-') = false from rfl, Bool.or_false, Bool.false_eq_true, ite_false, h7]
      simp
    · contradiction
  · dsimp only at h
    split at h
    · split at h <;> cases h
    · cases h

theorem bits_ok {a : String} {w n : Nat} (h : literalValue a = some (.bits w n)) :
    literal a = some (.const (.bitVector (w : Int) (n : Int))) := by
  have other : ∀ {c x : Char} {ds : List Char}, a.toList = '#' :: c :: ds →
      a.startsWith (String.ofList ['#', x]) = decide (c = x) := by
    intro c x ds hl
    rw [Bool.eq_iff_iff, String.startsWith_string_iff, hl]
    simp [eq_comm]
  unfold literalValue at h
  split at h
  · rename_i ds hl
    split at h
    · rename_i hd
      cases h
      have hds : ∀ d ∈ ds, d = '0' ∨ d = '1' := by
        simpa using hd.2
      unfold literal
      rw [isEmpty_false hl, front_eq hl]
      have h5 : a.startsWith "#b" = true := other (x := 'b') hl
      rw [h5, bits_eq (width := 1) (ds := ds) hd.1 (by rw [String.toList_copy_drop, hl]; rfl)
        (fun d h' => by rcases hds d h' with rfl | rfl <;> decide)
        (fun d h' => by rcases hds d h' with rfl | rfl <;> decide)]
      simp [guard]
    · contradiction
  · rename_i ds hl
    split at h
    · rename_i hd
      cases h
      have hds : ∀ d ∈ ds, isHexDigit d = true := List.all_eq_true.mp hd.2
      unfold literal
      rw [isEmpty_false hl, front_eq hl]
      have h5 : a.startsWith "#b" = false := other (x := 'b') hl
      have h6 : a.startsWith "#x" = true := other (x := 'x') hl
      rw [h5, h6, bits_eq (width := 4) (ds := ds) hd.1 (by rw [String.toList_copy_drop, hl]; rfl) hds
        (fun d h' => by simpa [hex_eq] using hds d h')]
      simp [guard]
    · contradiction
  · split at h <;> cases h
  · dsimp only at h
    split at h
    · split at h <;> cases h
    · cases h

/-- **Telos reads a constant as Noesis does.** -/
theorem literal_ok {a : String} {v : SmtLib.Literal} {t : Smtm.SmtTerm} (h : literalValue a = some v)
    (ht : LogosTheories.literalTerm v = some t) :
    ∃ c, literal a = some (.const c) ∧ (∀ i, c ≠ .integer i) ∧ (Node.const c).toSmt = t := by
  cases v with
  | decimal d p =>
    obtain rfl := Option.some.inj ht
    exact ⟨_, decimal_ok h, by simp, by simp only [Node.toSmt, Node.toEo, Const.toEo]; rfl⟩
  | bits w n =>
    obtain rfl := Option.some.inj ht
    exact ⟨_, bits_ok h, by simp, by simp only [Node.toSmt, Node.toEo, Const.toEo]; rfl⟩
  | string cs =>
    simp only [LogosTheories.literalTerm] at ht
    split at ht
    · obtain rfl := Option.some.inj ht
      exact ⟨_, string_ok h, by simp, by simp only [Node.toSmt, Node.toEo, Const.toEo]; rfl⟩
    · contradiction

end Noesis.TelosLiterals
