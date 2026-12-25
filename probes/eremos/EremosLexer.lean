import Eremos.Sexp
import Noesis.Proof.Lexer

/-!
# Eremos reads the right S-expressions

Eremos reads the bytes of a text, and `Noesis.Lexer` defines its S-expressions by its characters.
Here we prove that they agree: on a problem file that has a reading, each S-expression that Eremos
reads is the next one of the text (`next_cons`), unless Eremos refuses it, and it finds the end
where the text ends (`next_nil`).
-/

namespace Noesis.EremosLexer

open Lexer

/-! ## Bytes and characters -/

/-- The bytes of a text. -/
def bytes (cs : List Char) : List UInt8 := cs.flatMap String.utf8EncodeChar

/-- The characters `cs` are what is left of the input `b` at position `i`. -/
def At (b : ByteArray) (i : Nat) (cs : List Char) : Prop := b.data.toList.drop i = bytes cs

theorem at_start (text : String) : At text.toUTF8 0 text.toList := by
  have h : text.toUTF8 = text.toList.utf8Encode := by
    rw [String.toUTF8_eq_toByteArray, String.utf8Encode_toList]
  rw [At, h]
  simp [List.utf8Encode, bytes]

theorem bytes_append (s r : List Char) : bytes (s ++ r) = bytes s ++ bytes r := by
  simp [bytes]

theorem At.skip {b i s r} (h : At b i (s ++ r)) : At b (i + (bytes s).length) r := by
  rw [At, ← List.drop_drop, h, bytes_append, List.drop_left]

theorem At.size {b i cs} (h : At b i cs) (hc : cs ≠ []) : i < b.size := by
  apply Classical.byContradiction
  intro hi
  rw [At, List.drop_eq_nil_of_le (by simpa using hi)] at h
  cases cs with
  | nil => contradiction
  | cons c cs =>
    have hl := congrArg List.length h
    have := Char.utf8Size_pos c
    simp [bytes] at hl
    omega

theorem At.size_nil {b i} (h : At b i []) : b.size ≤ i := by
  have := congrArg List.length h
  simp only [List.length_drop, Array.length_toList, bytes, List.flatMap_nil,
    List.length_nil] at this
  exact Nat.sub_eq_zero_iff_le.mp this

theorem get!_eq (b : ByteArray) (i : Nat) (h : i < b.size) :
    b.get! i = b.data.toList[i]'(by simpa using h) := by
  cases b with
  | mk a =>
    have h : i < a.size := h
    simp [ByteArray.get!, h]

/-- The byte at a position is the first one of the character there. -/
theorem At.get {b i c cs} (h : At b i (c :: cs)) :
    ∃ x xs, String.utf8EncodeChar c = x :: xs ∧ b.get! i = x := by
  have hi := h.size (by simp)
  cases hc : String.utf8EncodeChar c with
  | nil => exact absurd hc String.utf8EncodeChar_ne_nil
  | cons x xs =>
    refine ⟨x, xs, rfl, ?_⟩
    rw [get!_eq b i hi]
    have hd := List.drop_eq_getElem_cons (l := b.data.toList) (i := i) (by simpa using hi)
    rw [At, hd, bytes, List.flatMap_cons, hc] at h
    exact (List.cons.inj h).1

/-- A character of ASCII is one byte, with its number. -/
theorem encode_ascii {c : Char} (h : c.toNat < 128) :
    String.utf8EncodeChar c = [c.toNat.toUInt8] := by
  have : c.utf8Size = 1 := by
    simp only [Char.utf8Size, Char.toNat] at *
    have : c.val ≤ 0x7f := by
      rw [UInt32.le_iff_toNat_le]; simpa using Nat.le_of_lt_succ h
    simp [this]
  rw [String.utf8EncodeChar_eq_singleton this]
  rfl

/-- All bytes of another character are at least 128. -/
theorem encode_other {c : Char} (h : ¬c.toNat < 128) :
    ∀ x ∈ String.utf8EncodeChar c, ¬x.toNat < 128 := by
  have hor (a b : UInt8) (hb : 128 ≤ b.toNat) : ¬(a ||| b).toNat < 128 := by
    have := Nat.right_le_or (n := a.toNat) (m := b.toNat)
    rw [UInt8.toNat_or]
    omega
  match hs : c.utf8Size, c.utf8Size_pos, c.utf8Size_le_four with
  | 1, _, _ =>
    exfalso
    simp only [Char.utf8Size] at hs
    split at hs
    · rename_i hc
      have : c.val.toNat ≤ 127 := by simpa [UInt32.le_iff_toNat_le] using hc
      exact h (by simp only [Char.toNat]; omega)
    · split at hs <;> try contradiction
      split at hs <;> contradiction
  | 2, _, _ =>
    rw [String.utf8EncodeChar_eq_cons_cons hs]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hor _ _ (by decide)
  | 3, _, _ =>
    rw [String.utf8EncodeChar_eq_cons_cons_cons hs]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact hor _ _ (by decide)
  | 4, _, _ =>
    rw [String.utf8EncodeChar_eq_cons_cons_cons_cons hs]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact hor _ _ (by decide)

/-- A test `p` of bytes and one `P` of characters agree: a character passes if all its bytes do,
and otherwise none does. -/
def Same (p : UInt8 → Bool) (P : Char → Bool) : Prop :=
  ∀ c, ∀ x ∈ String.utf8EncodeChar c, p x = P c

/-- It is enough to compare them on ASCII, if they give one answer for all else. -/
theorem same_of (q : Bool) {p : UInt8 → Bool} {P : Char → Bool}
    (h : ∀ n < 128, p n.toUInt8 = P (Char.ofNat n)) (hp : ∀ n < 256, ¬n < 128 → p n.toUInt8 = q)
    (hP : ∀ c : Char, ¬c.toNat < 128 → P c = q) : Same p P := by
  intro c x hx
  by_cases hc : c.toNat < 128
  · rw [encode_ascii hc, List.mem_singleton] at hx
    rw [hx, h _ hc, Char.ofNat_toNat]
  · have := hp x.toNat x.toNat_lt (encode_other hc x hx)
    rw [hP c hc, ← this]
    simp

/-- A test that only characters of ASCII can pass. -/
theorem ne_ascii {c d : Char} (h : ¬c.toNat < 128) (hd : d.toNat < 128) : (c == d) = false := by
  rw [beq_eq_false_iff_ne]
  rintro rfl
  exact h hd

theorem inRange_ascii {c lo hi : Char} (h : ¬c.toNat < 128) (hh : hi.toNat < 128) :
    inRange c lo hi = false := by
  simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem isSymbolStart_ascii {c : Char} (h : ¬c.toNat < 128) : isSymbolStart c = false := by
  have hx : extraSymbolChars.contains c = false := by
    simp only [List.contains, extraSymbolChars, List.elem_cons, List.elem_nil]
    repeat rw [ne_ascii h (by decide)]
  rw [isSymbolStart, isLetter, hx, inRange_ascii h (by decide), inRange_ascii h (by decide)]
  rfl

theorem isDigit_ascii {c : Char} (h : ¬c.toNat < 128) : isDigit c = false :=
  inRange_ascii h (by decide)

theorem same_eq (x : UInt8) (d : Char) (hd : d.toNat < 128) (hx : x = d.toNat.toUInt8) :
    Same (· == x) (· == d) := by
  subst hx
  intro c y hy
  have hn : ∀ n < 256, (n.toUInt8).toNat = n := fun n hn => by simp; omega
  by_cases hc : c.toNat < 128
  · rw [encode_ascii hc, List.mem_singleton] at hy
    subst hy
    by_cases hcd : c = d
    · subst hcd; simp
    · show (c.toNat.toUInt8 == d.toNat.toUInt8) = (c == d)
      rw [beq_eq_false_iff_ne.mpr hcd, beq_eq_false_iff_ne]
      intro h
      have := congrArg UInt8.toNat h
      rw [hn _ (by omega), hn _ (by omega)] at this
      exact hcd (Char.toNat_inj.mp this)
  · show (y == d.toNat.toUInt8) = (c == d)
    rw [ne_ascii hc hd, beq_eq_false_iff_ne]
    rintro rfl
    exact encode_other hc _ hy (by rw [hn _ (by omega)]; exact hd)

theorem Same.not {p P} (h : Same p P) : Same (fun x => !p x) (fun c => !P c) :=
  fun c x hx => congrArg _ (h c x hx)

theorem Same.and {p P q Q} (h : Same p P) (h' : Same q Q) :
    Same (fun x => p x && q x) (fun c => P c && Q c) :=
  fun c x hx => by simp only [h c x hx, h' c x hx]

theorem same_bar : Same (· == 124) (· == '|') := same_eq _ _ (by decide) rfl
theorem same_quote : Same (· == 34) (· == '"') := same_eq _ _ (by decide) rfl
theorem same_colon : Same (· == 58) (· == ':') := same_eq _ _ (by decide) rfl
theorem same_hash : Same (· == 35) (· == '#') := same_eq _ _ (by decide) rfl
theorem same_semicolon : Same (· == 59) (· == ';') := same_eq _ _ (by decide) rfl
theorem same_lparen : Same (· == 40) (· == '(') := same_eq _ _ (by decide) rfl
theorem same_rparen : Same (· == 41) (· == ')') := same_eq _ _ (by decide) rfl

theorem same_space : Same Eremos.Sexp.isSpace isWhitespace :=
  same_of false (by decide +kernel) (by decide +kernel) fun c h => by
    simp only [isWhitespace]
    repeat rw [ne_ascii h (by decide)]
    rfl

theorem same_digit : Same Eremos.Sexp.isDigit isDigit :=
  same_of false (by decide +kernel) (by decide +kernel) fun _ h => isDigit_ascii h

theorem same_symbol : Same Eremos.Sexp.isSymbolByte (isSymbolChar .problem) :=
  same_of false (by decide +kernel) (by decide +kernel) fun c h => by
    rw [isSymbolChar, isSymbolStart_ascii h, isDigit_ascii h]
    rfl

/-! ## `scan` -/

open Eremos.Sexp (scan skip scanString)

theorem scan_all (b : ByteArray) (p : UInt8 → Bool) : ∀ (l : List UInt8) (i : Nat) (r : List UInt8),
    b.data.toList.drop i = l ++ r → (∀ x ∈ l, p x = true) → scan b p i = scan b p (i + l.length)
  | [], i, r, _, _ => by simp
  | x :: l, i, r, h, hl => by
    have hi : i < b.size := by
      apply Classical.byContradiction
      intro hi
      rw [List.drop_eq_nil_of_le (by simpa using hi)] at h
      simp at h
    have hd := List.drop_eq_getElem_cons (l := b.data.toList) (i := i) (by simpa using hi)
    rw [hd, List.cons_append] at h
    obtain ⟨hx, hr⟩ := List.cons.inj h
    have hget : b.get! i = x := (get!_eq b i hi).trans hx
    rw [scan, ite_eq_left (by simp [hi, hget, hl x (by simp)]),
      scan_all b p l (i + 1) r hr (fun y hy => hl y (by simp [hy]))]
    simp only [List.length_cons]
    congr 1
    omega

/-- **`scan` is `dropWhile`.** -/
theorem scan_eq {b i cs} {p : UInt8 → Bool} {P : Char → Bool} (hp : Same p P) (h : At b i cs) :
    scan b p i = i + (bytes (cs.takeWhile P)).length ∧ At b (scan b p i) (cs.dropWhile P) := by
  have hsplit := (List.takeWhile_append_dropWhile (p := P) (l := cs)).symm
  have hs := h
  rw [hsplit] at hs
  have hstop : scan b p (i + (bytes (cs.takeWhile P)).length) =
      i + (bytes (cs.takeWhile P)).length := by
    have hr := hs.skip
    generalize i + (bytes (cs.takeWhile P)).length = j at *
    rw [scan, ite_eq_right]
    intro hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    cases hd : cs.dropWhile P with
    | nil => rw [hd] at hr; exact absurd hj.1 (Nat.not_lt.mpr hr.size_nil)
    | cons c r =>
      rw [hd] at hr
      obtain ⟨x, xs, hc, hx⟩ := hr.get
      have hP : P c = false := by
        have := List.head?_dropWhile_not (p := P) (l := cs)
        rw [hd] at this
        simpa using this
      rw [hx, hp c x (by simp [hc]), hP] at hj
      simp at hj
  have hall : scan b p i = i + (bytes (cs.takeWhile P)).length := by
    rw [scan_all b p (bytes (cs.takeWhile P)) i (bytes (cs.dropWhile P)), hstop]
    · rw [← bytes_append, ← hsplit]; exact h
    · intro x hx
      simp only [bytes, List.mem_flatMap] at hx
      obtain ⟨c, hc, hx⟩ := hx
      rw [hp c x hx, mem_takeWhile hc]
  exact ⟨hall, by rw [hall]; exact hs.skip⟩

/-- A test of the byte at a position is one of the character there. -/
theorem At.test {b i c cs} {p : UInt8 → Bool} {P : Char → Bool} (h : At b i (c :: cs))
    (hp : Same p P) : p (b.get! i) = P c := by
  obtain ⟨x, xs, hc, hx⟩ := h.get
  rw [hx, hp c x (by simp [hc])]

/-- The position after a character of ASCII. -/
theorem At.next {b i c cs} (h : At b i (c :: cs)) (hc : c.toNat < 128) : At b (i + 1) cs := by
  have := At.skip (s := [c]) (r := cs) h
  simpa [bytes, encode_ascii hc] using this

/-- `scan` finds the end of a token. -/
theorem scan_token {b i s r} {p : UInt8 → Bool} {P : Char → Bool} (hp : Same p P)
    (h : At b i (s ++ r)) (hs : ∀ c ∈ s, P c = true) (hr : Ends P r) :
    scan b p i = i + (bytes s).length ∧ At b (scan b p i) r := by
  have := scan_eq hp h
  rwa [(span_of_ends hs hr).1, (span_of_ends hs hr).2] at this

/-- The characters between two positions. -/
theorem extract_eq {b i s r} (h : At b i (s ++ r)) :
    String.fromUTF8? (b.extract i (i + (bytes s).length)) = some (String.ofList s) := by
  have he : b.extract i (i + (bytes s).length) = s.utf8Encode := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, h, bytes_append]
    simp [List.utf8Encode, bytes]
  rw [he, String.fromUTF8?, dite_eq_left ByteArray.isValidUTF8_utf8Encode]
  congr 1

/-! ## White space and comments -/

theorem scan_end {b i p} (h : At b i []) : scan b p i = i := by
  rw [scan, ite_eq_right]
  have := h.size_nil
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  omega

theorem scan_stop {b i c cs p P} (hp : Same p P) (h : At b i (c :: cs)) (hc : P c = false) :
    scan b p i = i := by
  rw [scan, ite_eq_right]
  simp [h.test hp, hc]

theorem scan_step {b i c cs p P} (hp : Same p P) (h : At b i (c :: cs)) (hc : P c = true)
    (ha : c.toNat < 128) : scan b p i = scan b p (i + 1) := by
  have h1 := (scan_eq hp h).1
  have h2 := (scan_eq hp (h.next ha)).1
  rw [h1, h2, List.takeWhile_cons, ite_eq_left hc]
  simp [bytes, encode_ascii ha]
  omega

theorem isWhitespace_ascii {c : Char} (h : isWhitespace c = true) : c.toNat < 128 := by
  simp only [isWhitespace, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> decide

theorem skip_end {b i} (h : At b i []) : skip b i = i := by
  rw [skip]
  simp only [scan_end h]
  have := h.size_nil
  rw [ite_eq_right]
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  omega

theorem skip_space {b i c cs} (h : At b i (c :: cs)) (hc : isWhitespace c = true) :
    skip b i = skip b (i + 1) := by
  rw [skip, scan_step same_space h hc (isWhitespace_ascii hc)]
  conv => rhs; rw [skip]

theorem skip_stop {b i c cs} (h : At b i (c :: cs)) (hc : isWhitespace c = false) (hs : c ≠ ';') :
    skip b i = i := by
  rw [skip]
  simp only [scan_stop same_space h hc]
  rw [ite_eq_right]
  have := h.test same_semicolon
  simp [this, hs]

/-- What does not end a comment. -/
def inLine (c : Char) : Bool := !(c == '\n') && !(c == '\r')

theorem same_inLine : Same (fun c => c != 10 && c != 13) inLine :=
  ((same_eq 10 '\n' (by decide) rfl).not).and ((same_eq 13 '\r' (by decide) rfl).not)

theorem skip_comment {b i cs} (h : At b i (';' :: cs)) :
    ∃ j, skip b i = skip b j ∧ At b j (cs.dropWhile inLine) := by
  refine ⟨_, ?_, (scan_eq same_inLine h).2⟩
  rw [skip]
  simp only [scan_stop same_space h (by decide)]
  rw [ite_eq_left]
  simp [h.test same_semicolon, h.size]

/-- The line of a comment ends where the comment does, but for a carriage return. -/
theorem line_cases {s : List Char} (hs : ∀ c ∈ s, c ≠ '\n') (hl : Lexicon.problem.isLine s = true) :
    ∃ t, (∀ c ∈ t, inLine c = true) ∧ (s = t ∨ s = t ++ ['\r']) := by
  have hl : ∀ c ∈ s.dropLast, c ≠ '\r' := by
    simpa [Lexicon.isLine, Lexicon.problem] using hl
  have hin {c} (h1 : c ≠ '\n') (h2 : c ≠ '\r') : inLine c = true := by simp [inLine, h1, h2]
  rcases List.eq_nil_or_concat s with rfl | ⟨t, d, rfl⟩
  · exact ⟨[], by simp, .inl rfl⟩
  · simp only [List.concat_eq_append, List.dropLast_concat] at hl hs ⊢
    have ht : ∀ c ∈ t, inLine c = true := fun c hc => hin (hs c (by simp [hc])) (hl c hc)
    by_cases hd : d = '\r'
    · exact ⟨t, ht, .inr (by rw [hd])⟩
    · refine ⟨t ++ [d], ?_, .inl rfl⟩
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ht c hc
      · rw [List.mem_singleton.mp hc]
        exact hin (hs d (by simp)) hd

/-- **`skip` goes to the next token.** -/
theorem skip_spec {cs toks} (hx : Lexes .problem cs toks) : ∀ {b i}, At b i cs →
    ∃ cs', At b (skip b i) cs' ∧ (cs' = [] ∧ toks = [] ∨ ∃ tok rest toks', toks = tok :: toks' ∧
      Token .problem cs' tok rest ∧ Lexicon.problem.separates tok rest = true ∧
      Lexes .problem rest toks') := by
  induction hx with
  | nil =>
    intro b i h
    exact ⟨[], by rwa [skip_end h], .inl ⟨rfl, rfl⟩⟩
  | space hc _ ih =>
    intro b i h
    rw [skip_space h hc]
    exact ih (h.next (isWhitespace_ascii hc))
  | comment hs hl _ ih =>
    intro b i h
    rename_i s cs toks _
    rw [List.cons_append] at h
    obtain ⟨j, hj, hr⟩ := skip_comment h
    rw [hj]
    obtain ⟨t, ht, rfl | rfl⟩ := line_cases hs hl
    · rw [(span_of_ends (r := '\n' :: cs) ht (by intro d hd; simp at hd; subst hd; rfl)).2] at hr
      rw [skip_space hr (by decide)]
      exact ih (hr.next (by decide))
    · rw [List.append_assoc, (span_of_ends (r := ['\r'] ++ '\n' :: cs) ht
        (by intro d hd; simp at hd; subst hd; rfl)).2] at hr
      have hr' := hr.next (by decide)
      rw [skip_space hr (by decide), skip_space hr' (by decide)]
      exact ih (hr'.next (by decide))
  | lastComment hs hl =>
    intro b i h
    obtain ⟨j, hj, hr⟩ := skip_comment h
    rw [hj]
    obtain ⟨t, ht, rfl | rfl⟩ := line_cases hs hl
    · have := (span_of_ends (r := []) ht (by intro d hd; simp at hd)).2
      rw [List.append_nil] at this
      rw [this] at hr
      exact ⟨[], by rwa [skip_end hr], .inl ⟨rfl, rfl⟩⟩
    · rw [(span_of_ends (r := ['\r']) ht (by intro d hd; simp at hd; subst hd; rfl)).2] at hr
      have hr' := hr.next (by decide)
      rw [skip_space hr (by decide)]
      exact ⟨[], by rwa [skip_end hr'], .inl ⟨rfl, rfl⟩⟩
  | token ht hs hr _ =>
    intro b i h
    obtain ⟨c, cs', rfl, hw, hc⟩ := ht.head
    exact ⟨_, by rwa [skip_stop h hw hc], .inr ⟨_, _, _, rfl, ht, hs, hr⟩⟩

/-! ## Atoms -/

/-- What Eremos makes of a token. -/
def atomOf : List Char → Eremos.Sexp
  | [] => .symbol ""
  | c :: s =>
    if c = '|' then .symbol (String.ofList s.dropLast)
    else if c = '"' then .string ((String.ofList s.dropLast).replace "\"\"" "\"")
    else if c = ':' then .keyword (String.ofList (c :: s))
    else if c = '#' then .other (String.ofList (c :: s))
    else if isDigit c then
      if s.all isDigit then .numeral ((String.ofList (c :: s)).toNat?.getD 0)
      else .other (String.ofList (c :: s))
    else if Eremos.Sexp.reservedWords.contains (String.ofList (c :: s)) then
      .reserved (String.ofList (c :: s))
    else .symbol (String.ofList (c :: s))

theorem same_notBar : Same (· != 124) (fun c => !(c == '|')) := same_bar.not
theorem same_notQuote : Same (· != 34) (fun c => !(c == '"')) := same_quote.not

theorem scan_past {b i c cs p P} (hp : Same p P) (h : At b i (c :: cs)) (hc : P c = true) :
    scan b p i = scan b p (i + (bytes [c]).length) := by
  have h1 := (scan_eq hp h).1
  have h2 := (scan_eq hp (At.skip (s := [c]) h)).1
  rw [h1, h2, List.takeWhile_cons, ite_eq_left hc]
  simp [bytes]
  omega

/-- `scanString` finds the quote that ends a string. -/
theorem scanString_spec {s rest} (hs : StringBody s) (he : Ends (· == '"') rest) :
    ∀ {b i}, At b i (s ++ '"' :: rest) → scanString b i = i + (bytes s).length := by
  induction hs with
  | nil =>
    intro b i h
    rw [List.nil_append] at h
    rw [scanString]
    simp only [scan_stop same_notQuote h (by decide)]
    rw [ite_eq_right]
    · simp [bytes]
    · have hn := h.next (by decide)
      cases rest with
      | nil =>
        have := hn.size_nil
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        omega
      | cons d ds => simp [hn.test same_quote, he d rfl]
  | char hc _ ih =>
    intro b i h
    rename_i c s _
    have hq : (!(c == '"')) = true := by
      simp only [isStringChar, Bool.and_eq_true] at hc
      exact hc.2
    have hstep : scanString b i = scanString b (i + (bytes [c]).length) := by
      rw [scanString, scan_past same_notQuote h hq]
      conv => rhs; rw [scanString]
    rw [hstep, ih (At.skip (s := [c]) h)]
    simp [bytes]
    omega
  | quote _ ih =>
    intro b i h
    have h1 := h.next (by decide)
    have h2 := h1.next (by decide)
    rw [scanString]
    simp only [scan_stop same_notQuote h (by decide)]
    rw [ite_eq_left, ih h2]
    · simp [bytes, encode_ascii (c := '"') (by decide)]
      omega
    · simp [h1.test same_quote, h1.size]

/-- Reading a token with `r` gives `x` and goes on at `rest`, or refuses. -/
def Gives (b : ByteArray) (r : Except Eremos.Sexp.Error (Eremos.Sexp × Nat)) (x : Eremos.Sexp)
    (rest : List Char) : Prop :=
  (∃ e, r = .error e) ∨ ∃ j, r = .ok (x, j) ∧ At b j rest

theorem isSymbolStart_facts {c : Char} (h : isSymbolStart c = true) :
    (c == '|') = false ∧ (c == '"') = false ∧ (c == ':') = false ∧ (c == '#') = false ∧
      isDigit c = false ∧ isSymbolChar .problem c = true := by
  have := symbolStart_facts h
  simp [this, isSymbolChar, h]

theorem ends_symbol {rest : List Char} (h : rest.head?.all isDelimiter = true) :
    Ends (isSymbolChar .problem) rest := by
  intro c hc
  rw [hc] at h
  simp only [Option.all_some, isDelimiter, isWhitespace, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide

theorem atom_symbol {b i c s rest} (h : At b i (c :: s ++ rest)) (hc : isSymbolStart c = true)
    (hs : ∀ x ∈ s, isSymbolChar .problem x = true) (he : Ends (isSymbolChar .problem) rest) :
    Gives b (Eremos.Sexp.atom b i) (atomOf (c :: s)) rest := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := isSymbolStart_facts hc
  have hall : ∀ x ∈ c :: s, isSymbolChar .problem x = true := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h6
    · exact hs x hx
  obtain ⟨hj, hr⟩ := scan_token same_symbol h hall he
  refine .inr ⟨_, ?_, hr⟩
  have ht := h
  rw [List.cons_append] at ht
  have h1' := beq_eq_false_iff_ne.mp h1
  have h2' := beq_eq_false_iff_ne.mp h2
  have h3' := beq_eq_false_iff_ne.mp h3
  have h4' := beq_eq_false_iff_ne.mp h4
  simp only [Eremos.Sexp.atom, ht.test same_bar, ht.test same_quote, ht.test same_colon,
    ht.test same_hash, ht.test same_digit, ht.test same_symbol, h1, h2, h3, h4, h5, h6, hj,
    extract_eq h, atomOf, h1', h2', h3', h4']
  simp [pure, Except.pure]

theorem atom_keyword {b i s rest} (h : At b i (':' :: s ++ rest))
    (hs : ∀ x ∈ s, isSymbolChar .problem x = true) (he : Ends (isSymbolChar .problem) rest) :
    Gives b (Eremos.Sexp.atom b i) (atomOf (':' :: s)) rest := by
  have ht := h
  rw [List.cons_append] at ht
  obtain ⟨hj, hr⟩ := scan_token same_symbol (ht.next (by decide)) hs he
  have hx := extract_eq h
  have hl : i + (bytes (':' :: s)).length = i + 1 + (bytes s).length := by
    simp [bytes, encode_ascii (c := ':') (by decide)]; omega
  rw [hl, ← hj] at hx
  simp only [Eremos.Sexp.atom, ht.test same_bar, ht.test same_quote, ht.test same_colon]
  simp only [show (':' == '|') = false from rfl, show (':' == '"') = false from rfl,
    show (':' == ':') = true from rfl, Bool.false_eq_true, ite_false, ite_true]
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, by simp only [hx]; rfl, hr⟩

theorem atom_hash {b i s rest} (h : At b i ('#' :: s ++ rest))
    (hs : ∀ x ∈ s, isSymbolChar .problem x = true) (he : Ends (isSymbolChar .problem) rest) :
    Gives b (Eremos.Sexp.atom b i) (atomOf ('#' :: s)) rest := by
  have ht := h
  rw [List.cons_append] at ht
  obtain ⟨hj, hr⟩ := scan_token same_symbol (ht.next (by decide)) hs he
  have hx := extract_eq h
  have hl : i + (bytes ('#' :: s)).length = i + 1 + (bytes s).length := by
    simp [bytes, encode_ascii (c := '#') (by decide)]; omega
  rw [hl, ← hj] at hx
  simp only [Eremos.Sexp.atom, ht.test same_bar, ht.test same_quote, ht.test same_colon,
    ht.test same_hash]
  simp only [show ('#' == '|') = false from rfl, show ('#' == '"') = false from rfl,
    show ('#' == ':') = false from rfl, show ('#' == '#') = true from rfl,
    Bool.false_eq_true, ite_false, ite_true]
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, by simp only [hx]; rfl, hr⟩

theorem atom_quoted {b i s rest} (h : At b i ('|' :: s ++ '|' :: rest))
    (hs : ∀ c ∈ s, isQuotedChar c = true) :
    Gives b (Eremos.Sexp.atom b i) (atomOf ('|' :: s ++ ['|'])) rest := by
  rw [List.cons_append] at h
  have hn := h.next (by decide)
  obtain ⟨hj, hr⟩ := scan_token same_notBar hn (fun c hc => by
    have := hs c hc
    simp only [isQuotedChar, Bool.and_eq_true] at this
    exact this.1.2) (by intro d hd; simp at hd; subst hd; rfl)
  have hx := extract_eq hn
  rw [← hj] at hx
  simp only [Eremos.Sexp.atom, h.test same_bar]
  simp only [show ('|' == '|') = true from rfl, ite_true]
  split
  · exact .inl ⟨_, rfl⟩
  · split
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, by simp only [hx]; simp [atomOf, pure, Except.pure], hr.next (by decide)⟩

theorem atom_string {b i s rest} (h : At b i ('"' :: s ++ '"' :: rest)) (hs : StringBody s)
    (he : Ends (· == '"') rest) :
    Gives b (Eremos.Sexp.atom b i) (atomOf ('"' :: s ++ ['"'])) rest := by
  rw [List.cons_append] at h
  have hn := h.next (by decide)
  have hj := scanString_spec hs he hn
  have hr := hn.skip
  have hx := extract_eq hn
  rw [← hj] at hx hr
  simp only [Eremos.Sexp.atom, h.test same_bar, h.test same_quote]
  simp only [show ('"' == '|') = false from rfl, show ('"' == '"') = true from rfl,
    Bool.false_eq_true, ite_false, ite_true]
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, by simp only [hx]; simp [atomOf, pure, Except.pure], hr.next (by decide)⟩

theorem bytes_ne_nil {s : List Char} (h : s ≠ []) : 0 < (bytes s).length := by
  cases s with
  | nil => contradiction
  | cons c s =>
    have := Char.utf8Size_pos c
    simp [bytes]
    omega

/-- The first digits are the whole token if and only if all its characters are digits. -/
theorem digits_iff {i c s rest} (hc : isDigit c = true) (he : Ends (isSymbolChar .problem) rest) :
    i + (bytes ((c :: s ++ rest).takeWhile isDigit)).length = i + (bytes (c :: s)).length ↔
      s.all isDigit = true := by
  have he : Ends isDigit rest := fun d hd => by
    have := he d hd
    simp only [isSymbolChar, Bool.or_eq_false_iff] at this
    exact this.1.2
  constructor
  · intro h
    have hall : (c :: s).dropWhile isDigit = [] := by
      apply Classical.byContradiction
      intro hd
      have hs := List.takeWhile_append_dropWhile (p := isDigit) (l := c :: s)
      have hlen : (bytes (c :: s)).length =
          (bytes ((c :: s).takeWhile isDigit)).length +
            (bytes ((c :: s).dropWhile isDigit)).length := by
        rw [← List.length_append, ← bytes_append, hs]
      have ht : (c :: s ++ rest).takeWhile isDigit = (c :: s).takeWhile isDigit := by
        rw [List.takeWhile_append, ite_eq_right]
        intro hl
        have := congrArg List.length hs
        rw [List.length_append, hl] at this
        exact hd (List.length_eq_zero_iff.mp (by omega))
      have := bytes_ne_nil hd
      rw [ht] at h
      omega
    have hs := List.takeWhile_append_dropWhile (p := isDigit) (l := c :: s)
    rw [hall, List.append_nil] at hs
    exact List.all_eq_true.mpr fun x hx => mem_takeWhile (l := c :: s) (by rw [hs]; simp [hx])
  · intro h
    rw [(span_of_ends (s := c :: s) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact List.all_eq_true.mp h x hx) he).1]

/-- A token that starts with a digit is a numeral or a decimal, or Eremos refuses it. -/
theorem atom_number {b i c s rest} (h : At b i (c :: s ++ rest)) (hc : isDigit c = true)
    (hs : ∀ x ∈ s, isDigit x = true ∨ x = '.' ∨ x = '/')
    (he : Ends (isSymbolChar .problem) rest) :
    Gives b (Eremos.Sexp.atom b i) (atomOf (c :: s)) rest := by
  have hf := digit_facts hc
  have h1 := beq_eq_false_iff_ne.mpr hf.2.2.1
  have h2 := beq_eq_false_iff_ne.mpr hf.2.2.2.1
  have h3 := beq_eq_false_iff_ne.mpr hf.2.2.2.2.2.1
  have h4 := beq_eq_false_iff_ne.mpr hf.2.2.2.2.1
  have h6 : isSymbolChar .problem c = true := by simp [isSymbolChar, hc]
  have hall : ∀ x ∈ c :: s, isSymbolChar .problem x = true := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h6
    · rcases hs x hx with hx | rfl | rfl
      · simp [isSymbolChar, hx]
      · decide
      · decide
  obtain ⟨hj, hr⟩ := scan_token same_symbol h hall he
  have hk := scan_eq same_digit h
  have ht := h
  rw [List.cons_append] at ht
  simp only [Eremos.Sexp.atom, ht.test same_bar, ht.test same_quote, ht.test same_colon,
    ht.test same_hash, ht.test same_digit, ht.test same_symbol, h1, h2, h3, h4, h6, hc,
    Bool.false_eq_true, ite_false, Bool.not_true]
  rw [hj] at hr
  have hdig := digits_iff (i := i) (s := s) hc he
  simp only [hj, hk.1, extract_eq h]
  split
  · exact .inl ⟨_, rfl⟩
  · split
    · rename_i hkj
      have hd := hdig.mp (by simpa using hkj)
      refine .inr ⟨_, ?_, hr⟩
      simp [atomOf, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.1, hc, hd, pure, Except.pure]
    · rename_i hkj
      have hd : ¬s.all isDigit = true := fun hd => hkj (by simpa using hdig.mpr hd)
      split
      · refine .inr ⟨_, ?_, hr⟩
        simp only [atomOf, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.1, hc, hd, ite_false,
          ite_true]
        rfl
      · exact .inl ⟨_, rfl⟩

/-- **Eremos reads each atom as Noesis does, or refuses it.** -/
theorem atom_spec {b i cs tok rest} (ht : Token .problem cs tok rest) (h : At b i cs)
    (hs : Lexicon.problem.separates tok rest = true) (hl : tok ≠ ['(']) (hr : tok ≠ [')']) :
    Gives b (Eremos.Sexp.atom b i) (atomOf tok) rest := by
  have hsep (hc : isClosed tok = false) : Ends (isSymbolChar .problem) rest := by
    apply ends_symbol
    simpa [Lexicon.separates, Lexicon.problem, hc] using hs
  cases ht with
  | lparen => contradiction
  | rparen => contradiction
  | quoted hq => exact atom_quoted h hq
  | string hb he => exact atom_string h hb he
  | binary _ hb _ =>
    refine atom_hash (s := 'b' :: _) h ?_ (hsep rfl)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · have := hb x hx
      simp only [isBit, Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | rfl <;> decide
  | hex _ hb _ =>
    refine atom_hash (s := 'x' :: _) h ?_ (hsep rfl)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · have := hb x hx
      simp only [isHexDigit, inRange, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [isSymbolChar, isSymbolStart, isLetter, inRange, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      have : 'f'.toNat ≤ 'z'.toNat := by decide
      have : 'F'.toNat ≤ 'Z'.toNat := by decide
      rcases ‹(_ ∨ _) ∨ _› with (hd | hd) | hd
      · exact .inl (.inr hd)
      · exact .inl (.inl (.inl (.inl ⟨hd.1, by omega⟩)))
      · exact .inl (.inl (.inl (.inr ⟨hd.1, by omega⟩)))
  | keyword hc hb _ =>
    refine atom_keyword (s := _ :: _) h ?_ (hsep rfl)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (isSymbolStart_facts hc).2.2.2.2.2
    · exact hb x hx
  | numeral hne hd _ =>
    obtain ⟨c, s, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hc := hd c (by simp)
    have hf := digit_facts hc
    refine atom_number h hc (fun x hx => .inl (hd x (by simp [hx]))) (hsep ?_)
    simp [isClosed, hf]
  | fraction hsp hne hd _ hd' _ =>
    rename_i sep s t _ _
    obtain ⟨c, s, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hc := hd c (by simp)
    have hf := digit_facts hc
    refine atom_number (s := s ++ sep :: t) (by simpa using h) hc ?_ (hsep (by simp [isClosed, hf]))
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl (hd x (by simp [hx]))
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr hsp
      · exact .inl (hd' x hx)
  | symbol hc hb he =>
    exact atom_symbol h hc hb he

/-! ## S-expressions -/

mutual

/-- What Eremos makes of an S-expression. -/
def ofSexp : Sexp → Eremos.Sexp
  | .atom a => atomOf a.toList
  | .expr xs => .list (ofSexps xs)

def ofSexps : List Sexp → List Eremos.Sexp
  | [] => []
  | x :: xs => ofSexp x :: ofSexps xs

end

theorem ofSexps_eq : ∀ xs, ofSexps xs = xs.map ofSexp
  | [] => rfl
  | x :: xs => by rw [ofSexps, ofSexps_eq xs, List.map_cons]

open Eremos.Sexp (next)

theorem Token.lparen_iff {cs tok rest} (h : Token .problem cs tok rest) :
    cs.head? = some '(' ↔ tok = ['('] := by
  cases h with
  | lparen => simp
  | rparen | quoted | string | binary | hex | keyword => simp
  | numeral hne hd | fraction _ hne hd =>
    obtain ⟨c, s, rfl⟩ := List.exists_cons_of_ne_nil hne
    have := digit_facts (hd c (by simp))
    simp [this]
  | symbol hc =>
    have := symbolStart_facts hc
    simp [this]

theorem Token.rparen_iff {cs tok rest} (h : Token .problem cs tok rest) :
    cs.head? = some ')' ↔ tok = [')'] := by
  cases h with
  | rparen => simp
  | lparen | quoted | string | binary | hex | keyword => simp
  | numeral hne hd | fraction _ hne hd =>
    obtain ⟨c, s, rfl⟩ := List.exists_cons_of_ne_nil hne
    have := digit_facts (hd c (by simp))
    simp [this]
  | symbol hc =>
    have := symbolStart_facts hc
    simp [this]

abbrev Items := Nat × List Eremos.Sexp
abbrev Read := Except Eremos.Sexp.Error (Option (Eremos.Sexp × Nat))

/-- What `next` does after it has read `x`, up to `j`. -/
def after (b : ByteArray) (stack : List Items) (x : Eremos.Sexp) (j : Nat) : Read :=
  match stack with
  | [] => .ok (some (x, j))
  | (start, items) :: stack => next.go b j ((start, x :: items) :: stack)

/-- At a token, `next` looks at one character. -/
theorem go_token {b i cs tok toks} (h : At b i cs) (hl : Lexes .problem cs (tok :: toks))
    (stack : List Items) : ∃ k cs' rest, At b k cs' ∧ Token .problem cs' tok rest ∧
      Lexicon.problem.separates tok rest = true ∧ Lexes .problem rest toks ∧
      next.go b i stack =
        if tok = ['('] then next.go b (k + 1) ((k, []) :: stack)
        else if tok = [')'] then
          match stack with
          | [] => .error ⟨k, "unexpected )"⟩
          | [(_, items)] => .ok (some (.list items.reverse, k + 1))
          | (_, items) :: (start, outer) :: stack =>
            next.go b (k + 1) ((start, .list items.reverse :: outer) :: stack)
        else (Eremos.Sexp.atom b k).bind fun (x, j) => after b stack x j := by
  obtain ⟨cs', hk, ⟨-, hn⟩ | ⟨tok', rest, toks', he, ht, hs, hr⟩⟩ := skip_spec hl h
  · simp at hn
  obtain ⟨rfl, rfl⟩ := List.cons.inj he
  refine ⟨_, cs', rest, hk, ht, hs, hr, ?_⟩
  obtain ⟨c, r, rfl, -, -⟩ := ht.head
  have h1 := Token.lparen_iff ht
  have h2 := Token.rparen_iff ht
  simp only [List.head?_cons, Option.some.injEq] at h1 h2
  conv => lhs; unfold next.go
  have hsize : ¬skip b i ≥ b.size := Nat.not_le.mpr (hk.size (by simp))
  simp only [hsize, ite_false, hk.test same_lparen, hk.test same_rparen, beq_iff_eq, h1, h2]
  split
  · rfl
  · split
    · rfl
    · cases Eremos.Sexp.atom b (skip b i) with
      | error => rfl
      | ok r => cases stack <;> rfl

mutual

/-- Eremos reads the S-expression that comes next, or refuses it. -/
theorem go_one {b i cs toks} : ∀ (x : Sexp) (stack : List Items), Plain x → At b i cs →
    Lexes .problem cs (tokensOf x ++ toks) →
    (∃ e, next.go b i stack = .error e) ∨ ∃ j cs', next.go b i stack = after b stack (ofSexp x) j ∧
      At b j cs' ∧ Lexes .problem cs' toks
  | .atom a, stack, hp, h, hl => by
    simp only [Plain] at hp
    have hp1 : a.toList ≠ ['('] := fun he => hp.1 (by simpa using congrArg String.ofList he)
    have hp2 : a.toList ≠ [')'] := fun he => hp.2 (by simpa using congrArg String.ofList he)
    obtain ⟨k, cs', rest, hk, ht, hs, hr, hgo⟩ := go_token h hl stack
    rw [hgo, ite_eq_right hp1, ite_eq_right hp2]
    rcases atom_spec ht hk hs hp1 hp2 with ⟨e, he⟩ | ⟨j, he, hj⟩
    · exact .inl ⟨e, by rw [he]; rfl⟩
    · exact .inr ⟨j, rest, by rw [he]; rfl, hj, hr⟩
  | .expr xs, stack, hp, h, hl => by
    simp only [Plain] at hp
    simp only [tokensOf, List.cons_append, List.append_assoc] at hl
    obtain ⟨k, cs', rest, hk, ht, -, hr, hgo⟩ := go_token h hl stack
    rw [hgo, ite_eq_left rfl]
    have hk' : At b (k + 1) rest := by
      have := ht.split.1
      rw [this] at hk
      exact At.next (c := '(') hk (by decide)
    rcases go_all xs k [] stack hp hk' hr with he | ⟨j, cs2, he, hj, hl2⟩
    · exact .inl he
    · obtain ⟨m, cs3, rest3, hm, ht3, -, hr3, hgo3⟩ :=
        go_token hj hl2 ((k, (ofSexps xs).reverse ++ []) :: stack)
      have hm' : At b (m + 1) rest3 := by
        have := ht3.split.1
        rw [this] at hm
        exact At.next (c := ')') hm (by decide)
      refine .inr ⟨m + 1, rest3, ?_, hm', hr3⟩
      rw [he, hgo3, ite_eq_right (by decide), ite_eq_left rfl]
      cases stack with
      | nil => simp [after, ofSexp]
      | cons top stack => simp [after, ofSexp]

theorem go_all {b i cs toks} : ∀ (xs : List Sexp) (start : Nat) (items : List Eremos.Sexp)
    (stack : List Items), PlainAll xs → At b i cs → Lexes .problem cs (tokensOfAll xs ++ toks) →
    (∃ e, next.go b i ((start, items) :: stack) = .error e) ∨
      ∃ j cs', next.go b i ((start, items) :: stack) =
          next.go b j ((start, (ofSexps xs).reverse ++ items) :: stack) ∧
        At b j cs' ∧ Lexes .problem cs' toks
  | [], start, items, stack, _, h, hl => .inr ⟨i, cs, by simp [ofSexps], h, hl⟩
  | x :: xs, start, items, stack, hp, h, hl => by
    simp only [PlainAll] at hp
    simp only [tokensOfAll, List.append_assoc] at hl
    rcases go_one x ((start, items) :: stack) hp.1 h hl with he | ⟨j, cs1, he, hj, hl1⟩
    · exact .inl he
    · rcases go_all xs start (ofSexp x :: items) stack hp.2 hj hl1 with he2 | ⟨k, cs2, he2, hk, hl2⟩
      · exact .inl (by rw [he]; exact he2)
      · exact .inr ⟨k, cs2, by rw [he, after, he2]; simp [ofSexps], hk, hl2⟩

end

/-- What is left of the input reads as `xs`. -/
def Rest (b : ByteArray) (i : Nat) (xs : List Sexp) : Prop :=
  ∃ cs, At b i cs ∧ Reads .problem cs xs

theorem rest_start {text : String} {xs} (h : Reads .problem text.toList xs) :
    Rest text.toUTF8 0 xs := ⟨_, at_start text, h⟩

/-- At the end, Eremos finds the end. -/
theorem next_nil {b i} (h : Rest b i []) : next b i = .ok none := by
  obtain ⟨cs, ha, -, hl⟩ := h
  obtain ⟨cs', hk, ⟨rfl, -⟩ | ⟨tok, rest, toks, he, -⟩⟩ := skip_spec hl ha
  · rw [next, next.go]
    simp only [ge_iff_le, hk.size_nil, ite_true]
    rfl
  · simp [tokensOfAll] at he

/-- **Eremos reads the right S-expressions.** If it reads one, then this is the next one of the
text, as `Noesis.Lexer` defines it, and it goes on at the right position. -/
theorem next_cons {b i x xs r} (h : Rest b i (x :: xs)) (hr : next b i = .ok r) :
    ∃ j, r = some (ofSexp x, j) ∧ Rest b j xs := by
  obtain ⟨cs, ha, hp, hl⟩ := h
  simp only [PlainAll] at hp
  rcases go_one x [] hp.1 ha hl with ⟨e, he⟩ | ⟨j, cs', he, hj, hl'⟩
  · rw [next, he] at hr; contradiction
  · rw [next, he] at hr
    exact ⟨j, (Except.ok.inj hr).symm, cs', hj, hp.2, hl'⟩

end Noesis.EremosLexer
