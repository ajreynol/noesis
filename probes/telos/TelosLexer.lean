import Noesis.Proof.Lexer
import TelosSexp

/-!
# Telos reads the right S-expressions

Telos proves what its reader of S-expressions computes (`readSexps_eq`), with a function
on the characters of the text. Here we compare that function with the grammar of `Noesis.Lexer`:
a text that has a reading there is one that Telos reads, with the same S-expressions
(`readSexps_ok`).
-/

namespace Noesis.TelosLexer

set_option autoImplicit false

open Lexer hiding readChars
open TelosSexp
open Telos (endsSymbol)

mutual

/-- An S-expression as Telos has it. It keeps the text of an atom, as Noesis does. -/
def ofSexp : Sexp → Telos.Sexp
  | .atom a => .atom a
  | .expr xs => .expr (ofSexps xs)

def ofSexps : List Sexp → List Telos.Sexp
  | [] => []
  | x :: xs => ofSexp x :: ofSexps xs

end

theorem ofSexps_eq : ∀ xs, ofSexps xs = xs.map ofSexp
  | [] => rfl
  | x :: xs => by rw [ofSexps, ofSexps_eq xs, List.map_cons]

/-! ## Characters -/

theorem whitespace_eq (c : Char) : c.isWhitespace = isWhitespace c := by
  simp [Char.isWhitespace, isWhitespace, Bool.or_assoc, Bool.beq_eq_decide_eq]

/-- Telos ends a token without quotes where Noesis asks for one to end. -/
theorem ends_eq (c : Char) : endsSymbol c = isDelimiter c := by
  simp only [endsSymbol, isDelimiter, whitespace_eq]
  cases isWhitespace c <;> cases c == '(' <;> cases c == ')' <;> cases c == ';' <;>
    cases c == '|' <;> cases c == '"' <;> rfl

theorem quoted_bar {s rest : List Char} (hs : ∀ c ∈ s, isQuotedChar c = true) :
    quoted '|' (s ++ '|' :: rest) = some (s ++ ['|'], rest) := by
  induction s with
  | nil => cases rest <;> simp [quoted]
  | cons c s ih =>
    have hc : c ≠ '|' := by
      have := hs c (by simp)
      simp only [isQuotedChar, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      exact this.1.2
    rw [List.cons_append, quoted.eq_def]
    simp [hc, ih fun d hd => hs d (by simp [hd])]

theorem quoted_string {s rest : List Char} (hs : StringBody s) (he : Ends (· == '"') rest) :
    quoted '"' (s ++ '"' :: rest) = some (s ++ ['"'], rest) := by
  induction hs with
  | nil =>
    cases rest with
    | nil => simp [quoted]
    | cons c r =>
      have : c ≠ '"' := by simpa using he c rfl
      simp [quoted, this]
  | @char c s hc _ ih =>
    have hc : c ≠ '"' := by
      simp only [isStringChar, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      exact hc.2
    rw [List.cons_append, quoted.eq_def]
    simp [hc, ih]
  | quote _ ih => simp [quoted, ih]

/-! ## Tokens -/

/-- A character of a token without quotes does not end it. -/
theorem symbolChar_inside {c : Char} (h : isSymbolChar .problem c = true) : isDelimiter c = false := by
  have h : isSymbolStart c = true ∨ isDigit c = true := by
    simpa [isSymbolChar, Lexicon.problem] using h
  rcases h with h | h
  · have := symbolStart_facts h
    simp [isDelimiter, this]
  · have := digit_facts h
    simp [isDelimiter, this]

theorem hexDigit_symbolChar {c : Char} (h : isHexDigit c = true) :
    isSymbolChar .problem c = true := by
  simp only [isHexDigit, inRange, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : 'f'.toNat ≤ 'z'.toNat := by decide
  have h2 : 'F'.toNat ≤ 'Z'.toNat := by decide
  rcases h with (h | h) | h
  · simp [isSymbolChar, h]
  · have : isLetter c = true := by
      simp only [isLetter, inRange, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact .inl ⟨h.1, by omega⟩
    simp [isSymbolChar, isSymbolStart, this]
  · have : isLetter c = true := by
      simp only [isLetter, inRange, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact .inr ⟨h.1, by omega⟩
    simp [isSymbolChar, isSymbolStart, this]

/-- A token without quotes: no character in it ends one. -/
theorem token_open {cs tok rest : List Char} (h : Token .problem cs tok rest)
    (hc : isClosed tok = false) : ∀ c ∈ tok, isDelimiter c = false := by
  have digit {c : Char} (h : isDigit c = true) : isDelimiter c = false :=
    symbolChar_inside (by simp [isSymbolChar, h])
  cases h with
  | lparen | rparen | quoted | string => simp [isClosed] at hc
  | binary _ hb =>
    intro c hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · decide
    · decide
    · have := hb c hx
      simp only [isBit, Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | rfl <;> decide
  | hex _ hb =>
    intro c hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · decide
    · decide
    · exact symbolChar_inside (hexDigit_symbolChar (hb c hx))
  | keyword h1 hb =>
    intro c hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · decide
    · exact symbolChar_inside (by simp [isSymbolChar, h1])
    · exact symbolChar_inside (hb c hx)
  | numeral _ hd => exact fun c hx => digit (hd c hx)
  | fraction hs _ hd _ hd' =>
    intro c hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact digit (hd c hx)
    · rcases hs with rfl | rfl <;> decide
    · exact digit (hd' c hx)
  | symbol h1 hb =>
    intro c hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact symbolChar_inside (by simp [isSymbolChar, h1])
    · exact symbolChar_inside (hb c hx)

variable {parents : List (List Telos.Sexp)} {items : List Telos.Sexp}

theorem read_space {c : Char} {cs : List Char} (h : isWhitespace c = true) :
    readChars parents items (c :: cs) = readChars parents items cs := by
  rw [TelosSexp.readChars.eq_def]
  simp [whitespace_eq, h]

theorem read_comment {cs : List Char} :
    readChars parents items (';' :: cs) = readChars parents items (afterLine cs) := by
  rw [TelosSexp.readChars.eq_def]
  simp [show (';').isWhitespace = false by decide]

/-- Telos ends a comment at a carriage return too. Before the line feed, it is a space of the next line. -/
theorem read_line {s : List Char} (hs : ∀ c ∈ s, c ≠ '\n') (hr : s.dropLast.all (· != '\r') = true) (cs : List Char) :
    readChars parents items (afterLine (s ++ '\n' :: cs)) = readChars parents items cs := by
  induction s with
  | nil => simp [afterLine]
  | cons c s ih =>
    have hc := hs c (by simp)
    cases s with
    | nil =>
      by_cases h : c = '\r'
      · simp [afterLine, h, read_space (c := '\n') (cs := cs) (by decide)]
      · simp [afterLine, hc, h]
    | cons d s =>
      rw [List.dropLast_cons_cons, List.all_cons, Bool.and_eq_true, bne_iff_ne] at hr
      rw [List.cons_append, afterLine]
      simp only [hc, hr.1, beq_iff_eq, Bool.or_eq_true, or_self, ite_false]
      exact ih (fun d hd => hs d (by simp [hd])) hr.2

theorem afterLine_last {s : List Char} (hs : ∀ c ∈ s, c ≠ '\n') (hr : s.dropLast.all (· != '\r') = true) :
    afterLine s = [] := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    have hc := hs c (by simp)
    cases s with
    | nil => simp [afterLine]
    | cons d s =>
      rw [List.dropLast_cons_cons, List.all_cons, Bool.and_eq_true, bne_iff_ne] at hr
      rw [afterLine]
      simp only [hc, hr.1, beq_iff_eq, Bool.or_eq_true, or_self, ite_false]
      exact ih (fun d hd => hs d (by simp [hd])) hr.2

/-- What Telos does at a token. -/
theorem read_token {cs tok rest : List Char} (h : Token .problem cs tok rest)
    (hs : Lexicon.problem.separates tok rest = true) :
    readChars parents items cs =
      if tok = ['('] then readChars (items :: parents) [] rest
      else if tok = [')'] then
        match parents with
        | [] => none
        | before :: parents => readChars parents (.expr items.reverse :: before) rest
      else readChars parents (.atom (String.ofList tok) :: items) rest := by
  -- a token with quotes
  have closed {q : Char} {s r : List Char} (hq : quoted q s = some (r, rest))
      (hc : q = '"' ∨ q = '|') : readChars parents items (q :: s) =
        readChars parents (.atom (String.ofList (q :: r)) :: items) rest := by
    rw [TelosSexp.readChars.eq_def]
    have : q.isWhitespace = false ∧ q ≠ ';' ∧ q ≠ '(' ∧ q ≠ ')' ∧ (q == '"' || q == '|') = true := by
      rcases hc with rfl | rfl <;> decide
    simp only [this, Bool.false_eq_true, ite_false, ite_true]
    split
    · rename_i hn; rw [hq] at hn; contradiction
    · rename_i hn
      rw [hq] at hn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn)
      rfl
  cases hc : isClosed tok with
  | true =>
    cases h with
    | lparen =>
      rw [TelosSexp.readChars.eq_def]
      simp [show ('(').isWhitespace = false by decide]
    | rparen =>
      rw [TelosSexp.readChars.eq_def]
      simp [show (')').isWhitespace = false by decide]
      cases parents <;> rfl
    | quoted hq => simpa using closed (quoted_bar hq) (.inr rfl)
    | string hb he => simpa using closed (quoted_string hb he) (.inl rfl)
    | binary | hex | keyword => simp [isClosed] at hc
    | numeral hne hd | fraction _ hne hd =>
      obtain ⟨c, s, rfl⟩ := List.exists_cons_of_ne_nil hne
      have := digit_facts (hd c (by simp))
      simp [isClosed, this] at hc
    | symbol h1 =>
      have := symbolStart_facts h1
      simp [isClosed, this] at hc
  | false =>
    have hin := token_open h hc
    have hrest : Ends (!isDelimiter ·) rest := by
      intro c hr
      simpa [Lexicon.separates, Lexicon.problem, hc, hr] using hs
    obtain ⟨rfl, hne⟩ := h.split
    obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hd := hin c (by simp)
    simp only [isDelimiter, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hd
    have hspan := span_of_ends (s := t) (fun x hx => by simp [hin x (by simp [hx])]) hrest
    rw [List.cons_append, TelosSexp.readChars.eq_def]
    simp only [whitespace_eq, ends_eq, hd, hspan.1, hspan.2]
    simp [hd]

/-- What Telos does with `cs`, if its next token is the first of the tokens given. -/
def Goes (parents : List (List Telos.Sexp)) (items : List Telos.Sexp) (cs : List Char) :
    List (List Char) → Prop
  | [] => readChars parents items cs = if parents.isEmpty then some items.reverse else none
  | tok :: toks => ∃ rest, Lexes .problem rest toks ∧ readChars parents items cs =
      if tok = ['('] then readChars (items :: parents) [] rest
      else if tok = [')'] then
        match parents with
        | [] => none
        | before :: parents => readChars parents (.expr items.reverse :: before) rest
      else readChars parents (.atom (String.ofList tok) :: items) rest

/-- Telos goes on to the next token of the text, or to its end. -/
theorem read_lexes {cs : List Char} {toks : List (List Char)} (h : Lexes .problem cs toks) :
    Goes parents items cs toks := by
  induction h with
  | nil => rw [Goes, TelosSexp.readChars.eq_def]
  | space hc _ ih =>
    unfold Goes at ih ⊢
    rw [read_space hc]
    exact ih
  | comment hs hr _ ih =>
    unfold Goes at ih ⊢
    rw [List.cons_append, read_comment, read_line hs (by simpa [Lexicon.isLine, Lexicon.problem] using hr)]
    exact ih
  | lastComment hs hr =>
    rw [Goes, read_comment, afterLine_last hs (by simpa [Lexicon.isLine, Lexicon.problem] using hr), TelosSexp.readChars.eq_def]
  | token ht hs hr _ => exact ⟨_, hr, read_token ht hs⟩

/-! ## S-expressions -/

mutual

/-- Telos reads the S-expression that comes next. -/
theorem read_one {cs : List Char} {toks : List (List Char)} :
    ∀ (x : Sexp) (parents : List (List Telos.Sexp)) (items : List Telos.Sexp), Plain x →
    Lexes .problem cs (tokensOf x ++ toks) → ∃ rest, Lexes .problem rest toks ∧
      readChars parents items cs = readChars parents (ofSexp x :: items) rest
  | .atom a, parents, items, hp, h => by
    simp only [Plain] at hp
    have h1 : a.toList ≠ ['('] := fun he => hp.1 (by simpa using congrArg String.ofList he)
    have h2 : a.toList ≠ [')'] := fun he => hp.2 (by simpa using congrArg String.ofList he)
    obtain ⟨rest, hr, he⟩ := read_lexes (parents := parents) (items := items) h
    exact ⟨rest, hr, by simpa [h1, h2, ofSexp] using he⟩
  | .expr xs, parents, items, hp, h => by
    simp only [Plain] at hp
    simp only [tokensOf, List.cons_append, List.append_assoc] at h
    obtain ⟨r1, h1, e1⟩ := read_lexes (parents := parents) (items := items) h
    obtain ⟨r2, h2, e2⟩ := read_all xs (items :: parents) [] hp h1
    obtain ⟨r3, h3, e3⟩ := read_lexes (parents := items :: parents)
      (items := (ofSexps xs).reverse ++ []) h2
    refine ⟨r3, h3, ?_⟩
    rw [e1, ite_eq_left rfl, e2, e3, ite_eq_right (by decide), ite_eq_left rfl]
    simp [ofSexp]

theorem read_all {cs : List Char} {toks : List (List Char)} :
    ∀ (xs : List Sexp) (parents : List (List Telos.Sexp)) (items : List Telos.Sexp), PlainAll xs →
    Lexes .problem cs (tokensOfAll xs ++ toks) → ∃ rest, Lexes .problem rest toks ∧
      readChars parents items cs = readChars parents ((ofSexps xs).reverse ++ items) rest
  | [], parents, items, _, h => ⟨cs, h, by simp [ofSexps]⟩
  | x :: xs, parents, items, hp, h => by
    simp only [PlainAll] at hp
    simp only [tokensOfAll, List.append_assoc] at h
    obtain ⟨r1, h1, e1⟩ := read_one x parents items hp.1 h
    obtain ⟨r2, h2, e2⟩ := read_all xs parents (ofSexp x :: items) hp.2 h1
    exact ⟨r2, h2, by rw [e1, e2]; simp [ofSexps]⟩

end

/-- **Telos reads the right S-expressions.** It reads every text that has a reading in
`Noesis.Lexer`, and as the same S-expressions. -/
theorem readSexps_ok {text : String} {xs : List Sexp} (h : Reads .problem text.toList xs) :
    Telos.readSexps text = .ok (ofSexps xs) := by
  have hr : (Telos.readSexps text).toOption = some (ofSexps xs) := by
    obtain ⟨hp, hl⟩ := h
    obtain ⟨rest, h1, e1⟩ := read_all (toks := []) xs [] [] hp (by simpa using hl)
    rw [readSexps_eq, e1, read_lexes (parents := []) h1]
    simp
  cases h : Telos.readSexps text with
  | error => simp [h, Except.toOption] at hr
  | ok ys => simpa [h, Except.toOption] using hr

end Noesis.TelosLexer
