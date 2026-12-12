import Noesis.Sexp

/-!
# From characters to s-expressions

The lexical grammar of Eunoia, as ethos `e13c7a42` reads it (`src/lexer.cpp`),
and a reader proved to return exactly the s-expressions the grammar allows.

**A token is kept as written.** Which symbol or literal it is, `|x|` or `x`,
`5` or `-5`, is a question for each language's reading of atoms. The grammar
says only where one token ends and the next begins.

**A token is as long as it can be**, and nothing has to separate two tokens.
`#b012` is the binary literal `#b01` and then the numeral `2`, and `a"b"` is the
symbol `a` and then the string `"b"`. Whitespace and comments separate tokens
that would otherwise run together.

**One difference between files.** `:` continues a symbol in a signature, so
that `eo::add` is one token there. In a proof it does not, so a proof cannot
write an `eo::` name. `Lexicon` says which.

**SMT-LIB's grammar is close to this one and not equal to it.** SMT-LIB has no
rationals, so in a problem file `1/2` is not a token. It does not allow a numeral
with a leading zero, such as `007`. Ethos reads problem files with this grammar,
in a proof's lexicon, and so does noesis for now. Neither definition gives such
atoms a meaning.
-/

namespace Noesis.Lexer

/-! ## Characters -/

/-- `c` is between `lo` and `hi`, inclusive. -/
def inRange (c lo hi : Char) : Bool := lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat

def isLetter (c : Char) : Bool := inRange c 'a' 'z' || inRange c 'A' 'Z'
def isDigit (c : Char) : Bool := inRange c '0' '9'
def isHexDigit (c : Char) : Bool := isDigit c || inRange c 'a' 'f' || inRange c 'A' 'F'
def isBit (c : Char) : Bool := c == '0' || c == '1'

/-- The characters other than letters that may begin a symbol. -/
def extraSymbolChars : List Char :=
  ['+', '-', '/', '*', '=', '%', '?', '!', '.', '$', '_', '~', '&', '^', '<', '>', '@']

def isSymbolStart (c : Char) : Bool := isLetter c || extraSymbolChars.contains c

/-- Which kind of file is being read. -/
structure Lexicon where
  /-- Whether `:` may continue a symbol, as in `eo::add`. -/
  colonInSymbols : Bool

/-- A signature: `eo::add` is one symbol. -/
def Lexicon.signature : Lexicon := ⟨true⟩

/-- A proof, or a problem file. -/
def Lexicon.proof : Lexicon := ⟨false⟩

def isSymbolChar (L : Lexicon) (c : Char) : Bool :=
  isSymbolStart c || isDigit c || (L.colonInSymbols && c == ':')

def isWhitespace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- Whitespace, and every character from the space on except `DEL`. -/
def isPrintable (c : Char) : Bool := isWhitespace c || (32 ≤ c.toNat && c.toNat != 127)

/-- What a quoted symbol may hold: printable, but neither a bar nor a backslash. -/
def isQuotedChar (c : Char) : Bool := isPrintable c && c != '|' && c != '\\'

/-- What a string literal may hold, besides a doubled quote. -/
def isStringChar (c : Char) : Bool := isPrintable c && c != '"'

/-! ## The grammar -/

/-- The next character, if there is one, does not satisfy `p`: it cannot continue a token. -/
def Ends (p : Char → Bool) (rest : List Char) : Prop :=
  ∀ c, rest.head? = some c → p c = false

/-- The characters between a string literal's quotes, with `""` for a quote. -/
inductive StringBody : List Char → Prop
  | nil : StringBody []
  | char : isStringChar c = true → StringBody s → StringBody (c :: s)
  | quote : StringBody s → StringBody ('"' :: '"' :: s)

/--
`Token L cs tok rest`: the characters `cs` are the token `tok`, as written, and
then `rest`, which does not continue it.
-/
inductive Token (L : Lexicon) : List Char → List Char → List Char → Prop
  | lparen : Token L ('(' :: rest) ['('] rest
  | rparen : Token L (')' :: rest) [')'] rest
  /-- `|a b|` -/
  | quoted : (∀ c ∈ s, isQuotedChar c = true) →
      Token L ('|' :: s ++ '|' :: rest) ('|' :: s ++ ['|']) rest
  /-- `"a ""b"""` -/
  | string : StringBody s → Ends (· == '"') rest →
      Token L ('"' :: s ++ '"' :: rest) ('"' :: s ++ ['"']) rest
  /-- `#b0101` -/
  | binary : s ≠ [] → (∀ c ∈ s, isBit c = true) → Ends isBit rest →
      Token L ('#' :: 'b' :: s ++ rest) ('#' :: 'b' :: s) rest
  /-- `#xFF` -/
  | hex : s ≠ [] → (∀ c ∈ s, isHexDigit c = true) → Ends isHexDigit rest →
      Token L ('#' :: 'x' :: s ++ rest) ('#' :: 'x' :: s) rest
  /-- `:right-assoc-nil` -/
  | keyword : isSymbolStart c = true → (∀ x ∈ s, isSymbolChar L x = true) →
      Ends (isSymbolChar L) rest → Token L (':' :: c :: s ++ rest) (':' :: c :: s) rest
  /-- `42`, not followed by a digit, `.` or `/` -/
  | numeral : s ≠ [] → (∀ c ∈ s, isDigit c = true) →
      Ends (fun c => isDigit c || c == '.' || c == '/') rest → Token L (s ++ rest) s rest
  /-- `0.5` and `1/2` -/
  | fraction : (sep = '.' ∨ sep = '/') → s ≠ [] → (∀ c ∈ s, isDigit c = true) →
      t ≠ [] → (∀ c ∈ t, isDigit c = true) → Ends isDigit rest →
      Token L (s ++ sep :: t ++ rest) (s ++ sep :: t) rest
  /-- `or`, `@p0`, `-5`, `eo::add` in a signature -/
  | symbol : isSymbolStart c = true → (∀ x ∈ s, isSymbolChar L x = true) →
      Ends (isSymbolChar L) rest → Token L (c :: s ++ rest) (c :: s) rest

/--
`Lexes L cs toks`: the characters `cs` are the tokens `toks`, in order, with
whitespace and comments between them. A comment runs from `;` to the end of the
line.
-/
inductive Lexes (L : Lexicon) : List Char → List (List Char) → Prop
  | nil : Lexes L [] []
  | space : isWhitespace c = true → Lexes L cs toks → Lexes L (c :: cs) toks
  | comment : (∀ c ∈ s, c ≠ '\n') → Lexes L cs toks → Lexes L (';' :: s ++ '\n' :: cs) toks
  | lastComment : (∀ c ∈ s, c ≠ '\n') → Lexes L (';' :: s) []
  | token : Token L cs tok rest → Lexes L rest toks → Lexes L cs (tok :: toks)

mutual

/-- The tokens of an s-expression, as written. -/
def tokensOf : Sexp → List (List Char)
  | .atom a => [a.toList]
  | .expr xs => ['('] :: tokensOfAll xs ++ [[')']]

/-- The tokens of a list of s-expressions, in order. -/
def tokensOfAll : List Sexp → List (List Char)
  | [] => []
  | x :: xs => tokensOf x ++ tokensOfAll xs

end

mutual

/-- No atom is a parenthesis, which would make it a bracket. -/
def Plain : Sexp → Prop
  | .atom a => a ≠ "(" ∧ a ≠ ")"
  | .expr xs => PlainAll xs

def PlainAll : List Sexp → Prop
  | [] => True
  | x :: xs => Plain x ∧ PlainAll xs

end

/--
The grammar of a file: `cs` reads as the s-expressions `xs` when its tokens are
theirs, in order.
-/
def Reads (L : Lexicon) (cs : List Char) (xs : List Sexp) : Prop :=
  PlainAll xs ∧ Lexes L cs (tokensOfAll xs)

/-! ## The reader -/

/-- A string literal's body, and what follows its closing quote. -/
def stringBody : List Char → Option (List Char × List Char)
  | '"' :: '"' :: cs => do
    let (s, rest) ← stringBody cs
    some ('"' :: '"' :: s, rest)
  | '"' :: cs => some ([], cs)
  | c :: cs =>
    if isStringChar c then do
      let (s, rest) ← stringBody cs
      some (c :: s, rest)
    else none
  | [] => none

/-- A numeral or a fraction, if `cs` begins with a digit. -/
def numberToken (cs : List Char) : Option (List Char × List Char) :=
  let s := cs.takeWhile isDigit
  match cs.dropWhile isDigit with
  | sep :: after =>
    if sep = '.' ∨ sep = '/' then
      let t := after.takeWhile isDigit
      if t = [] then none else some (s ++ sep :: t, after.dropWhile isDigit)
    else some (s, sep :: after)
  | [] => some (s, [])

/-- The token `cs` begins with, and what follows it. -/
def nextToken (L : Lexicon) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c = '(' then some (['('], cs)
    else if c = ')' then some ([')'], cs)
    else if c = '|' then
      match cs.dropWhile (· != '|') with
      | '|' :: rest =>
        let s := cs.takeWhile (· != '|')
        if s.all isQuotedChar then some ('|' :: s ++ ['|'], rest) else none
      | _ => none
    else if c = '"' then do
      let (s, rest) ← stringBody cs
      some ('"' :: s ++ ['"'], rest)
    else if c = '#' then
      match cs with
      | 'b' :: ds =>
        let s := ds.takeWhile isBit
        if s = [] then none else some ('#' :: 'b' :: s, ds.dropWhile isBit)
      | 'x' :: ds =>
        let s := ds.takeWhile isHexDigit
        if s = [] then none else some ('#' :: 'x' :: s, ds.dropWhile isHexDigit)
      | _ => none
    else if c = ':' then
      match cs with
      | d :: ds =>
        if isSymbolStart d then
          some (':' :: d :: ds.takeWhile (isSymbolChar L), ds.dropWhile (isSymbolChar L))
        else none
      | [] => none
    else if isDigit c then numberToken (c :: cs)
    else if isSymbolStart c then
      some (c :: cs.takeWhile (isSymbolChar L), cs.dropWhile (isSymbolChar L))
    else none

/-- What follows the end of the line. -/
def skipComment : List Char → List Char
  | [] => []
  | '\n' :: cs => cs
  | _ :: cs => skipComment cs

/-! ## Lemmas about lists and characters -/

theorem mem_takeWhile {p : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | y :: l, x, h => by
    by_cases hy : p y = true
    · simp only [List.takeWhile, hy, List.mem_cons] at h
      rcases h with rfl | h
      · exact hy
      · exact mem_takeWhile h
    · simp [List.takeWhile, hy] at h

theorem ends_dropWhile (p : Char → Bool) : ∀ l : List Char, Ends p (l.dropWhile p)
  | [] => by intro c h; simp at h
  | y :: l => by
    by_cases hy : p y = true
    · simp only [List.dropWhile, hy]; exact ends_dropWhile p l
    · intro c h
      simp only [List.dropWhile, hy, List.head?_cons, Option.some.injEq] at h
      subst h; simpa using hy

theorem span_of_ends {p : Char → Bool} {s r : List Char} (hs : ∀ c ∈ s, p c = true)
    (hr : Ends p r) : (s ++ r).takeWhile p = s ∧ (s ++ r).dropWhile p = r := by
  rw [List.takeWhile_append_of_pos hs, List.dropWhile_append_of_pos hs]
  cases r with
  | nil => simp
  | cons c r =>
    have := hr c rfl
    simp [List.takeWhile, List.dropWhile, this]

/-- A digit begins no other kind of token, and is not whitespace or a comment. -/
theorem digit_facts {c : Char} (h : isDigit c = true) :
    c ≠ '(' ∧ c ≠ ')' ∧ c ≠ '|' ∧ c ≠ '"' ∧ c ≠ '#' ∧ c ≠ ':' ∧ c ≠ ';' ∧
    isWhitespace c = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (rintro rfl; revert h; decide)
  cases hw : isWhitespace c
  · rfl
  · simp only [isWhitespace, Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with ((rfl | rfl) | rfl) | rfl <;> revert h <;> decide

/-- A symbol's first character begins no other kind of token. -/
theorem symbolStart_facts {c : Char} (h : isSymbolStart c = true) :
    c ≠ '(' ∧ c ≠ ')' ∧ c ≠ '|' ∧ c ≠ '"' ∧ c ≠ '#' ∧ c ≠ ':' ∧ c ≠ ';' ∧
    isWhitespace c = false ∧ isDigit c = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (rintro rfl; revert h; decide)
  · cases hw : isWhitespace c
    · rfl
    · simp only [isWhitespace, Bool.or_eq_true, beq_iff_eq] at hw
      rcases hw with ((rfl | rfl) | rfl) | rfl <;> revert h <;> decide
  · cases hd : isDigit c
    · rfl
    · exfalso
      simp only [isSymbolStart, isLetter, extraSymbolChars, Bool.or_eq_true, List.contains,
        List.elem_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [isDigit, inRange, Bool.and_eq_true, decide_eq_true_eq] at hd
      rcases h with (h | h) | h
      · simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h
        have : 'a'.toNat = 97 := rfl
        have : 'z'.toNat = 122 := rfl
        have : '0'.toNat = 48 := rfl
        have : '9'.toNat = 57 := rfl
        omega
      · simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h
        have : 'A'.toNat = 65 := rfl
        have : 'Z'.toNat = 90 := rfl
        have : '0'.toNat = 48 := rfl
        have : '9'.toNat = 57 := rfl
        omega
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl <;> revert hd <;> decide

/-! ## Each token, read -/

theorem stringBody_sound {cs s rest : List Char} (h : stringBody cs = some (s, rest)) :
    StringBody s ∧ cs = s ++ '"' :: rest ∧ Ends (· == '"') rest := by
  fun_induction stringBody cs generalizing s rest with
  | case1 cs ih =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨s', rest'⟩, h1, h2⟩ := h
    obtain ⟨hb, rfl, he⟩ := ih h1
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨.quote hb, rfl, he⟩
  | case2 cs hcs =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.nil, rfl, ?_⟩
    intro d hd
    cases cs with
    | nil => simp at hd
    | cons e es =>
      simp only [List.head?_cons, Option.some.injEq] at hd
      subst hd
      have : e ≠ '"' := fun he => hcs es (by rw [he])
      simpa using this
  | case3 c cs hc1 hc2 hsc ih =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨s', rest'⟩, h1, h2⟩ := h
    obtain ⟨hb, rfl, he⟩ := ih h1
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨.char hsc hb, rfl, he⟩
  | case4 c cs hc1 hc2 hsc => simp at h
  | case5 => simp at h

theorem stringBody_complete {rest : List Char} (he : Ends (· == '"') rest) :
    ∀ {s : List Char}, StringBody s → stringBody (s ++ '"' :: rest) = some (s, rest)
  | _, .nil => by
    cases rest with
    | nil => simp [stringBody]
    | cons d ds =>
      have hd : d ≠ '"' := by simpa using he d rfl
      simp [stringBody, hd]
  | _, .char (c := c) (s := s) hc hb => by
    have hq : c ≠ '"' := by intro h; subst h; simp [isStringChar] at hc
    have ih := stringBody_complete he hb
    cases c <;> simp_all [stringBody]
  | _, .quote hb => by
    have ih := stringBody_complete he hb
    simp [stringBody, ih]

theorem takeWhile_ne_nil {p : Char → Bool} {c : Char} {cs : List Char} (h : p c = true) :
    (c :: cs).takeWhile p ≠ [] := by
  simp [List.takeWhile, h]

theorem numberToken_sound {L : Lexicon} {c : Char} {cs tok rest : List Char}
    (hc : isDigit c = true) (h : numberToken (c :: cs) = some (tok, rest)) :
    Token L (c :: cs) tok rest := by
  have hsplit := (List.takeWhile_append_dropWhile (p := isDigit) (l := c :: cs)).symm
  have hne := takeWhile_ne_nil (cs := cs) hc
  have hall : ∀ x ∈ (c :: cs).takeWhile isDigit, isDigit x = true := fun _ hx => mem_takeWhile hx
  have hend := ends_dropWhile isDigit (c :: cs)
  simp only [numberToken] at h
  generalize List.takeWhile isDigit (c :: cs) = s at *
  split at h
  next sep after hdrop =>
    rw [hdrop] at hsplit hend
    have hsep : isDigit sep = false := hend sep rfl
    split at h
    next hdot =>
      have hafter := (List.takeWhile_append_dropWhile (p := isDigit) (l := after)).symm
      have htall : ∀ x ∈ after.takeWhile isDigit, isDigit x = true := fun _ hx => mem_takeWhile hx
      have hrend := ends_dropWhile isDigit after
      generalize List.takeWhile isDigit after = t at *
      generalize List.dropWhile isDigit after = r at *
      split at h
      next => simp at h
      next htne =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hsplit, hafter]
        have := Token.fraction (L := L) (rest := r) hdot hne hall htne htall hrend
        simpa [List.append_assoc] using this
    next hdot =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hsplit]
      refine .numeral hne hall ?_
      intro d hd
      simp only [List.head?_cons, Option.some.injEq] at hd
      subst hd
      simp only [hsep, Bool.false_or, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact not_or.mp hdot
  next hdrop =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hdrop] at hsplit
    rw [hsplit]
    exact .numeral hne hall (by intro d hd; simp at hd)

theorem nextToken_sound {L : Lexicon} {cs tok rest : List Char}
    (h : nextToken L cs = some (tok, rest)) : Token L cs tok rest := by
  cases cs with
  | nil => simp [nextToken] at h
  | cons c cs =>
    simp only [nextToken] at h
    split at h
    next h1 =>
      subst h1; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact .lparen
    split at h
    next h2 =>
      subst h2; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact .rparen
    split at h
    next h3 =>
      subst h3
      have hsplit := (List.takeWhile_append_dropWhile (p := (· != '|')) (l := cs)).symm
      generalize List.takeWhile (· != '|') cs = s at *
      split at h
      next rest' hdrop =>
        split at h
        next hall =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [hdrop] at hsplit
          rw [hsplit]
          exact .quoted (fun x hx => List.all_eq_true.mp hall x hx)
        next => simp at h
      next => simp at h
    split at h
    next h4 =>
      subst h4
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨s, rest'⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨hb, rfl, he⟩ := stringBody_sound h1
      exact .string hb he
    split at h
    next h5 =>
      subst h5
      split at h
      next ds =>
        have hsplit := (List.takeWhile_append_dropWhile (p := isBit) (l := ds)).symm
        have hall : ∀ x ∈ ds.takeWhile isBit, isBit x = true := fun _ hx => mem_takeWhile hx
        have hend := ends_dropWhile isBit ds
        generalize List.takeWhile isBit ds = s at *
        generalize List.dropWhile isBit ds = r at *
        split at h
        next => simp at h
        next hne =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [hsplit]
          exact .binary hne hall hend
      next ds =>
        have hsplit := (List.takeWhile_append_dropWhile (p := isHexDigit) (l := ds)).symm
        have hall : ∀ x ∈ ds.takeWhile isHexDigit, isHexDigit x = true :=
          fun _ hx => mem_takeWhile hx
        have hend := ends_dropWhile isHexDigit ds
        generalize List.takeWhile isHexDigit ds = s at *
        generalize List.dropWhile isHexDigit ds = r at *
        split at h
        next => simp at h
        next hne =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [hsplit]
          exact .hex hne hall hend
      next => simp at h
    split at h
    next h6 =>
      subst h6
      split at h
      next d ds =>
        split at h
        next hd =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hsplit := (List.takeWhile_append_dropWhile (p := isSymbolChar L) (l := ds)).symm
          have hall : ∀ x ∈ ds.takeWhile (isSymbolChar L), isSymbolChar L x = true :=
            fun _ hx => mem_takeWhile hx
          have hend := ends_dropWhile (isSymbolChar L) ds
          generalize List.takeWhile (isSymbolChar L) ds = s at *
          generalize List.dropWhile (isSymbolChar L) ds = r at *
          rw [hsplit]
          exact .keyword hd hall hend
        next => simp at h
      next => simp at h
    split at h
    next h7 => exact numberToken_sound h7 h
    split at h
    next h8 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hsplit := (List.takeWhile_append_dropWhile (p := isSymbolChar L) (l := cs)).symm
      have hall : ∀ x ∈ cs.takeWhile (isSymbolChar L), isSymbolChar L x = true :=
        fun _ hx => mem_takeWhile hx
      have hend := ends_dropWhile (isSymbolChar L) cs
      generalize List.takeWhile (isSymbolChar L) cs = s at *
      generalize List.dropWhile (isSymbolChar L) cs = r at *
      rw [hsplit]
      exact .symbol h8 hall hend
    next => simp at h

theorem nextToken_complete {L : Lexicon} {cs tok rest : List Char}
    (h : Token L cs tok rest) : nextToken L cs = some (tok, rest) := by
  cases h with
  | lparen => simp [nextToken]
  | rparen => simp [nextToken]
  | quoted hs =>
    rename_i s
    have hs' : ∀ c ∈ s, (c != '|') = true := by
      intro c hc
      have := hs c hc
      simp only [isQuotedChar, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      simpa using this.1.2
    obtain ⟨ht, hd⟩ := span_of_ends (r := '|' :: rest) hs' (by intro c hc; simp at hc; simp [← hc])
    simp [nextToken, ht, hd, List.all_eq_true.mpr hs]
  | string hb he =>
    simp [nextToken, stringBody_complete he hb]
  | binary hne hs he =>
    obtain ⟨ht, hd⟩ := span_of_ends hs he
    simp [nextToken, ht, hd, hne]
  | hex hne hs he =>
    obtain ⟨ht, hd⟩ := span_of_ends hs he
    simp [nextToken, ht, hd, hne]
  | keyword hc hs he =>
    obtain ⟨ht, hd⟩ := span_of_ends hs he
    simp [nextToken, ht, hd, hc]
  | numeral hne hs he =>
    obtain ⟨c, s', rfl⟩ : ∃ c s', tok = c :: s' := by
      cases tok with
      | nil => exact absurd rfl hne
      | cons c s' => exact ⟨c, s', rfl⟩
    have hc := hs c (by simp)
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := digit_facts hc
    have hd : Ends isDigit rest := by
      intro d hd
      have := he d hd
      simp only [Bool.or_eq_false_iff] at this
      exact this.1.1
    obtain ⟨ht, hdr⟩ := span_of_ends hs hd
    simp only [List.cons_append] at ht hdr
    simp only [nextToken, h1, h2, h3, h4, h5, h6, hc, ite_false, ite_true, numberToken,
      List.cons_append, ht, hdr]
    cases rest with
    | nil => rfl
    | cons d ds =>
      have := he d rfl
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at this
      simp [this.1.2, this.2]
  | fraction hsep hne hs htne ht he =>
    rename_i sep s t
    obtain ⟨c, s', rfl⟩ : ∃ c s', s = c :: s' := by
      cases s with
      | nil => exact absurd rfl hne
      | cons c s' => exact ⟨c, s', rfl⟩
    have hc := hs c (by simp)
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := digit_facts hc
    have hsepd : isDigit sep = false := by rcases hsep with rfl | rfl <;> rfl
    obtain ⟨ht1, hd1⟩ := span_of_ends (r := sep :: (t ++ rest)) hs
      (by intro d hd; simp at hd; simp [← hd, hsepd])
    obtain ⟨ht2, hd2⟩ := span_of_ends ht he
    simp only [List.cons_append, List.append_assoc] at ht1 hd1 ⊢
    simp only [nextToken, h1, h2, h3, h4, h5, h6, hc, ite_false, ite_true, numberToken,
      List.cons_append] at ht1 hd1 ⊢
    rw [ht1, hd1]
    simp [hsep, ht2, hd2, htne]
  | symbol hc hs he =>
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -, hd⟩ := symbolStart_facts hc
    obtain ⟨ht, hdr⟩ := span_of_ends hs he
    simp [nextToken, h1, h2, h3, h4, h5, h6, hd, hc, ht, hdr]

/-! ## Tokens, read -/

theorem Token.split {L : Lexicon} {cs tok rest : List Char} (h : Token L cs tok rest) :
    cs = tok ++ rest ∧ tok ≠ [] := by
  cases h <;> simp_all

theorem skipComment_length_le : ∀ cs : List Char, (skipComment cs).length ≤ cs.length
  | [] => by simp [skipComment]
  | '\n' :: cs => by simp [skipComment]
  | c :: cs => by
    by_cases hc : c = '\n'
    · subst hc; simp [skipComment]
    · simp only [skipComment]
      have := skipComment_length_le cs
      simp; omega

/-- The tokens of `cs`, skipping whitespace and comments. -/
def tokenize (L : Lexicon) : List Char → Option (List (List Char))
  | [] => some []
  | c :: cs =>
    if isWhitespace c then tokenize L cs
    else if c = ';' then tokenize L (skipComment cs)
    else
      match _h : nextToken L (c :: cs) with
      | some (tok, rest) => (tok :: ·) <$> tokenize L rest
      | none => none
termination_by cs => cs.length
decreasing_by
  · simp
  · have := skipComment_length_le cs; simp; omega
  · obtain ⟨hsplit, hne⟩ := (nextToken_sound _h).split
    have := congrArg List.length hsplit
    simp only [List.length_append] at this
    have : tok.length ≠ 0 := by simpa using hne
    omega

theorem skipComment_spec : ∀ cs : List Char,
    (∃ s, (∀ c ∈ s, c ≠ '\n') ∧ cs = s ++ '\n' :: skipComment cs) ∨
    ((∀ c ∈ cs, c ≠ '\n') ∧ skipComment cs = [])
  | [] => .inr ⟨by simp, rfl⟩
  | c :: cs => by
    by_cases hc : c = '\n'
    · subst hc; exact .inl ⟨[], by simp, by simp [skipComment]⟩
    · have hsk : skipComment (c :: cs) = skipComment cs := by simp [skipComment]
      rw [hsk]
      rcases skipComment_spec cs with ⟨s, hs, he⟩ | ⟨hs, he⟩
      · refine .inl ⟨c :: s, ?_, by simp [← he]⟩
        intro d hd; simp at hd; rcases hd with rfl | hd; exact hc; exact hs d hd
      · refine .inr ⟨?_, he⟩
        intro d hd; simp at hd; rcases hd with rfl | hd; exact hc; exact hs d hd

theorem skipComment_line {s : List Char} (hs : ∀ c ∈ s, c ≠ '\n') (cs : List Char) :
    skipComment (s ++ '\n' :: cs) = cs := by
  induction s with
  | nil => simp [skipComment]
  | cons c s ih =>
    have hc : c ≠ '\n' := hs c (by simp)
    simp only [List.cons_append, skipComment]
    exact ih (fun d hd => hs d (by simp [hd]))

theorem skipComment_last {s : List Char} (hs : ∀ c ∈ s, c ≠ '\n') : skipComment s = [] := by
  induction s with
  | nil => simp [skipComment]
  | cons c s ih =>
    have hc : c ≠ '\n' := hs c (by simp)
    simp only [skipComment]
    exact ih (fun d hd => hs d (by simp [hd]))


theorem tokenize_sound {L : Lexicon} {cs : List Char} {toks : List (List Char)}
    (h : tokenize L cs = some toks) : Lexes L cs toks := by
  fun_induction tokenize L cs generalizing toks with
  | case1 => simp at h; subst h; exact .nil
  | case2 c cs hw ih => exact .space hw (ih h)
  | case3 cs hw ih =>
    rcases skipComment_spec cs with ⟨s, hs, he⟩ | ⟨hs, he⟩
    · rw [he]; exact .comment hs (ih h)
    · rw [he, tokenize.eq_def] at h; simp at h; subst h; exact .lastComment hs
  | case4 c cs hw hsc tok rest hn ih =>
    simp only [Option.map_eq_some_iff, Functor.map] at h
    obtain ⟨toks', h1, rfl⟩ := h
    exact .token (nextToken_sound hn) (ih h1)
  | case5 c cs hw hsc hn => simp at h

/-- No token begins with whitespace or `;`. -/
theorem Token.head {L : Lexicon} {cs tok rest : List Char} (h : Token L cs tok rest) :
    ∃ c cs', cs = c :: cs' ∧ isWhitespace c = false ∧ c ≠ ';' := by
  cases h with
  | lparen | rparen | quoted | string | binary | hex | keyword =>
    exact ⟨_, _, rfl, by decide, by decide⟩
  | numeral hne hs _ | fraction _ hne hs =>
    obtain ⟨c, s, rfl⟩ := List.exists_cons_of_ne_nil hne
    have := digit_facts (hs c (by simp))
    exact ⟨c, _, List.cons_append .., this.2.2.2.2.2.2.2, this.2.2.2.2.2.2.1⟩
  | symbol hc =>
    have := symbolStart_facts hc
    exact ⟨_, _, rfl, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.1⟩


theorem tokenize_complete {L : Lexicon} {cs : List Char} {toks : List (List Char)}
    (h : Lexes L cs toks) : tokenize L cs = some toks := by
  induction h with
  | nil => simp [tokenize]
  | space hw _ ih => rw [tokenize.eq_def]; simp [hw, ih]
  | comment hs _ ih =>
    rw [tokenize.eq_def]
    simp [isWhitespace, skipComment_line hs, ih]
  | lastComment hs =>
    rw [tokenize.eq_def]
    simp [isWhitespace, skipComment_last hs, tokenize.eq_def]
  | token ht _ ih =>
    obtain ⟨c, cs', rfl, hw, hsc⟩ := ht.head
    rw [tokenize.eq_def]
    simp only [hw, hsc, Bool.false_eq_true, ite_false]
    split
    · rename_i h
      rw [nextToken_complete ht] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [ih]
    · rename_i h
      rw [nextToken_complete ht] at h
      simp at h

/-! ## Brackets -/

/--
The s-expressions the tokens `toks` write. `cur` holds the ones read so far at
this depth, last first, and `stack` those of each enclosing depth.
-/
def build : List (List Char) → List (List Sexp) → List Sexp → Option (List Sexp)
  | [], [], cur => some cur.reverse
  | [], _ :: _, _ => none
  | tok :: toks, stack, cur =>
    if tok = ['('] then build toks (cur :: stack) []
    else if tok = [')'] then
      match stack with
      | [] => none
      | top :: stack => build toks stack (.expr cur.reverse :: top)
    else build toks stack (.atom (String.ofList tok) :: cur)

/-- The tokens already read, when `build` holds `stack` and `cur`. -/
def written : List (List Sexp) → List Sexp → List (List Char)
  | [], cur => tokensOfAll cur.reverse
  | top :: stack, cur => written stack top ++ ['('] :: tokensOfAll cur.reverse

theorem tokensOfAll_append : ∀ xs ys : List Sexp,
    tokensOfAll (xs ++ ys) = tokensOfAll xs ++ tokensOfAll ys
  | [], ys => by simp [tokensOfAll]
  | x :: xs, ys => by simp [tokensOfAll, tokensOfAll_append xs ys]

theorem written_cons (stack : List (List Sexp)) (x : Sexp) (cur : List Sexp) :
    written stack (x :: cur) = written stack cur ++ tokensOf x := by
  cases stack <;> simp [written, tokensOfAll_append, tokensOfAll]

theorem plainAll_iff : ∀ xs : List Sexp, PlainAll xs ↔ ∀ x ∈ xs, Plain x
  | [] => by simp [PlainAll]
  | x :: xs => by simp [PlainAll, plainAll_iff xs]

theorem build_sound : ∀ {toks : List (List Char)} {stack : List (List Sexp)}
    {cur xs : List Sexp}, build toks stack cur = some xs →
    (∀ f ∈ stack, ∀ x ∈ f, Plain x) → (∀ x ∈ cur, Plain x) →
    (∀ x ∈ xs, Plain x) ∧ tokensOfAll xs = written stack cur ++ toks
  | [], [], cur, xs, h, _, hc => by
    simp only [build, Option.some.injEq] at h
    subst h
    exact ⟨by simpa using hc, by simp [written]⟩
  | [], _ :: _, _, _, h, _, _ => by simp [build] at h
  | tok :: toks, stack, cur, xs, h, hs, hc => by
    simp only [build] at h
    split at h
    next hl =>
      subst hl
      have ih := build_sound h (by
        intro f hf; simp at hf; rcases hf with rfl | hf; exact hc; exact hs f hf) (by simp)
      refine ⟨ih.1, ?_⟩
      rw [ih.2]; simp [written, tokensOfAll]
    next hl =>
      split at h
      next hr =>
        subst hr
        split at h
        next => simp at h
        next top stack =>
          have ih := build_sound h (fun f hf => hs f (by simp [hf])) (by
            intro x hx; simp at hx
            rcases hx with rfl | hx
            · simp only [Plain]; rw [plainAll_iff]; simpa using hc
            · exact hs top (by simp) x hx)
          refine ⟨ih.1, ?_⟩
          rw [ih.2, written_cons]
          simp [written, tokensOf]
      next hr =>
        have ih := build_sound h hs (by
          intro x hx; simp at hx
          rcases hx with rfl | hx
          · simp only [Plain]
            constructor
            · intro he; apply hl; have := congrArg String.toList he; simpa using this
            · intro he; apply hr; have := congrArg String.toList he; simpa using this
          · exact hc x hx)
        refine ⟨ih.1, ?_⟩
        rw [ih.2, written_cons]
        simp [tokensOf]

mutual

theorem build_one (stack : List (List Sexp)) (cur : List Sexp) (toks : List (List Char)) :
    ∀ x : Sexp, Plain x → build (tokensOf x ++ toks) stack cur = build toks stack (x :: cur)
  | .atom a, h => by
    simp only [Plain] at h
    have h1 : a.toList ≠ ['('] := by
      intro he; apply h.1; have := congrArg String.ofList he; simpa using this
    have h2 : a.toList ≠ [')'] := by
      intro he; apply h.2; have := congrArg String.ofList he; simpa using this
    simp [tokensOf, build, h1, h2]
  | .expr xs, h => by
    simp only [Plain] at h
    have := build_all (cur :: stack) [] ([')'] :: toks) xs h
    simp [tokensOf, build, this]

theorem build_all (stack : List (List Sexp)) (cur : List Sexp) (toks : List (List Char)) :
    ∀ xs : List Sexp, PlainAll xs →
      build (tokensOfAll xs ++ toks) stack cur = build toks stack (xs.reverse ++ cur)
  | [], _ => by simp [tokensOfAll]
  | x :: xs, h => by
    simp only [PlainAll] at h
    simp only [tokensOfAll, List.append_assoc]
    rw [build_one stack cur _ x h.1, build_all stack (x :: cur) toks xs h.2]
    simp

end

theorem build_complete {xs : List Sexp} (h : PlainAll xs) :
    build (tokensOfAll xs) [] [] = some xs := by
  have := build_all [] [] [] xs h
  simp only [List.append_nil] at this
  rw [this]; simp [build]

/-! ## The reader and its theorem -/

/-- The s-expressions the characters `cs` write, if they write any. -/
def readChars (L : Lexicon) (cs : List Char) : Option (List Sexp) := do
  let toks ← tokenize L cs
  build toks [] []

/-- The s-expressions a file's text writes, if it writes any. -/
def readText (L : Lexicon) (text : String) : Option (List Sexp) := readChars L text.toList

/--
**The reader is the grammar.** It returns `xs` exactly when `xs` is a reading
of `cs`. So it accepts every text the grammar reads, refuses every other, and
never returns something the grammar does not allow.
-/
theorem readChars_iff {L : Lexicon} {cs : List Char} {xs : List Sexp} :
    readChars L cs = some xs ↔ Reads L cs xs := by
  constructor
  · intro h
    simp only [readChars, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨toks, ht, hb⟩ := h
    obtain ⟨hp, htoks⟩ := build_sound hb (by simp) (by simp)
    simp only [written, List.reverse_nil, tokensOfAll, List.nil_append] at htoks
    refine ⟨(plainAll_iff xs).mpr hp, ?_⟩
    rw [htoks]
    exact tokenize_sound ht
  · rintro ⟨hp, hl⟩
    simp [readChars, tokenize_complete hl, build_complete hp]

theorem readText_iff {L : Lexicon} {text : String} {xs : List Sexp} :
    readText L text = some xs ↔ Reads L text.toList xs := readChars_iff

/-- A text has at most one reading. -/
theorem Reads.unique {L : Lexicon} {cs : List Char} {xs ys : List Sexp}
    (hx : Reads L cs xs) (hy : Reads L cs ys) : xs = ys := by
  rw [← readChars_iff] at hx hy
  rw [hx] at hy
  exact Option.some.inj hy

/-- The reader refuses exactly the texts the grammar does not read. -/
theorem readChars_none {L : Lexicon} {cs : List Char} :
    readChars L cs = none ↔ ∀ xs, ¬ Reads L cs xs := by
  constructor
  · intro h xs hr
    rw [← readChars_iff, h] at hr
    simp at hr
  · intro h
    cases hc : readChars L cs with
    | none => rfl
    | some xs => exact absurd (readChars_iff.mp hc) (h xs)

/-! ## Examples, checked by the kernel -/

/-- cvc5's way of writing a bound variable, and a comment. -/
example : readText .proof "(assume @p0 (forall (@list (@var \"x\" Int)) (P x))) ; c" =
    some [.expr [.atom "assume", .atom "@p0", .expr [.atom "forall",
      .expr [.atom "@list", .expr [.atom "@var", .atom "\"x\"", .atom "Int"]],
      .expr [.atom "P", .atom "x"]]]] := by decide +kernel

/-- Bars, rationals and doubled quotes are kept as written. -/
example : readText .proof "(f |a b| 49/100 \"say \"\"hi\"\"\")" =
    some [.expr [.atom "f", .atom "|a b|", .atom "49/100", .atom "\"say \"\"hi\"\"\""]] := by
  decide +kernel

/-- Nothing has to separate two tokens. -/
example : readText .proof "#b012 a\"b\" 1.5.3 -5" =
    some [.atom "#b01", .atom "2", .atom "a", .atom "\"b\"", .atom "1.5", .atom ".3",
      .atom "-5"] := by decide +kernel

/-- `eo::add` is one symbol in a signature, and no token in a proof. -/
example : readText .signature "(eo::add 1 2)" =
    some [.expr [.atom "eo::add", .atom "1", .atom "2"]] := by decide +kernel
example : readText .proof "(eo::add 1 2)" = none := by decide +kernel

/-- Refused: a `.` with no digit after it, a backslash between bars, an
unclosed string, unmatched parentheses. -/
example : readText .proof "5." = none := by decide +kernel
example : readText .proof "|a\\b|" = none := by decide +kernel
example : readText .proof "\"abc" = none := by decide +kernel
example : readText .proof "(a" = none := by decide +kernel
example : readText .proof "a)" = none := by decide +kernel

end Noesis.Lexer
