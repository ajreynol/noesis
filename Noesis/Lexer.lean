import Noesis.Sexp

/-!
# From characters to s-expressions

The lexical grammar of Eunoia, as ethos `e13c7a42` reads it (`src/lexer.cpp`).
`Noesis.Proof.Lexer` gives a reader proved to return exactly the s-expressions
the grammar allows.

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
with a leading zero, such as `007`. Neither definition gives such atoms a meaning.

**A problem file has no reading where tools divide it differently.** There are two
such cases. Tokens without quotes that touch, as in `#b012` and `12a`, are two tokens
to cvc5 and an error to other tools. A carriage return inside the line of a comment
ends the comment in SMT-LIB, but cvc5 and Ethos skip the rest of the line, which may
have an assertion.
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
  /-- Whether a text that tools divide differently has no reading. -/
  strict : Bool

/-- A signature: `eo::add` is one symbol. -/
def Lexicon.signature : Lexicon := ⟨true, false⟩

/-- A proof. -/
def Lexicon.proof : Lexicon := ⟨false, false⟩

/-- A problem file. -/
def Lexicon.problem : Lexicon := ⟨false, true⟩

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

/-- A character that ends every token without quotes. -/
def isDelimiter (c : Char) : Bool :=
  isWhitespace c || c == '(' || c == ')' || c == '|' || c == '"' || c == ';'

/-- `tok` is a parenthesis or has quotes, so that it ends with its last character. -/
def isClosed (tok : List Char) : Bool :=
  tok.head?.any fun c => c == '(' || c == ')' || c == '|' || c == '"'

/-- In a problem file, `rest` does not touch a token `tok` without quotes. -/
def Lexicon.separates (L : Lexicon) (tok rest : List Char) : Bool :=
  !L.strict || isClosed tok || rest.head?.all isDelimiter

/-- In a problem file, the comment `s` has no carriage return before its last character. -/
def Lexicon.isLine (L : Lexicon) (s : List Char) : Bool :=
  !L.strict || s.dropLast.all (· != '\r')

/--
`Lexes L cs toks`: the characters `cs` are the tokens `toks`, in order, with
whitespace and comments between them. A comment runs from `;` to the end of the
line.
-/
inductive Lexes (L : Lexicon) : List Char → List (List Char) → Prop
  | nil : Lexes L [] []
  | space : isWhitespace c = true → Lexes L cs toks → Lexes L (c :: cs) toks
  | comment : (∀ c ∈ s, c ≠ '\n') → L.isLine s = true → Lexes L cs toks →
      Lexes L (';' :: s ++ '\n' :: cs) toks
  | lastComment : (∀ c ∈ s, c ≠ '\n') → L.isLine s = true → Lexes L (';' :: s) []
  | token : Token L cs tok rest → L.separates tok rest = true → Lexes L rest toks →
      Lexes L cs (tok :: toks)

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

end Noesis.Lexer
