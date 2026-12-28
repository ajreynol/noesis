import Noesis.Sexp

/-!
# Concrete SMT-LIB syntax

Our fragment of [SMT-LIB 2.7, Appendix B](https://smt-lib.org/papers/smt-lib-reference-v2.7-r2025-07-07.pdf#page=102).
The input is already tokenized and bracketed by `Lexer.Reads .problem`.
The equations below are the grammar.
They check the nonempty repetitions marked `+` and keep symbol spellings,
including bars. Name resolution, sorts of terms and values come later.

```bnf
index      ::= numeral | symbol | hexadecimal
identifier ::= symbol | (_ symbol index+)
sort       ::= identifier | (symbol sort+)
head       ::= identifier | (as symbol sort)
sorted-var ::= (symbol sort)
binding    ::= (symbol term)
term       ::= numeral | decimal | hexadecimal | binary | string
             | head | (head term+)
             | (let (binding+) term)
             | (forall (sorted-var+) term) | (exists (sorted-var+) term)
             | (! term keyword sexpr*)
constructor ::= (symbol (symbol sort)*)
datatype   ::= (constructor+) | (par (symbol+) (constructor+))
prelude    ::= (declare-const symbol sort) | (declare-fun symbol (sort*) sort)
             | (declare-sort symbol numeral) | (define-sort symbol (symbol*) sort)
             | (define-const symbol sort term)
             | (define-fun symbol (sorted-var*) sort term) | (assert term)
             | (declare-datatype symbol datatype)
             | (declare-datatypes ((symbol numeral)+) (datatype+))
             | (set-logic symbol) | (set-info keyword sexpr?) | (set-option keyword sexpr)
query      ::= (check-sat) | (check-sat-assuming (term*))
problem    ::= prelude* query sexpr*
```

An annotated term `(! t :named n)` is `t`. The annotation has no meaning here, so a
later use of `n` names nothing. Metadata values are opaque. The problem ends at its first query.
-/

namespace Noesis.SmtLib

/-! ## Atoms -/

/-- Words that are not symbols when written without bars. -/
def reservedWords : List String :=
  ["let", "forall", "exists", "!", "_", "as", "par", "match", "lambda"]

/--
The symbol an atom names, if it names one.

In SMT-LIB, `|x|` and `x` are the same symbol. So a quoted atom names the text
between its bars. `|5|` names a symbol, where `5` is a numeral, and `|let|`
names a symbol, where `let` is a reserved word.
-/
def symbolName (a : String) : Option String :=
  match a.toList with
  | '|' :: rest =>
    match rest.reverse with
    | '|' :: inner => some (String.ofList inner.reverse)
    | _ => none
  | c :: _ =>
    if c.isDigit ∨ c = '#' ∨ c = ':' ∨ c = '"' ∨ a ∈ reservedWords then none else some a
  | [] => none

/-- The value of a numeral: `0`, or digits with no leading zero. -/
def numeralValue (a : String) : Option Nat :=
  match a.toList with
  | ['0'] => some 0
  | c :: cs =>
    if c.isDigit ∧ c ≠ '0' ∧ cs.all Char.isDigit then
      some ((c :: cs).foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0)
    else none
  | [] => none

/-- What a literal other than a numeral says. -/
inductive Literal where
  /-- `12.50` is `digits / 10 ^ places`, with `digits = 1250` and `places = 2`. -/
  | decimal (digits places : Nat)
  /-- `#b101` and `#xFF`: a width in bits and a value. -/
  | bits (width value : Nat)
  /-- The code points of a string, after its escapes have been read. -/
  | string (codes : List Nat)
  deriving DecidableEq, Repr

private def isHexDigit (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- The value of digits in some base, most significant first. -/
def digitsValue (base : Nat) (ds : List Char) : Nat :=
  ds.foldl (fun n d => base * n +
    if d.isDigit then d.toNat - '0'.toNat else d.toLower.toNat - 'a'.toNat + 10) 0

/--
The code point an escape stands for, and what follows it. The backslash has been
read already. SMT-LIB's escapes are `\ud₃d₂d₁d₀`, and `\u{d₀}` up to
`\u{d₄d₃d₂d₁d₀}` with a code point below `0x30000`. No other backslash is one.
-/
def escape : List Char → Option (Nat × List Char)
  | 'u' :: '{' :: rest =>
    let ds := rest.takeWhile isHexDigit
    match rest.drop ds.length with
    | '}' :: rest =>
      if 1 ≤ ds.length ∧ ds.length ≤ 5 ∧ digitsValue 16 ds < 0x30000 then
        some (digitsValue 16 ds, rest)
      else none
    | _ => none
  | 'u' :: a :: b :: c :: d :: rest =>
    if [a, b, c, d].all isHexDigit then some (digitsValue 16 [a, b, c, d], rest) else none
  | _ => none

/-- The code points written between a string literal's quotes, where `""` is a
quote. Each step reads a character or more, so `fuel` is the length. -/
def stringCodes : (fuel : Nat) → List Char → List Nat
  | 0, _ | _, [] => []
  | n + 1, '"' :: '"' :: rest => '"'.toNat :: stringCodes n rest
  | n + 1, '\\' :: rest =>
    match escape rest with
    | some (code, rest) => code :: stringCodes n rest
    | none => '\\'.toNat :: stringCodes n rest
  | n + 1, c :: rest => c.toNat :: stringCodes n rest

/-- The literal an atom is, if it is one and not a numeral. -/
def literalValue (a : String) : Option Literal :=
  match a.toList with
  | '#' :: 'b' :: ds =>
    if ds ≠ [] ∧ ds.all (fun c => c = '0' ∨ c = '1') then
      some (.bits ds.length (digitsValue 2 ds))
    else none
  | '#' :: 'x' :: ds =>
    if ds ≠ [] ∧ ds.all isHexDigit then some (.bits (4 * ds.length) (digitsValue 16 ds)) else none
  | '"' :: rest =>
    match rest.reverse with
    | '"' :: inner => some (.string (stringCodes inner.length inner.reverse))
    | _ => none
  | cs =>
    let whole := cs.takeWhile Char.isDigit
    match cs.drop whole.length with
    | '.' :: places =>
      if (numeralValue (String.ofList whole)).isSome ∧ places ≠ [] ∧ places.all Char.isDigit then
        some (.decimal (digitsValue 10 (whole ++ places)) places.length)
      else none
    | _ => none

namespace Syntax

inductive SortExpr where
  | name (x : String)
  | app (x : String) (args : List SortExpr)
  /-- `(_ BitVec 32)` -/
  | indexed (x : String) (indices : List String)
  /-- The sort of the file's `n`th `declare-sort`, counted from 0. No text reads as
  this. `Syntax.expandSorts` puts it where the declared symbol is used. -/
  | declared (n : Nat)
  /-- The datatype `x` of a block that is declared together: each one's name and, for each
  of its constructors, the sorts of the fields. No text reads as this either. -/
  | datatype (x : String) (block : List (String × List (List SortExpr)))
  /-- In a block, the datatype `x` of that same block. In the body of a `define-sort`, its
  parameter `x`. -/
  | member (x : String)
  deriving Repr

abbrev SortedVar := String × SortExpr

inductive Expr where
  | atom (a : String)
  | app (f : String) (args : List Expr)
  /-- `(_ f i ...)` with no arguments, and `((_ f i ...) t ...)`. -/
  | indexed (f : String) (indices : List String) (args : List Expr)
  /-- `(as f S)` with no arguments, and `((as f S) t ...)`. -/
  | qualified (f : String) (s : SortExpr) (args : List Expr)
  | letE (bindings : List (String × Expr)) (body : Expr)
  | forallE (vars : List SortedVar) (body : Expr)
  | existsE (vars : List SortedVar) (body : Expr)
  /-- `(! t …)`, with the terms of each `:pattern` and `:no-pattern`. They only advise a solver, so the
  value is that of `t`. -/
  | note (body : Expr) (patterns : List Expr)
  deriving Repr

/-- A constructor, and its selectors with the sorts of the fields. -/
structure Constructor where
  name : String
  fields : List SortedVar
  /-- Whether it can be used without `as`. `nil` cannot, if there is a `(List Int)` and a
  `(List Bool)`: no argument says which of them is meant. -/
  inferred : Bool := true
  deriving Repr

structure Datatype where
  name : String
  /-- What `par` lists: `T`, if the datatype is written `(List T)`. -/
  params : List String := []
  constructors : List Constructor
  deriving Repr

/--
What a sort symbol makes of the sorts `args`: `(List Int)`, where the file declares `List` as a
datatype with a parameter, is a datatype without any. `block` says what the fields of its
constructors are, as in `SortExpr.datatype`, and has the instances that are declared together
with it. For a symbol of a `declare-sort`, `block` is empty. The number tells instances apart.
-/
structure Instance where
  symbol : String
  args : List SortExpr
  number : Nat
  block : List (String × List (List SortExpr)) := []
  deriving Repr

/-- The name of an instance. No symbol's name has a `|`. -/
def Instance.name (i : Instance) : String := s!"{i.number}|{i.symbol}"

def Instance.sort (i : Instance) : SortExpr :=
  if i.block.isEmpty then .declared i.number else .datatype i.name i.block

inductive Command where
  | declareConst (x : String) (ty : SortExpr)
  | declareFun (x : String) (args : List SortExpr) (result : SortExpr)
  | declareSort (x : String) (arity : Nat)
  | defineSort (x : String) (params : List String) (s : SortExpr)
  | declareDatatypes (block : List Datatype)
  /-- A block with parameters, and the instances of each datatype. No text reads as this:
  `expandSorts` puts it where the block is declared. -/
  | declareInstances (block : List (Datatype × List Instance))
  | defineFun (x : String) (params : List SortedVar) (result : SortExpr) (body : Expr)
  | assertion (formula : Expr)
  | setLogic (logic : String)
  | setInfo (key : String) (value : Option Sexp)
  | setOption (key : String) (value : Sexp)
  | checkSat
  | exit
  deriving Repr

mutual

/-- Only the spelling of a sort crosses into the Eunoia signature. -/
def SortExpr.toSexp : SortExpr → Sexp
  | .name x => .atom x
  | .app f args => .expr (.atom f :: toSexps args)
  | .indexed x indices => .expr (.atom "_" :: .atom x :: indices.map .atom)
  | .declared _ | .datatype .. | .member _ => .expr []

def SortExpr.toSexps : List SortExpr → List Sexp
  | [] => []
  | s :: ss => s.toSexp :: toSexps ss

end

def symbol (a : String) : Option String :=
  if (symbolName a).isSome then some a else none

/-- An index of `(_ f i ...)`: a numeral, a symbol, or a character's code. -/
def index : Sexp → Option String
  | .atom a =>
    if (numeralValue a).isSome || (symbolName a).isSome || a.startsWith "#x" then some a else none
  | _ => none

mutual

def sort : Sexp → Option SortExpr
  | .atom a => .name <$> symbol a
  | .expr (.atom "_" :: .atom x :: i :: is) => do
    return .indexed (← symbol x) (← (i :: is).mapM index)
  | .expr (.atom f :: a :: args) => do return .app (← symbol f) (← sorts (a :: args))
  | _ => none

def sorts : List Sexp → Option (List SortExpr)
  | [] => some []
  | s :: ss => do return (← sort s) :: (← sorts ss)

end

def sortedVar : Sexp → Option SortedVar
  | .expr [.atom x, s] => do return (← symbol x, ← sort s)
  | _ => none

mutual

def term : Sexp → Option Expr
  | .atom a =>
    if (numeralValue a).isSome || (symbolName a).isSome || (literalValue a).isSome then
      some (.atom a)
    else none
  | .expr [.atom "let", .expr (b :: bs), body] => do
    return .letE (← bindings (b :: bs)) (← term body)
  | .expr [.atom "forall", .expr (v :: vs), body] => do
    return .forallE (← (v :: vs).mapM sortedVar) (← term body)
  | .expr [.atom "exists", .expr (v :: vs), body] => do
    return .existsE (← (v :: vs).mapM sortedVar) (← term body)
  | .expr (.atom "!" :: body :: .atom k :: as) => do
    if k.startsWith ":" then return .note (← term body) (← patterns (.atom k :: as)) else none
  | .expr (.atom "_" :: .atom f :: i :: is) => do
    return .indexed (← symbol f) (← (i :: is).mapM index) []
  | .expr [.atom "as", .atom f, s] => do return .qualified (← symbol f) (← sort s) []
  | .expr (.expr (.atom "_" :: .atom f :: i :: is) :: a :: args) => do
    return .indexed (← symbol f) (← (i :: is).mapM index) (← terms (a :: args))
  | .expr (.expr [.atom "as", .atom f, s] :: a :: args) => do
    return .qualified (← symbol f) (← sort s) (← terms (a :: args))
  | .expr (.atom f :: a :: args) => do return .app (← symbol f) (← terms (a :: args))
  | _ => none

def terms : List Sexp → Option (List Expr)
  | [] => some []
  | s :: ss => do return (← term s) :: (← terms ss)

def bindings : List Sexp → Option (List (String × Expr))
  | [] => some []
  | .expr [.atom x, e] :: bs => do return (← symbol x, ← term e) :: (← bindings bs)
  | _ => none

/-- The terms in annotations. -/
def patterns : List Sexp → Option (List Expr)
  | .atom ":pattern" :: .expr ps :: as => do return (← terms ps) ++ (← patterns as)
  | .atom ":no-pattern" :: p :: as => do return (← term p) :: (← patterns as)
  | _ :: as => patterns as
  | [] => some []

end

def constructor : Sexp → Option Constructor
  | .expr (.atom c :: fields) => do
    return { name := ← symbol c, fields := ← fields.mapM sortedVar }
  | _ => none

/-- What the datatype `x`, which takes `arity` sorts, is declared to be. -/
def datatype (x : String) (arity : Nat) : Sexp → Option Datatype
  | .expr [.atom "par", .expr (p :: ps), .expr (c :: cs)] => do
    let params ← (p :: ps).mapM fun | .atom p => symbol p | _ => none
    if params.length = arity then
      return ⟨← symbol x, params, ← (c :: cs).mapM constructor⟩
    else none
  | .expr (c :: cs) =>
    if arity = 0 then do return ⟨← symbol x, [], ← (c :: cs).mapM constructor⟩ else none
  | _ => none

def command : Sexp → Option Command
  | .expr [.atom "declare-const", .atom x, s] => do return .declareConst (← symbol x) (← sort s)
  | .expr [.atom "declare-fun", .atom x, .expr args, s] => do
    return .declareFun (← symbol x) (← sorts args) (← sort s)
  | .expr [.atom "declare-sort", .atom x, .atom n] => do
    return .declareSort (← symbol x) (← numeralValue n)
  | .expr [.atom "define-sort", .atom x, .expr ps, s] => do
    return .defineSort (← symbol x) (← ps.mapM fun | .atom p => symbol p | _ => none) (← sort s)
  | .expr [.atom "declare-datatype", .atom x, d] =>
    let arity := match d with | .expr [.atom "par", .expr ps, _] => ps.length | _ => 0
    return .declareDatatypes [← datatype x arity d]
  | .expr [.atom "declare-datatypes", .expr (d :: ds), .expr bodies] =>
    if ds.length + 1 = bodies.length then
      .declareDatatypes <$> ((d :: ds).zip bodies).mapM fun
        | (.expr [.atom x, .atom n], body) => do datatype x (← numeralValue n) body
        | _ => none
    else none
  | .expr [.atom "define-const", .atom x, s, body] => do
    return .defineFun (← symbol x) [] (← sort s) (← term body)
  | .expr [.atom "define-fun", .atom x, .expr ps, s, body] => do
    return .defineFun (← symbol x) (← ps.mapM sortedVar) (← sort s) (← term body)
  | .expr [.atom "assert", f] => .assertion <$> term f
  | .expr [.atom "set-logic", .atom l] => .setLogic <$> symbol l
  | .expr [.atom "set-info", .atom k] => if k.startsWith ":" then some (.setInfo k none) else none
  | .expr [.atom "set-info", .atom k, v] =>
    if k.startsWith ":" then some (.setInfo k (some v)) else none
  | .expr [.atom "set-option", .atom k, v] =>
    if k.startsWith ":" then some (.setOption k v) else none
  | .expr [.atom "check-sat"] => some .checkSat
  | .expr [.atom "exit"] => some .exit
  | _ => none

/-- The commands up to the first query. `(check-sat-assuming (t ...))` asks whether the assertions and
each `t` can be true together, so it asserts each `t` and then asks. The rest of the file still has to be
lexically readable. -/
def problem : List Sexp → Option (List Command)
  | [] => none
  | .expr [.atom "check-sat-assuming", .expr ts] :: _ => do
    return (← terms ts).map .assertion ++ [.checkSat]
  | s :: ss => do
    let c ← command s
    match c with
    | .checkSat => some [.checkSat]
    | .exit => none
    | _ => return c :: (← problem ss)

/-! ## Equality of sort expressions -/

mutual

def SortExpr.same : SortExpr → SortExpr → Bool
  | .name x, .name y | .member x, .member y => x = y
  | .app f xs, .app g ys => f = g && sameAll xs ys
  | .indexed f is, .indexed g js => f = g && is = js
  | .declared m, .declared n => m = n
  | .datatype x b, .datatype y c => x = y && sameBlock b c
  | _, _ => false

def SortExpr.sameAll : List SortExpr → List SortExpr → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.same y && sameAll xs ys
  | _, _ => false

def SortExpr.sameFields : List (List SortExpr) → List (List SortExpr) → Bool
  | [], [] => true
  | x :: xs, y :: ys => sameAll x y && sameFields xs ys
  | _, _ => false

def SortExpr.sameBlock :
    List (String × List (List SortExpr)) → List (String × List (List SortExpr)) → Bool
  | [], [] => true
  | (x, b) :: bs, (y, c) :: cs => x = y && sameFields b c && sameBlock bs cs
  | _, _ => false

end

mutual

theorem SortExpr.same_iff : ∀ a b : SortExpr, a.same b ↔ a = b
  | .name _, b | .member _, b | .indexed .., b | .declared _, b => by
    cases b <;> simp [SortExpr.same]
  | .app f xs, b => by
    cases b <;> simp [SortExpr.same]
    rw [sameAll_iff]
    simp
  | .datatype x xs, b => by
    cases b <;> simp [SortExpr.same]
    rw [sameBlock_iff]
    simp

theorem SortExpr.sameAll_iff : ∀ a b : List SortExpr, sameAll a b ↔ a = b
  | [], b => by cases b <;> simp [SortExpr.sameAll]
  | x :: xs, b => by
    cases b <;> simp [SortExpr.sameAll]
    rw [SortExpr.same_iff, sameAll_iff]

theorem SortExpr.sameFields_iff : ∀ a b : List (List SortExpr), sameFields a b ↔ a = b
  | [], b => by cases b <;> simp [SortExpr.sameFields]
  | x :: xs, b => by
    cases b <;> simp [SortExpr.sameFields]
    rw [sameAll_iff, sameFields_iff]

theorem SortExpr.sameBlock_iff :
    ∀ a b : List (String × List (List SortExpr)), sameBlock a b ↔ a = b
  | [], b => by cases b <;> simp [SortExpr.sameBlock]
  | (x, d) :: xs, b => by
    rcases b with _ | ⟨⟨y, c⟩, ys⟩ <;> simp [SortExpr.sameBlock]
    rw [sameFields_iff, sameBlock_iff]

end

instance : DecidableEq SortExpr := fun a b => decidable_of_iff _ (a.same_iff b)

/-! ## Declared and defined sorts

A sort symbol that a file declares or defines is a name for a sort. Replace each use by what
it stands for. Every sort expression that is left has the same meaning wherever it is
written, so the meaning of a term needs no scope for sorts. Two of them are the same sort only
if they are equal.

A symbol that takes sorts, such as a `List` that is declared with a parameter, makes a new sort
of each choice of them. The `instances` list those that the file uses, each with a sort that
does not depend on `List`. Here we only check that list. Finding it is left to whoever reads
the file, because solvers number and order instances as they come across them.
-/

/-- What a file's sort symbol stands for. `body` has been expanded already. -/
inductive SortDef where
  | declared (n : Nat)
  | defined (params : List String) (body : SortExpr)
  /-- A symbol that makes these sorts of others, and no more. -/
  | instances (is : List Instance)

/-- The sort symbols in scope, under the names that `symbolName` gives them. -/
abbrev SortScope := List (String × SortDef)

mutual

/-- `s` with each parameter in `σ` replaced by its sort, all at once. -/
def SortExpr.replace (σ : List (String × SortExpr)) : SortExpr → SortExpr
  | .member x => (σ.lookup x).getD (.member x)
  | .app f args => .app f (replaceAll σ args)
  | s => s

def SortExpr.replaceAll (σ : List (String × SortExpr)) : List SortExpr → List SortExpr
  | [] => []
  | s :: ss => s.replace σ :: replaceAll σ ss

end

/-- `(f args)`, for an `f` that the file does not declare. `(-> A B C)` is `(-> A (-> B C))`. -/
def SortExpr.apply (f : String) : List SortExpr → SortExpr
  | a :: b :: c :: rest =>
    if f = "->" then .app f [a, SortExpr.apply f (b :: c :: rest)] else .app f (a :: b :: c :: rest)
  | args => .app f args

mutual

/-- `s` without the sort symbols of `scope`. A symbol used with the wrong number of
arguments denotes nothing. -/
def SortExpr.expand (scope : SortScope) : SortExpr → Option SortExpr
  | .name x => do
    let x ← symbolName x
    match scope.lookup x with
    | none => some (.name x)
    | some (.declared n) => some (.declared n)
    | some (.defined params body) => if params = [] then some body else none
    | some (.instances is) => (is.find? (·.args = [])).map (·.sort)
  | .app f args => do
    let f ← symbolName f
    let args ← expandAll scope args
    match scope.lookup f with
    | none => some (.apply f args)
    | some (.defined params body) =>
      if params.length = args.length then some (body.replace (params.zip args)) else none
    | some (.declared _) => none
    | some (.instances is) => (is.find? (·.args = args)).map (·.sort)
  | s => some s

def SortExpr.expandAll (scope : SortScope) : List SortExpr → Option (List SortExpr)
  | [] => some []
  | s :: ss => do return (← s.expand scope) :: (← expandAll scope ss)

end

def expandVars (scope : SortScope) (vars : List SortedVar) : Option (List SortedVar) :=
  vars.mapM fun (x, s) => do return (x, ← s.expand scope)

mutual

def Expr.expand (scope : SortScope) : Expr → Option Expr
  | .atom a => some (.atom a)
  | .app f args => do return .app f (← expandAll scope args)
  | .indexed f is args => do return .indexed f is (← expandAll scope args)
  | .qualified f s args => do return .qualified f (← s.expand scope) (← expandAll scope args)
  | .letE bs body => do return .letE (← expandBindings scope bs) (← body.expand scope)
  | .forallE vars body => do return .forallE (← expandVars scope vars) (← body.expand scope)
  | .existsE vars body => do return .existsE (← expandVars scope vars) (← body.expand scope)
  | .note body ps => do return .note (← body.expand scope) (← expandAll scope ps)

def Expr.expandAll (scope : SortScope) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => do return (← e.expand scope) :: (← expandAll scope es)

def Expr.expandBindings (scope : SortScope) :
    List (String × Expr) → Option (List (String × Expr))
  | [] => some []
  | (x, e) :: bs => do return (x, ← e.expand scope) :: (← expandBindings scope bs)

end

mutual

/-- Whether two sorts for the parameter `x` always make two sorts of `s`. A defined sort might
not use its arguments, so do not count on those. -/
def SortExpr.determines (scope : SortScope) (x : String) : SortExpr → Bool
  | .name y => symbolName y = symbolName x
  | .app f args =>
    match (symbolName f).bind (List.lookup · scope) with
    | some (.defined ..) => false
    | _ => anyDetermines scope x args
  | _ => false

def SortExpr.anyDetermines (scope : SortScope) (x : String) : List SortExpr → Bool
  | [] => false
  | s :: ss => s.determines scope x || anyDetermines scope x ss

end

/-- The datatype `d`, in which a constructor needs `as` unless its fields determine every
parameter of `d`. -/
def Datatype.markInferred (scope : SortScope) (d : Datatype) : Datatype :=
  { d with constructors := d.constructors.map fun c =>
    { c with inferred := d.params.all fun x => c.fields.any (·.2.determines scope x) } }

/-- The fields of a block's datatypes, with every sort symbol replaced. -/
def expandDatatypes (scope : SortScope) (block : List Datatype) : Option (List Datatype) :=
  block.mapM fun d => do
    return { d with constructors := ← d.constructors.mapM fun c => do
      return { c with fields := ← expandVars scope c.fields } }

/-- What `SortExpr.datatype` keeps of a block. -/
def blockSorts (block : List Datatype) : Option (List (String × List (List SortExpr))) :=
  block.mapM fun d => do
    return (← symbolName d.name, d.constructors.map fun c => c.fields.map (·.2))

mutual

/-- The sort of a field of a datatype of `block`, where the block is not known. -/
def SortExpr.close (block : List (String × List (List SortExpr))) : SortExpr → SortExpr
  | .member x => .datatype x block
  | .app f args => .app f (closeAll block args)
  | s => s

def SortExpr.closeAll (block : List (String × List (List SortExpr))) :
    List SortExpr → List SortExpr
  | [] => []
  | s :: ss => s.close block :: closeAll block ss

end

/-- `i` is an instance of the datatype `d`: the fields of its constructors have the sorts that
`d` declares, with the arguments in place of the parameters. `scope` has the sort symbols that
`d` can use. -/
def Instance.Fits (scope : SortScope) (d : Datatype) (i : Instance) : Prop :=
  ∃ params ∈ d.params.mapM symbolName, params.Nodup ∧ params.length = i.args.length ∧
    ∃ fields ∈ i.block.lookup i.name,
      let scope := params.zip (i.args.map (.defined [])) ++ scope
      d.constructors.mapM (fun c => c.fields.mapM (·.2.expand scope)) =
        some (fields.map (·.map (·.close i.block)))

instance (scope : SortScope) (d : Datatype) (i : Instance) : Decidable (i.Fits scope d) := by
  unfold Instance.Fits
  infer_instance

/--
Commands without `declare-sort` and `define-sort`. `n` sorts are declared so far. A sort
symbol is declared or defined at most once.
-/
def expandCommands (instances : List Instance) :
    SortScope → (n : Nat) → List Command → Option (List Command)
  | _, _, [] => some []
  | scope, n, .declareSort x arity :: rest => do
    let name ← symbolName x
    if (scope.lookup name).isSome then none else
    if arity = 0 ∧ ∀ i ∈ instances, i.block ≠ [] then
      expandCommands instances ((name, .declared n) :: scope) (n + 1) rest
    else
      -- The instances give declared sorts their numbers: all of them, so that they differ.
      let mine := instances.filter (·.symbol = name)
      if ∀ i ∈ mine, i.block = [] ∧ i.args.length = arity then
        expandCommands instances ((name, .instances mine) :: scope) n rest
      else none
  | scope, n, .defineSort x params s :: rest => do
    let name ← symbolName x
    let params ← params.mapM symbolName
    if (scope.lookup name).isSome ∨ ¬ params.Nodup then none else
    -- A parameter hides a sort of the same name, and no instance has one as an argument.
    let body ← s.expand (params.map (fun x => (x, .defined [] (.member x))) ++ scope)
    expandCommands instances ((name, .defined params body) :: scope) n rest
  | scope, n, .declareDatatypes block :: rest => do
    let names ← block.mapM fun d => symbolName d.name
    if names.any (fun x => (scope.lookup x).isSome) ∨ ¬ names.Nodup then none else
    if ∀ d ∈ block, d.params = [] then
      let define (sort : String → SortExpr) :=
        names.map (fun x => (x, .defined [] (sort x))) ++ scope
      -- A field can be of a datatype of the block.
      let block ← expandDatatypes (define .member) block
      let sorts ← blockSorts block
      return .declareDatatypes block ::
        (← expandCommands instances (define (.datatype · sorts)) n rest)
    else
      let mine x := instances.filter (·.symbol = x)
      let scope := names.map (fun x => (x, .instances (mine x))) ++ scope
      let block := (block.map (·.markInferred scope)).zip (names.map mine)
      if ∀ d ∈ block, ∀ i ∈ d.2, i.Fits scope d.1 then
        return .declareInstances block :: (← expandCommands instances scope n rest)
      else none
  | scope, n, .declareConst x s :: rest => do
    return .declareConst x (← s.expand scope) :: (← expandCommands instances scope n rest)
  | scope, n, .declareFun x args s :: rest => do
    return .declareFun x (← SortExpr.expandAll scope args) (← s.expand scope) ::
      (← expandCommands instances scope n rest)
  | scope, n, .defineFun x params s body :: rest => do
    return .defineFun x (← expandVars scope params) (← s.expand scope) (← body.expand scope) ::
      (← expandCommands instances scope n rest)
  | scope, n, .assertion f :: rest => do
    return .assertion (← f.expand scope) :: (← expandCommands instances scope n rest)
  | scope, n, c :: rest => do return c :: (← expandCommands instances scope n rest)

def Command.bindsSort : Command → Bool
  | .declareSort .. | .defineSort .. | .declareDatatypes .. => true
  | _ => false

/-- A symbol makes one sort of the same arguments, and a new one of others. No argument
refers to a block that it is not in. -/
def Distinct (instances : List Instance) : Prop :=
  (instances.map fun i => (i.symbol, i.args)).Nodup ∧ (instances.map (·.sort)).Nodup ∧
    ∀ i ∈ instances, SortExpr.closeAll [] i.args = i.args

instance (instances : List Instance) : Decidable (Distinct instances) := by
  unfold Distinct
  infer_instance

/-- The commands with every sort symbol of the file replaced. A file that has none
is left as it is. -/
def expandSorts (cs : List Command) (instances : List Instance := []) : Option (List Command) :=
  if cs.any Command.bindsSort then
    if Distinct instances then expandCommands instances [] 0 cs else none
  else some cs

/-! ## Numerals in a logic of reals

SMT-LIB's theory of the reals writes the real `1` as a numeral. The theories with integers write
it as `1.0`, and `1` is an integer there. So the logic says what a numeral is.
-/

/-- Whether `y` has the characters `x` in a row. -/
def contains (x : List Char) : List Char → Bool
  | [] => x.isEmpty
  | c :: y => x.isPrefixOf (c :: y) || contains x y

/-- Whether the logic has reals and no integers, such as `QF_UFLRA`. `LIRA`, `NIRA` and cvc5's
`IRDL` have both. -/
def realLogic (logic : String) : Bool :=
  match symbolName logic with
  | some x =>
    let has (y : String) := contains y.toList x.toList
    ["LRA", "NRA", "RDL"].any has && !has "IRDL"
  | none => false

mutual

/-- The expression with `1.0` for `1`, if `real`. The numerals that are indices stay. -/
def Expr.numerals (real : Bool) : Expr → Expr
  | .atom a => .atom (if real ∧ (numeralValue a).isSome then a ++ ".0" else a)
  | .app f args => .app f (numeralsAll real args)
  | .indexed f is args => .indexed f is (numeralsAll real args)
  | .qualified f s args => .qualified f s (numeralsAll real args)
  | .letE bs body => .letE (numeralsBindings real bs) (body.numerals real)
  | .forallE vars body => .forallE vars (body.numerals real)
  | .existsE vars body => .existsE vars (body.numerals real)
  | .note body ps => .note (body.numerals real) (numeralsAll real ps)

def Expr.numeralsAll (real : Bool) : List Expr → List Expr
  | [] => []
  | e :: es => e.numerals real :: numeralsAll real es

def Expr.numeralsBindings (real : Bool) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (x, e) :: bs => (x, e.numerals real) :: numeralsBindings real bs

end

/-- The commands with `1.0` for `1` wherever the logic has no integers. Before a `set-logic`,
`real` says if it has none. -/
def readNumerals (real : Bool) : List Command → List Command
  | [] => []
  | .setLogic l :: rest => .setLogic l :: readNumerals (realLogic l) rest
  | .assertion f :: rest => .assertion (f.numerals real) :: readNumerals real rest
  | .defineFun x params s body :: rest =>
    .defineFun x params s (body.numerals real) :: readNumerals real rest
  | c :: rest => c :: readNumerals real rest

/-- The commands of a file, with its numerals read as its logic says and its sort symbols
replaced. -/
def resolve (cs : List Command) (instances : List Instance := []) : Option (List Command) :=
  expandSorts (readNumerals false cs) instances

mutual

theorem Expr.numerals_false : ∀ e : Expr, e.numerals false = e
  | .atom a => by simp [Expr.numerals]
  | .app f args | .indexed f _ args | .qualified f _ args => by
    simp [Expr.numerals, numeralsAll_false args]
  | .letE bs body => by
    simp [Expr.numerals, numeralsBindings_false bs, numerals_false body]
  | .forallE _ body | .existsE _ body => by simp [Expr.numerals, numerals_false body]
  | .note body ps => by simp [Expr.numerals, numerals_false body, numeralsAll_false ps]

theorem Expr.numeralsAll_false : ∀ es : List Expr, numeralsAll false es = es
  | [] => rfl
  | e :: es => by rw [numeralsAll, numerals_false e, numeralsAll_false es]

theorem Expr.numeralsBindings_false : ∀ bs : List (String × Expr), numeralsBindings false bs = bs
  | [] => rfl
  | (x, e) :: bs => by rw [numeralsBindings, numerals_false e, numeralsBindings_false bs]

end

end Syntax
end Noesis.SmtLib
