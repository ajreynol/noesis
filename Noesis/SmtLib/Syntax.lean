import Noesis.Sexp

/-!
# Concrete SMT-LIB syntax

Our fragment of [SMT-LIB 2.7, Appendix B](https://smt-lib.org/papers/smt-lib-reference-v2.7-r2025-07-07.pdf#page=102).
The input is already tokenized and bracketed by `Lexer.Reads .proof`.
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
prelude    ::= (declare-const symbol sort) | (declare-fun symbol (sort*) sort)
             | (declare-sort symbol numeral) | (define-sort symbol (symbol*) sort)
             | (define-fun symbol (sorted-var*) sort term) | (assert term)
             | (declare-datatype symbol (constructor+))
             | (declare-datatypes ((symbol 0)+) ((constructor+)+))
             | (set-logic symbol) | (set-info keyword sexpr?) | (set-option keyword sexpr)
command    ::= prelude | (check-sat) | (exit)
problem    ::= prelude* (check-sat) sexpr*
```

An annotated term `(! t :named n)` is `t`. The annotation has no meaning here, so a
later use of `n` names nothing. Metadata values are opaque. The problem ends at its first check-sat. A consumer
such as the cvc5 model can instead require a complete script of commands.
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
  /-- In a block, the datatype `x` of that same block. -/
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
  deriving Repr

/-- A constructor, and its selectors with the sorts of the fields. -/
structure Constructor where
  name : String
  fields : List SortedVar
  deriving Repr

structure Datatype where
  name : String
  constructors : List Constructor
  deriving Repr

inductive Command where
  | declareConst (x : String) (ty : SortExpr)
  | declareFun (x : String) (args : List SortExpr) (result : SortExpr)
  | declareSort (x : String) (arity : Nat)
  | defineSort (x : String) (params : List String) (s : SortExpr)
  | declareDatatypes (block : List Datatype)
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
  | .expr (.atom "!" :: body :: .atom k :: _) => if k.startsWith ":" then term body else none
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

end

def constructor : Sexp → Option Constructor
  | .expr (.atom c :: fields) => do return ⟨← symbol c, ← fields.mapM sortedVar⟩
  | _ => none

/-- `(x 0)` and the constructors of `x`. A datatype with parameters is not read. -/
def datatype : Sexp × Sexp → Option Datatype
  | (.expr [.atom x, .atom "0"], .expr (c :: cs)) => do
    return ⟨← symbol x, ← (c :: cs).mapM constructor⟩
  | _ => none

def command : Sexp → Option Command
  | .expr [.atom "declare-const", .atom x, s] => do return .declareConst (← symbol x) (← sort s)
  | .expr [.atom "declare-fun", .atom x, .expr args, s] => do
    return .declareFun (← symbol x) (← sorts args) (← sort s)
  | .expr [.atom "declare-sort", .atom x, .atom n] => do
    return .declareSort (← symbol x) (← numeralValue n)
  | .expr [.atom "define-sort", .atom x, .expr ps, s] => do
    return .defineSort (← symbol x) (← ps.mapM fun | .atom p => symbol p | _ => none) (← sort s)
  | .expr [.atom "declare-datatype", .atom x, .expr (c :: cs)] => do
    return .declareDatatypes [⟨← symbol x, ← (c :: cs).mapM constructor⟩]
  | .expr [.atom "declare-datatypes", .expr (d :: ds), .expr bodies] =>
    if ds.length + 1 = bodies.length then
      .declareDatatypes <$> ((d :: ds).zip bodies).mapM datatype
    else none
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

/-- The first query. The rest of the file still has to be lexically readable. -/
def problem : List Sexp → Option (List Command)
  | [] => none
  | s :: ss => do
    let c ← command s
    match c with
    | .checkSat => some [.checkSat]
    | .exit => none
    | _ => return c :: (← problem ss)

/-! ## Declared and defined sorts

A sort symbol that a file declares or defines is a name for a sort. Replace each use by what
it stands for. Every sort expression that is left has the same meaning wherever it is
written, so the meaning of a term needs no scope for sorts.
-/

/-- What a file's sort symbol stands for. `body` has been expanded already. -/
inductive SortDef where
  | declared (n : Nat)
  | defined (params : List String) (body : SortExpr)

/-- The sort symbols in scope, under the names that `symbolName` gives them. -/
abbrev SortScope := List (String × SortDef)

mutual

/-- `s` with each parameter in `σ` replaced by its sort, all at once. -/
def SortExpr.replace (σ : List (String × SortExpr)) : SortExpr → SortExpr
  | .name x => ((symbolName x).bind (List.lookup · σ)).getD (.name x)
  | .app f args => .app f (replaceAll σ args)
  | s => s

def SortExpr.replaceAll (σ : List (String × SortExpr)) : List SortExpr → List SortExpr
  | [] => []
  | s :: ss => s.replace σ :: replaceAll σ ss

end

mutual

/-- `s` without the sort symbols of `scope`. A symbol used with the wrong number of
arguments denotes nothing. -/
def SortExpr.expand (scope : SortScope) : SortExpr → Option SortExpr
  | .name x =>
    match (symbolName x).bind (List.lookup · scope) with
    | none => some (.name x)
    | some (.declared n) => some (.declared n)
    | some (.defined params body) => if params = [] then some body else none
  | .app f args => do
    let args ← expandAll scope args
    match (symbolName f).bind (List.lookup · scope) with
    | none => return .app f args
    | some (.defined params body) =>
      if params.length = args.length then return body.replace (params.zip args) else none
    | some (.declared _) => none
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

def Expr.expandAll (scope : SortScope) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => do return (← e.expand scope) :: (← expandAll scope es)

def Expr.expandBindings (scope : SortScope) :
    List (String × Expr) → Option (List (String × Expr))
  | [] => some []
  | (x, e) :: bs => do return (x, ← e.expand scope) :: (← expandBindings scope bs)

end

/-- The fields of a block's datatypes, with every sort symbol replaced. -/
def expandDatatypes (scope : SortScope) (block : List Datatype) : Option (List Datatype) :=
  block.mapM fun d => do
    return { d with constructors := ← d.constructors.mapM fun c => do
      return { c with fields := ← expandVars scope c.fields } }

/-- What `SortExpr.datatype` keeps of a block. -/
def blockSorts (block : List Datatype) : Option (List (String × List (List SortExpr))) :=
  block.mapM fun d => do
    return (← symbolName d.name, d.constructors.map fun c => c.fields.map (·.2))

/--
Commands without `declare-sort` and `define-sort`. `n` sorts are declared so far. A sort
symbol is declared or defined at most once, and a declared one takes no arguments.
-/
def expandCommands : SortScope → (n : Nat) → List Command → Option (List Command)
  | _, _, [] => some []
  | scope, n, .declareSort x arity :: rest => do
    let name ← symbolName x
    if (scope.lookup name).isSome ∨ arity ≠ 0 then none else
    expandCommands ((name, .declared n) :: scope) (n + 1) rest
  | scope, n, .defineSort x params s :: rest => do
    let name ← symbolName x
    let params ← params.mapM symbolName
    if (scope.lookup name).isSome ∨ ¬ params.Nodup then none else
    -- A parameter hides a sort symbol of the same name.
    let body ← s.expand (scope.filter fun d => d.1 ∉ params)
    expandCommands ((name, .defined params body) :: scope) n rest
  | scope, n, .declareDatatypes block :: rest => do
    let names ← block.mapM fun d => symbolName d.name
    if names.any (fun x => (scope.lookup x).isSome) ∨ ¬ names.Nodup then none else
    let define (sort : String → SortExpr) := names.map (fun x => (x, .defined [] (sort x))) ++ scope
    -- A field can be of a datatype of the block.
    let block ← expandDatatypes (define .member) block
    let sorts ← blockSorts block
    return .declareDatatypes block :: (← expandCommands (define (.datatype · sorts)) n rest)
  | scope, n, .declareConst x s :: rest => do
    return .declareConst x (← s.expand scope) :: (← expandCommands scope n rest)
  | scope, n, .declareFun x args s :: rest => do
    return .declareFun x (← SortExpr.expandAll scope args) (← s.expand scope) ::
      (← expandCommands scope n rest)
  | scope, n, .defineFun x params s body :: rest => do
    return .defineFun x (← expandVars scope params) (← s.expand scope) (← body.expand scope) ::
      (← expandCommands scope n rest)
  | scope, n, .assertion f :: rest => do
    return .assertion (← f.expand scope) :: (← expandCommands scope n rest)
  | scope, n, c :: rest => do return c :: (← expandCommands scope n rest)

def Command.bindsSort : Command → Bool
  | .declareSort .. | .defineSort .. | .declareDatatypes .. => true
  | _ => false

/-- The commands with every sort symbol of the file replaced. A file that has none
is left as it is. -/
def expandSorts (cs : List Command) : Option (List Command) :=
  if cs.any Command.bindsSort then expandCommands [] 0 cs else some cs

end Syntax
end Noesis.SmtLib
