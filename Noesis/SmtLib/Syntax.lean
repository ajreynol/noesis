import Noesis.Sexp

/-!
# Concrete SMT-LIB syntax

Our fragment of [SMT-LIB 2.7, Appendix B](https://smt-lib.org/papers/smt-lib-reference-v2.7-r2025-07-07.pdf#page=102).
The input is already tokenized and bracketed by `Lexer.Reads .proof`.
The equations below are the grammar.
They check the nonempty repetitions marked `+` and keep symbol spellings,
including bars. Name resolution, sorts of terms and values come later.

```bnf
sort       ::= symbol | (symbol sort+)
sorted-var ::= (symbol sort)
binding    ::= (symbol term)
term       ::= numeral | symbol | (symbol term+)
             | (let (binding+) term)
             | (forall (sorted-var+) term) | (exists (sorted-var+) term)
prelude    ::= (declare-const symbol sort) | (declare-fun symbol (sort*) sort)
             | (define-fun symbol (sorted-var*) sort term) | (assert term)
             | (set-logic symbol) | (set-info keyword sexpr?) | (set-option keyword sexpr)
command    ::= prelude | (check-sat) | (exit)
problem    ::= prelude* (check-sat) sexpr*
```

Metadata values are opaque. The problem ends at its first check-sat. A consumer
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

namespace Syntax

inductive SortExpr where
  | name (x : String)
  | app (x : String) (args : List SortExpr)
  deriving Repr

abbrev SortedVar := String × SortExpr

inductive Expr where
  | atom (a : String)
  | app (f : String) (args : List Expr)
  | letE (bindings : List (String × Expr)) (body : Expr)
  | forallE (vars : List SortedVar) (body : Expr)
  | existsE (vars : List SortedVar) (body : Expr)
  deriving Repr

inductive Command where
  | declareConst (x : String) (ty : SortExpr)
  | declareFun (x : String) (args : List SortExpr) (result : SortExpr)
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

def SortExpr.toSexps : List SortExpr → List Sexp
  | [] => []
  | s :: ss => s.toSexp :: toSexps ss

end

def symbol (a : String) : Option String :=
  if (symbolName a).isSome then some a else none

mutual

def sort : Sexp → Option SortExpr
  | .atom a => .name <$> symbol a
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
    if (numeralValue a).isSome || (symbolName a).isSome then some (.atom a) else none
  | .expr [.atom "let", .expr (b :: bs), body] => do
    return .letE (← bindings (b :: bs)) (← term body)
  | .expr [.atom "forall", .expr (v :: vs), body] => do
    return .forallE (← (v :: vs).mapM sortedVar) (← term body)
  | .expr [.atom "exists", .expr (v :: vs), body] => do
    return .existsE (← (v :: vs).mapM sortedVar) (← term body)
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

def command : Sexp → Option Command
  | .expr [.atom "declare-const", .atom x, s] => do return .declareConst (← symbol x) (← sort s)
  | .expr [.atom "declare-fun", .atom x, .expr args, s] => do
    return .declareFun (← symbol x) (← sorts args) (← sort s)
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

end Syntax
end Noesis.SmtLib
