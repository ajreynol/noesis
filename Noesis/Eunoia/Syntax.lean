import Noesis.Sexp

/-!
# Concrete Eunoia syntax

See [Full syntax for Eunoia commands](https://github.com/cvc5/ethos/blob/e13c7a42/user_manual.md?plain=1#L2240-L2321)
in the Ethos manual. In our fragment, signatures and proofs share terms and
parameters. They have different command grammars and
use the signature and proof lexicons respectively. The equations here operate
on already tokenized s-expressions, with no signature, types or model in scope.

```bnf
term        ::= atom | application
application ::= (head term+) | (_ term term*) | (application term*)
              | (eo::define (binding*) term) | (as term term)
binding     ::= (symbol term)
param       ::= (param-name term attr*)
param-name  ::= symbol | as
attr        ::= keyword term?
```

An atom is any token apart from parentheses, keywords, `_` and `!`. The
elaborator interprets literals. A head is a symbol other than bare `eo::define`.
The expression-headed case includes the variable list in
`(forall ((x T)) body)`. Whether to bind those
variables depends on the head's declaration. We preserve the grouping until
elaboration. The explicit application, ascription and local definition forms
occur in CPC signatures. Ascriptions have syntax only in this fragment.
-/

namespace Noesis.Eunoia

/-- Words that are not symbols when written without bars. -/
def reservedWords : List String := ["_", "!", "as"]

/--
The symbol an atom names, if it names one. `|x|` and `x` are the same symbol.
An atom that begins with a digit, a quote, a colon, a `#`, or a minus sign and a
digit is a literal or a keyword.
-/
def symbolName (a : String) : Option String :=
  match a.toList with
  | '|' :: rest =>
    match rest.reverse with
    | '|' :: inner => some (String.ofList inner.reverse)
    | _ => none
  | '-' :: c :: _ => if c.isDigit then none else some a
  | c :: _ =>
    if c.isDigit ∨ c = ':' ∨ c = '"' ∨ c = '#' ∨ a ∈ reservedWords then none else some a
  | [] => none

namespace Syntax

inductive Expr where
  | atom (a : String)
  | call (head : String) (args : List Expr)
  | explicit (f : Expr) (args : List Expr)
  | compound (items : List Expr)
  | localDef (bindings : List (String × Expr)) (body : Expr)
  | ascribe (term type : Expr)
  deriving Repr

/-- Keep the spelling. Elaboration resolves the name in its scope. -/
def symbol (a : String) : Option String :=
  if (symbolName a).isSome then some a else none

mutual

def term : Sexp → Option Expr
  | .atom a => if a.startsWith ":" || a == "_" || a == "!" then none else some (.atom a)
  | .expr [.atom "eo::define", .expr bs, body] => do
    return .localDef (← bindings bs) (← term body)
  | .expr (.atom "eo::define" :: _) => none
  | .expr [.atom "as", t, ty] => do return .ascribe (← term t) (← term ty)
  | .expr (.atom "_" :: f :: args) => do return .explicit (← term f) (← terms args)
  | .expr (.atom h :: a :: args) => do return .call (← symbol h) (← terms (a :: args))
  | .expr (.expr f :: args) => .compound <$> terms (.expr f :: args)
  | _ => none

def terms : List Sexp → Option (List Expr)
  | [] => some []
  | s :: ss => do return (← term s) :: (← terms ss)

def bindings : List Sexp → Option (List (String × Expr))
  | [] => some []
  | .expr [.atom x, e] :: bs => do return (← symbol x, ← term e) :: (← bindings bs)
  | _ => none

end

abbrev Attribute := String × Option Expr

def attributes : List Sexp → Option (List Attribute)
  | [] => some []
  | .atom k :: rest => do
    if !k.startsWith ":" then none else
    match rest with
    | [] => some [(k, none)]
    | v :: vs =>
      if let .atom a := v then
        if a.startsWith ":" then return (k, none) :: (← attributes (v :: vs))
      return (k, some (← term v)) :: (← attributes vs)
  | _ => none

structure Param where
  name : String
  type : Expr
  attrs : List Attribute
  deriving Repr

/-- Three CPC programs use `as` as a parameter name. Elaboration still
leaves these list parameters outside the supported fragment. -/
def param : Sexp → Option Param
  | .expr (.atom x :: ty :: attrs) => do
    let name ← if x == "as" then some x else symbol x
    return ⟨name, ← term ty, ← attributes attrs⟩
  | _ => none

/-! ## Signatures

```bnf
signature ::= declaration*
declaration ::= (declare-const symbol term attr*)
              | (declare-parameterized-const symbol (param*) term attr*)
              | (declare-consts literal-category term)
              | (define symbol (param*) term attr*)
              | (program symbol (param*) :signature (term+) term cases?)
              | (declare-rule symbol (param*) rule)
cases ::= ((term term)*)
rule  ::= [:assumption term] [premises] [:args (term*)]
          [:requires ((term term)*)] (:conclusion | :conclusion-explicit) term attr*
premises ::= :premises (term*) | :premise-list term term
```
-/

inductive Premises where
  | simple (items : List Expr)
  | list (item op : Expr)
  deriving Repr

structure Rule where
  assumption : Option Expr
  premises : Option Premises
  args : List Expr
  requires : List (Expr × Expr)
  explicit : Bool
  conclusion : Expr
  attrs : List Attribute
  deriving Repr

inductive Declaration where
  | const (x : String) (ty : Expr) (attrs : List Attribute)
  | parameterized (x : String) (ps : List Param) (ty : Expr) (attrs : List Attribute)
  | literals (category : String) (ty : Expr)
  | define (x : String) (ps : List Param) (body : Expr) (attrs : List Attribute)
  | program (x : String) (ps : List Param) (args : List Expr) (result : Expr)
      (cases : Option (List (Expr × Expr)))
  | rule (x : String) (ps : List Param) (rule : Rule)
  deriving Repr

def pair : Sexp → Option (Expr × Expr)
  | .expr [a, b] => do return (← term a, ← term b)
  | _ => none

def arguments : List Sexp → Option (List Expr × List Sexp)
  | .atom ":args" :: .expr args :: rest => do return (← terms args, rest)
  | rest => some ([], rest)

def rule (fields : List Sexp) : Option Rule := do
  let (assumption, fields) ← match fields with
    | .atom ":assumption" :: a :: rest => do pure (some (← term a), rest)
    | rest => some (none, rest)
  let (premises, fields) ← match fields with
    | .atom ":premises" :: .expr ps :: rest => do pure (some (Premises.simple (← terms ps)), rest)
    | .atom ":premise-list" :: p :: op :: rest => do
      pure (some (Premises.list (← term p) (← term op)), rest)
    | rest => some (none, rest)
  let (args, fields) ← arguments fields
  let (reqs, fields) ← match fields with
    | .atom ":requires" :: .expr rs :: rest => do pure (← rs.mapM pair, rest)
    | rest => some ([], rest)
  let .atom k :: c :: attrs := fields | none
  if k ∉ [":conclusion", ":conclusion-explicit"] then none else
  return ⟨assumption, premises, args, reqs, k == ":conclusion-explicit", ← term c, ← attributes attrs⟩

def declaration : Sexp → Option Declaration
  | .expr (.atom "declare-const" :: .atom x :: ty :: attrs) => do
    return .const (← symbol x) (← term ty) (← attributes attrs)
  | .expr (.atom "declare-parameterized-const" :: .atom x :: .expr ps :: ty :: attrs) => do
    return .parameterized (← symbol x) (← ps.mapM param) (← term ty) (← attributes attrs)
  | .expr [.atom "declare-consts", .atom cat, ty] => do
    if cat ∈ ["<numeral>", "<rational>", "<decimal>", "<binary>", "<hexadecimal>", "<string>"]
      then return .literals cat (← term ty)
      else none
  | .expr (.atom "define" :: .atom x :: .expr ps :: body :: attrs) => do
    return .define (← symbol x) (← ps.mapM param) (← term body) (← attributes attrs)
  | .expr (.atom "program" :: .atom x :: .expr ps :: .atom ":signature" ::
      .expr (a :: args) :: ret :: tail) => do
    let cases ← match tail with
      | [] => some none
      | [.expr cs] => some <$> cs.mapM pair
      | _ => none
    return .program (← symbol x) (← ps.mapM param) (← terms (a :: args)) (← term ret) cases
  | .expr (.atom "declare-rule" :: .atom x :: .expr ps :: fields) => do
    return .rule (← symbol x) (← ps.mapM param) (← rule fields)
  | _ => none

def signature (xs : List Sexp) : Option (List Declaration) := xs.mapM declaration

/-! ## Proofs

```bnf
proof   ::= command*
command ::= (declare-const symbol term) | (define symbol (param*) term attr*)
          | (assume symbol term) | (assume-push symbol term)
          | (step inference) | (step-pop inference)
          | (include string) | (reference string term?)
inference ::= symbol term? :rule symbol [:premises (term*)] [:args (term*)]
```

Standalone proofs exclude include and reference. A proof checker supplies the
interpretation of an inference. Even a skipped inference has to have this syntax.
-/

structure Inference where
  label : String
  conclusion : Option Expr
  rule : String
  premises : List Expr
  args : List Expr
  deriving Repr

inductive Command where
  | declareConst (x : String) (ty : Expr)
  | define (x : String) (ps : List Param) (body : Expr) (attrs : List Attribute)
  | assume (label : String) (formula : Expr)
  | assumePush (label : String) (formula : Expr)
  | step (inference : Inference)
  | stepPop (inference : Inference)
  | includeFile (file : String)
  | reference (file : String) (transform : Option Expr)
  deriving Repr

def inference (label : String) (fields : List Sexp) : Option Inference := do
  let (conclusion, r, fields) ← match fields with
    | .atom ":rule" :: .atom r :: rest => some (none, r, rest)
    | c :: .atom ":rule" :: .atom r :: rest => do pure (some (← term c), r, rest)
    | _ => none
  let (ps, fields) ← match fields with
    | .atom ":premises" :: .expr ps :: rest => do pure (← terms ps, rest)
    | rest => some ([], rest)
  let (args, []) ← arguments fields | none
  return ⟨← symbol label, conclusion, ← symbol r, ps, args⟩

def fileName (p : String) : Option String :=
  if p.startsWith "\"" && p.endsWith "\"" && p.length ≥ 2 then some p else none

def command : Sexp → Option Command
  | .expr [.atom "declare-const", .atom x, ty] => do return .declareConst (← symbol x) (← term ty)
  | .expr (.atom "define" :: .atom x :: .expr ps :: body :: attrs) => do
    return .define (← symbol x) (← ps.mapM param) (← term body) (← attributes attrs)
  | .expr [.atom "assume", .atom l, f] => do return .assume (← symbol l) (← term f)
  | .expr [.atom "assume-push", .atom l, f] => do return .assumePush (← symbol l) (← term f)
  | .expr (.atom "step" :: .atom l :: fields) => .step <$> inference l fields
  | .expr (.atom "step-pop" :: .atom l :: fields) => .stepPop <$> inference l fields
  | .expr [.atom "include", .atom p] => .includeFile <$> fileName p
  | .expr [.atom "reference", .atom p] => do return .reference (← fileName p) none
  | .expr [.atom "reference", .atom p, t] => do return .reference (← fileName p) (some (← term t))
  | _ => none

def proof (xs : List Sexp) : Option (List Command) := xs.mapM command

def standalone (cmds : List Command) : Bool :=
  cmds.all fun
    | .includeFile _ | .reference .. => false
    | _ => true

end Syntax
end Noesis.Eunoia
