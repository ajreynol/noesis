import Noesis.Proof.Lexer
import Noesis.SmtLib

/-!
# The Boolean and integer fragment of cvc5's parser

This models cvc5 a307c0f79e in its default parsing mode, before solving.
An application is checked against the sorts of all its arguments before it
becomes a variadic term, a fold, or a chain.
-/

namespace Noesis.Cvc5

inductive BaseSort where
  | bool | int
  deriving DecidableEq, BEq, Repr

def BaseSort.name : BaseSort → String
  | .bool => "Bool"
  | .int => "Int"

def readSort : Sexp → Option BaseSort
  | .atom "Bool" | .atom "|Bool|" => some .bool
  | .atom "Int" | .atom "|Int|" => some .int
  | _ => none

structure Logic where
  integers : Bool
  functions : Bool

def readLogic : String → Option Logic
  | "QF_UF" => some ⟨false, true⟩
  | "QF_LIA" | "QF_NIA" => some ⟨true, false⟩
  | "QF_UFLIA" | "QF_UFNIA" => some ⟨true, true⟩
  | _ => none

structure Decl where
  name : String
  domain : List BaseSort
  range : BaseSort
  deriving DecidableEq, BEq, Repr

/-- The cvc5 kinds used after arity resolution. Comparisons are binary. -/
inductive Kind where
  | not | neg | and | or | implies | add | mult | sub | eq | distinct | lt | le | gt | ge
  deriving DecidableEq, BEq, Repr

def Kind.symbol : Kind → String
  | .not => "not" | .and => "and" | .or => "or" | .implies => "=>"
  | .neg | .sub => "-" | .add => "+" | .mult => "*"
  | .eq => "=" | .distinct => "distinct"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def Kind.name : Kind → String
  | .not => "NOT" | .neg => "NEG" | .and => "AND" | .or => "OR" | .implies => "IMPLIES"
  | .add => "ADD" | .mult => "MULT" | .sub => "SUB" | .eq => "EQUAL" | .distinct => "DISTINCT"
  | .lt => "LT" | .le => "LEQ" | .gt => "GT" | .ge => "GEQ"

def Kind.sort : Kind → BaseSort
  | .add | .mult | .sub | .neg => .int
  | _ => .bool

def Kind.ofSymbol : String → Option Kind
  | "not" => some .not | "and" => some .and | "or" => some .or | "=>" => some .implies
  | "+" => some .add | "*" => some .mult | "-" => some .sub
  | "=" => some .eq | "distinct" => some .distinct
  | "<" => some .lt | "<=" => some .le | ">" => some .gt | ">=" => some .ge
  | _ => none

inductive Expr where
  | bool (value : Bool)
  | numeral (value : Nat)
  | constant (decl : Decl)
  | call (decl : Decl) (args : List Expr)
  | app (kind : Kind) (args : List Expr)
  deriving Repr

def Expr.sort : Expr → BaseSort
  | .bool _ => .bool
  | .numeral _ => .int
  | .constant d | .call d _ => d.range
  | .app k _ => k.sort

private def binary (node : Kind → List α → α) (k : Kind) (a b : α) : α := node k [a, b]

private def rightAssoc (node : Kind → List α → α) (k : Kind) (a : α) : List α → α
  | [] => a
  | b :: bs => binary node k a (rightAssoc node k b bs)

private def chain (node : Kind → List α → α) (k : Kind) (a : α) : List α → List α
  | [] => []
  | b :: bs => binary node k a b :: chain node k b bs

/-- The arity rules applied to already resolved arguments. This is also used
    with argument values to state what the surface operators mean. -/
def shapeWith (node : Kind → List α → α) (k : Kind) (args : List α) : α :=
  match k, args with
  | .and, [a] | .or, [a] => a
  | .sub, [a] => node .neg [a]
  | .sub, a :: rest => rest.foldl (binary node .sub) a
  | .implies, a :: rest => rightAssoc node .implies a rest
  | .eq, a :: b :: c :: rest => node .and (chain node .eq a (b :: c :: rest))
  | .lt, a :: b :: c :: rest => node .and (chain node .lt a (b :: c :: rest))
  | .le, a :: b :: c :: rest => node .and (chain node .le a (b :: c :: rest))
  | .gt, a :: b :: c :: rest => node .and (chain node .gt a (b :: c :: rest))
  | .ge, a :: b :: c :: rest => node .and (chain node .ge a (b :: c :: rest))
  | _, _ => node k args

def shape : Kind → List Expr → Expr := shapeWith Expr.app

theorem map_shapeWith {A : Kind → List α → α} {B : Kind → List β → β} (f : α → β)
    (h : ∀ k xs, f (A k xs) = B k (xs.map f)) (k : Kind) (xs : List α) :
    f (shapeWith A k xs) = shapeWith B k (xs.map f) := by
  have binMap (k : Kind) (x y : α) :
      f (binary A k x y) = binary B k (f x) (f y) := h k [x, y]
  have leftMap (k : Kind) (x : α) (xs : List α) :
      f (xs.foldl (binary A k) x) = (xs.map f).foldl (binary B k) (f x) :=
    (List.foldl_map_hom (fun x y => (binMap k x y).symm)).symm
  have rightMap (k : Kind) (xs : List α) (x : α) :
      f (rightAssoc A k x xs) = rightAssoc B k (f x) (xs.map f) := by
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih => simp only [rightAssoc, List.map_cons, binMap, ih]
  have chainMap (k : Kind) (xs : List α) (x : α) :
      (chain A k x xs).map f = chain B k (f x) (xs.map f) := by
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih => simp only [chain, List.map_cons, binMap, ih]
  match xs with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ =>
    cases k <;> simp only [shapeWith, h, List.map_nil, List.map_cons, leftMap, rightMap,
      chainMap, List.foldl_nil, List.foldl_cons, rightAssoc, chain, binMap]

def Logic.hasKind (logic : Logic) : Kind → Bool
  | .add | .mult | .sub | .neg | .lt | .le | .gt | .ge => logic.integers
  | _ => true

/-- Unary and/or are aliases in default parsing mode, independently of the
    operand's sort. The assertion command still requires a Boolean. -/
def checkArguments (k : Kind) (sorts : List BaseSort) : Bool :=
  let all := fun s => sorts.all (· == s)
  match k, sorts with
  | .not, [.bool] => true
  | .and, [_] | .or, [_] => true
  | .and, _ :: _ :: _ | .or, _ :: _ :: _ | .implies, _ :: _ :: _ => all .bool
  | .sub, _ :: _ => all .int
  | .add, _ :: _ :: _ | .mult, _ :: _ :: _
  | .lt, _ :: _ :: _ | .le, _ :: _ :: _ | .gt, _ :: _ :: _ | .ge, _ :: _ :: _ => all .int
  | .eq, a :: _ :: _ | .distinct, a :: _ :: _ => all a
  | _, _ => false

def readSymbol (atom : String) : Option String := do
  let name ← SmtLib.symbolName atom
  let initial := fun c : Char => c.isAlpha || "~!@$%^&*_-+=<>.?/".contains c
  if atom.startsWith "|" then
    if name.toList.all (fun c => c != '\\' && c != '|') then some name else none
  else
    match name.toList with
    | c :: rest =>
      if initial c && rest.all (fun d => initial d || d.isDigit) then some name else none
    | [] => none

inductive Binding where
  | global (decl : Decl)
  | localExpr (expr : Expr)

abbrev Env := List (String × Binding)

def readAtom (env : Env) (a : String) : Option Expr :=
  match SmtLib.numeralValue a with
  | some n => some (.numeral n)
  | none => do
    let name ← readSymbol a
    match env.lookup name with
    | some (.global d) => if d.domain.isEmpty then some (.constant d) else none
    | some (.localExpr t) => some t
    | none =>
      match name with
      | "true" => some (.bool true)
      | "false" => some (.bool false)
      | _ => none

theorem readSymbol_sound {a x : String} (h : readSymbol a = some x) :
    SmtLib.symbolName a = some x := by
  unfold readSymbol at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨name, hn, h⟩ := h
  have he : name = x := by
    split at h
    · split at h <;> simp_all
    · split at h
      · split at h <;> simp_all
      · contradiction
  simpa [he] using hn

def applyName (logic : Logic) (env : Env) (f : String) (args : List Expr) : Option Expr := do
  let name ← readSymbol f
  let sorts := args.map Expr.sort
  match env.lookup name with
  | some (.global d) =>
    if d.domain == sorts && !args.isEmpty then some (.call d args) else none
  | some (.localExpr _) => none
  | none =>
    let k ← Kind.ofSymbol name
    if logic.hasKind k && checkArguments k sorts then some (shape k args) else none

mutual

def readExpr (logic : Logic) (env : Env) : Sexp → Option Expr
  | .atom a => readAtom env a
  | .expr [.atom "let", .expr bindings, body] => do
    let bs ← readBindings logic env bindings
    if !bs.isEmpty then
      readExpr logic (bs.reverse ++ env) body
    else none
  | .expr (.atom f :: args) => do
    let ts ← readExprs logic env args
    applyName logic env f ts
  | _ => none

def readExprs (logic : Logic) (env : Env) : List Sexp → Option (List Expr)
  | [] => some []
  | a :: as => do
    return (← readExpr logic env a) :: (← readExprs logic env as)

def readBindings (logic : Logic) (env : Env) : List Sexp → Option Env
  | [] => some []
  | .expr [.atom a, e] :: rest => do
    let name ← readSymbol a
    let value ← readExpr logic env e
    return (name, .localExpr value) :: (← readBindings logic env rest)
  | _ => none

end

structure Script where
  declarations : List Decl
  assertions : List Expr
  deriving Repr

def declare (logic : Logic) (env : Env) (symbol : String) (args : List Sexp)
    (result : Sexp) : Option Decl := do
  let name ← readSymbol symbol
  let domain ← args.mapM readSort
  let range ← readSort result
  if (env.lookup name).isSome || name == "true" || name == "false" ||
      ((Kind.ofSymbol name).any logic.hasKind) ||
      (!logic.integers && (range == .int || domain.contains .int)) ||
      (!domain.isEmpty && !logic.functions) then none
  else some ⟨name, domain, range⟩

def readCommands (logic : Logic) (env : Env) : List Sexp → Option Script
  | [.expr [.atom "check-sat"]] | [.expr [.atom "check-sat"], .expr [.atom "exit"]] =>
    some ⟨[], []⟩
  | .expr [.atom "declare-const", .atom x, s] :: rest => do
    let d ← declare logic env x [] s
    let p ← readCommands logic ((d.name, .global d) :: env) rest
    return { p with declarations := d :: p.declarations }
  | .expr [.atom "declare-fun", .atom x, .expr args, s] :: rest => do
    let d ← declare logic env x args s
    let p ← readCommands logic ((d.name, .global d) :: env) rest
    return { p with declarations := d :: p.declarations }
  | .expr [.atom "assert", expr] :: rest => do
    let t ← readExpr logic env expr
    if t.sort != .bool then none else
    let p ← readCommands logic env rest
    return { p with assertions := t :: p.assertions }
  | .expr [.atom "set-info", .atom ":status", .atom status] :: rest =>
    if status ∈ ["sat", "unsat", "unknown"] then readCommands logic env rest else none
  | _ => none

def readScript : List Sexp → Option Script
  | .expr [.atom "set-logic", .atom name] :: rest => do
    let logic ← readLogic name
    readCommands logic [] rest
  | _ => none

def readText (text : String) : Option Script :=
  (Lexer.readText .proof text).bind readScript

/-- A structural dump for comparison with cvc5's public Term API. -/
private def node (kind sort : String) (children : List String) : String :=
  "(" ++ String.intercalate " " (kind :: sort :: children) ++ ")"

private def showDecl (d : Decl) : String :=
  if d.domain.isEmpty then node "CONSTANT" d.range.name [reprStr d.name]
  else
    let sort := "(-> " ++ String.intercalate " " ((d.domain ++ [d.range]).map BaseSort.name) ++ ")"
    node "CONSTANT" sort [reprStr d.name]

mutual

def showExpr : Expr → String
  | .bool b => node "CONST_BOOLEAN" "Bool" [toString b]
  | .numeral n => node "CONST_INTEGER" "Int" [toString n]
  | .constant d => showDecl d
  | .call d args => node "APPLY_UF" d.range.name (showDecl d :: showExprs args)
  | .app k args => node k.name k.sort.name (showExprs args)

def showExprs : List Expr → List String
  | [] => []
  | e :: es => showExpr e :: showExprs es

end

end Noesis.Cvc5
