import Noesis.Sexp

/-!
# What the assumptions of a proof file mean

This is a definition, not a reader. It says what value each expression of the
text has, given a model and a value for each declared constant. It builds no
term and substitutes nothing. A bound name is looked up in an environment, so a
binder cannot capture anything.

A checker's `correct` is about the proof's assumptions, so only the commands
that bear on them are given a meaning here: `declare-const`, `define` and
`assume`. Steps are skipped. If a reader misreads a step, the checker checks a
different proof of the same assumptions, and its verdict about those
assumptions still holds.

The first fragment covers atoms (symbols, quoted symbols and numerals),
application, `let`, `forall` and `exists`. It leaves out overloading, indexed
identifiers, `(_ f a)`, attributes, datatypes and string literals.

**Names are scoped lexically here, as in SMT-LIB, and a CPC proof does not
scope them that way.** A proof is a Eunoia file. In Eunoia, a variable is its
name and its type, a `define` captures the variables of its arguments, a
variable may be written `(@var "x" Int)`, and a proof has no `let`. Where the two
differ, this file gives SMT-LIB's reading. `docs/spec.md` lists the cases,
measured against ethos. Its expression part is a start on the SMT-LIB
definition.
-/

namespace Noesis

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
    if c.isDigit ∨ c = ':' ∨ c = '"' ∨ a ∈ reservedWords then none else some a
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

/-! ## What the caller supplies -/

/--
What the signature and its model supply. The definitions below decide only which
value each name in the text stands for. What the operators mean belongs to the
model.
-/
structure Model where
  /-- The values a term can have. -/
  Val : Type
  /-- The sorts. -/
  Ty : Type
  /-- The sort that a sort expression of the text denotes, such as `Int`. -/
  sort : Sexp → Option Ty
  /-- `inSort s v`: `v` is a value of sort `s`. -/
  inSort : Ty → Val → Prop
  /--
  The Boolean value of a proposition. In a real model this is classical, as in
  logos's: a quantifier's value is whether a value of the right sort exists, and
  nothing computes that.
  -/
  bool : Prop → Val
  /-- The value of a numeral. -/
  numeral : Nat → Option Val
  /--
  The signature's operators, given the values of all their arguments at once.
  `(or a b c)` is one application of `or` to three values, as SMT-LIB writes it.
  How a calculus nests it, such as `(or a (or b (or c false)))`, is a fact the
  calculus proves about its operator. It is not part of this definition.
  -/
  op : String → Option (List Val → Option Val)
  /-- Apply the value of a declared function to its arguments. -/
  apply : Val → List Val → Option Val

variable (M : Model)

/-- What a name stands for: a value, or a defined function of some arity. -/
inductive Entry where
  | val (v : M.Val)
  | fn (arity : Nat) (f : List M.Val → Option M.Val)

/-- What every name in scope stands for. -/
def Env := String → Option (Entry M)

variable {M}

def Env.empty : Env M := fun _ => none

/-- `ρ` with `x` now standing for `e`. Any outer `x` is hidden, not changed. -/
def Env.bind (ρ : Env M) (x : String) (e : Entry M) : Env M :=
  fun y => if y = x then some e else ρ y

/-- `ρ` with each name bound to its value, in order. -/
def Env.bindAll (ρ : Env M) : List (String × M.Val) → Env M
  | [] => ρ
  | (x, v) :: rest => (ρ.bind x (.val v)).bindAll rest

variable (M)

/-- The truth of a proposition, as a value. -/
abbrev Model.true : M.Val := M.bool True

/-! ## Expressions -/

/-- The value of an atom: a numeral, a name in scope, or a constant of the signature. -/
def denoteAtom (ρ : Env M) (a : String) : Option M.Val :=
  match numeralValue a with
  | some n => M.numeral n
  | none => do
    let x ← symbolName a
    match ρ x with
    | some (.val v) => some v
    | some (.fn 0 f) => f []
    | some (.fn _ _) => none
    | none => do let c ← M.op x; c []

/--
Apply the name `f` to argument values. A name in scope hides an operator of the
signature that has the same name.
-/
def applyName (ρ : Env M) (f : String) (args : List M.Val) : Option M.Val := do
  let x ← symbolName f
  match ρ x with
  | some (.val v) => M.apply v args
  | some (.fn n g) => if args.length = n then g args else none
  | none => do let o ← M.op x; o args

/--
A quantifier over `vars`, one variable at a time:
`(forall ((x S) (y T)) b)` means `(forall ((x S)) (forall ((y T)) b))`.
`body` gives the value of the body in an environment.

This is where nothing is substituted. The body is read with `x` bound to a
value. It is not read with something put in place of `x`.
-/
def quantify (universal : Bool) (body : Env M → Option M.Val) :
    Env M → List Sexp → Option M.Val
  | ρ, [] => body ρ
  | ρ, .expr [.atom x, s] :: rest => do
    let name ← symbolName x
    let ty ← M.sort s
    let holds := fun v => quantify universal body (ρ.bind name (.val v)) rest = some M.true
    if universal then some (M.bool (∀ v, M.inSort ty v → holds v))
    else some (M.bool (∃ v, M.inSort ty v ∧ holds v))
  | _, _ => none

mutual

/-- The value of an expression in the environment `ρ`, if it has one. -/
def denote : Env M → Sexp → Option M.Val
  | ρ, .atom a => denoteAtom M ρ a
  | ρ, .expr [.atom "let", .expr bindings, body] => do
    -- Every value is read in the outer environment, `ρ`: SMT-LIB's `let` is parallel.
    let values ← denoteBindings ρ bindings
    denote (ρ.bindAll values) body
  | ρ, .expr [.atom "forall", .expr vars, body] =>
    quantify M true (fun ρ' => denote ρ' body) ρ vars
  | ρ, .expr [.atom "exists", .expr vars, body] =>
    quantify M false (fun ρ' => denote ρ' body) ρ vars
  | ρ, .expr (.atom f :: args) => do
    let values ← denoteList ρ args
    applyName M ρ f values
  | _, _ => none

/-- The values of a list of expressions, all in `ρ`. -/
def denoteList : Env M → List Sexp → Option (List M.Val)
  | _, [] => some []
  | ρ, s :: ss => do
    let v ← denote ρ s
    let vs ← denoteList ρ ss
    some (v :: vs)

/-- The bindings of a `let`, each value read in `ρ`. -/
def denoteBindings : Env M → List Sexp → Option (List (String × M.Val))
  | _, [] => some []
  | ρ, .expr [.atom y, e] :: rest => do
    let name ← symbolName y
    let v ← denote ρ e
    let vs ← denoteBindings ρ rest
    some ((name, v) :: vs)
  | _, _ => none

end

/-! ## Proof files -/

/-- The names of a `define`'s parameters. Their sorts are not used. -/
def paramNames : List Sexp → Option (List String)
  | [] => some []
  | .expr [.atom y, _] :: rest => do
    let name ← symbolName y
    let names ← paramNames rest
    some (name :: names)
  | _ => none

/-- What a proof file says under one interpretation of its declared constants. -/
structure Reading where
  /-- Every declared constant has a value of its declared sort. -/
  sorted : Prop
  /-- The value of each assumption, in order. -/
  assumptions : List M.Val

/--
The meaning of a proof file. `I` gives each declared constant its value.

- `(declare-const x S)` brings `x` into scope, standing for `I x`.
- `(define f ((y S) ...) body)` brings `f` into scope, standing for a function
  of its arguments. The function reads `body` in the scope where the `define` is
  written, with the parameters bound. Eunoia agrees about the body's free
  symbols. It does not agree about variables: a Eunoia `define` lets a binder
  in `body` capture a variable of an argument, and this one does not.
- `(assume @p F)` contributes the value of `F`.
- `step`, `assume-push` and `step-pop` are skipped.

A name is declared or defined at most once. Overloading belongs to a later
fragment.
-/
def fileMeaning (I : String → M.Val) : Env M → List Sexp → Option (Reading M)
  | _, [] => some ⟨True, []⟩
  | ρ, .expr [.atom "declare-const", .atom x, s] :: rest => do
    let name ← symbolName x
    if (ρ name).isSome then none else
    let ty ← M.sort s
    let r ← fileMeaning I (ρ.bind name (.val (I name))) rest
    some { r with sorted := M.inSort ty (I name) ∧ r.sorted }
  | ρ, .expr [.atom "define", .atom f, .expr params, body] :: rest => do
    let name ← symbolName f
    if (ρ name).isSome then none else
    let names ← paramNames params
    let g := fun args =>
      if args.length = names.length then denote M (ρ.bindAll (names.zip args)) body else none
    fileMeaning I (ρ.bind name (.fn names.length g)) rest
  | ρ, .expr [.atom "assume", .atom _, F] :: rest => do
    let v ← denote M ρ F
    let r ← fileMeaning I ρ rest
    some { r with assumptions := v :: r.assumptions }
  | ρ, .expr (.atom c :: _) :: rest =>
    if c ∈ ["step", "assume-push", "step-pop"] then fileMeaning I ρ rest else none
  | _, _ => none

/--
Some interpretation, with every constant of its declared sort, makes every
assumption true.
-/
def Satisfiable (file : List Sexp) : Prop :=
  ∃ I r, fileMeaning M I .empty file = some r ∧ r.sorted ∧ ∀ v ∈ r.assumptions, v = M.true

/--
What a checker's `correct` on a proof should mean, with no parser in the
statement: the file has a meaning, and its assumptions cannot all hold. The first
conjunct stops a file that means nothing from counting as refuted.
-/
def Refuted (file : List Sexp) : Prop :=
  (∀ I, (fileMeaning M I .empty file).isSome) ∧ ¬ Satisfiable M file

end Noesis
