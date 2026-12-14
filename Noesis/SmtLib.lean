import Noesis.Model

/-!
# What an SMT-LIB problem file means

This is a definition, not a parser. It says what value each expression of the
text has, given a model and a value for each declared symbol. It builds no term
and substitutes nothing. A bound name is looked up in an environment, so a
binder cannot capture anything.

A problem file asks whether its assertions can all hold. So the commands given a
meaning here are the ones that bear on that: declarations, `define-fun`,
`assert` and `check-sat`. Commands after the first `check-sat` are not part of
the problem. SMT-LIB allows more than one `check-sat`, and ethos and kairos
refuse a file that has more. A parser may refuse that too.

The first fragment covers atoms (symbols, quoted symbols and numerals),
application, `let`, `forall` and `exists`. It leaves out overloading, indexed
identifiers, `(_ f a)`, `!` and `as`, `define-sort`, datatypes and string
literals.

Names are scoped lexically, as SMT-LIB says. A CPC proof does not scope them that
way, and `Noesis.Eunoia` and `Noesis.Proof` give its meaning.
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
What the logic and its model supply: an SMT-LIB structure. The definitions below
decide only which value each name in the text stands for. What the operators
mean belongs to the structure. `Structure.ofSignature` builds the structure of a
model of a Eunoia signature, which is how a signature supplies one.
-/
structure Structure where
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
  The theory's operators, given the values of all their arguments at once.
  `(or a b c)` is one application of `or` to three values, as SMT-LIB writes it.
  How a calculus nests it, such as `(or a (or b (or c false)))`, is a fact the
  calculus proves about its operator. It is not part of this definition.
  -/
  op : String → Option (List Val → Option Val)
  /-- Apply the value of a declared function to its arguments. -/
  apply : Val → List Val → Option Val

variable (M : Structure)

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

/-- `ρ` with each name bound to its entry, in order. -/
def Env.bindEntries (ρ : Env M) : List (String × Entry M) → Env M
  | [] => ρ
  | (x, e) :: rest => (ρ.bind x e).bindEntries rest

variable (M)

/-- The truth of a proposition, as a value. -/
abbrev Structure.true : M.Val := M.bool True

/-! ## Expressions -/

/-- The value of an atom: a numeral, a name in scope, or a constant of the logic. -/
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
logic that has the same name.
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
    -- Every expression is read in the outer environment, `ρ`: SMT-LIB's `let` is parallel.
    let entries ← letBindings ρ bindings
    denote (ρ.bindEntries entries) body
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

/--
The bindings of a `let`. Each name stands for its expression, read in `ρ`, as a
`define-fun` with no parameters stands for its body: the value is worked out
where the name is used.

In SMT-LIB every term has a value, so whether a binding that is never used must
have one does not arise there. It arises here, where an operator may give no
value to a term that is not well sorted. A binding is read as substitution reads
it, so one that is not used does not matter. A quantifier's value does not
depend on its body having one, so a strict `let` would differ from substitution
even where the name is used: in `(let ((y e)) (forall ((x Int)) y))`.
-/
def letBindings : Env M → List Sexp → Option (List (String × Entry M))
  | _, [] => some []
  | ρ, .expr [.atom y, e] :: rest => do
    let name ← symbolName y
    let es ← letBindings ρ rest
    some ((name, .fn 0 fun _ => denote ρ e) :: es)
  | _, _ => none

end

/-! ## Problem files -/

/-- The names of a `define-fun`'s parameters. Their sorts are not used. -/
def paramNames : List Sexp → Option (List String)
  | [] => some []
  | .expr [.atom y, _] :: rest => do
    let name ← symbolName y
    let names ← paramNames rest
    some (name :: names)
  | _ => none

/-- The sorts of a list of sort expressions. -/
def sorts : List Sexp → Option (List M.Ty)
  | [] => some []
  | s :: rest => do
    let ty ← M.sort s
    let tys ← sorts rest
    some (ty :: tys)

/--
`f`, a value, is a function from arguments of sorts `args` to a value of sort
`result`.
-/
def hasFunctionSort (f : M.Val) (args : List M.Ty) (result : M.Ty) : Prop :=
  ∀ vs : List M.Val, vs.length = args.length → (∀ p ∈ args.zip vs, M.inSort p.1 p.2) →
    ∃ v, M.apply f vs = some v ∧ M.inSort result v

/-- What a problem file says under one interpretation of its declared symbols. -/
structure Reading where
  /-- Every declared symbol has a value of its declared sort. -/
  sorted : Prop
  /--
  The value of each assertion, in order, if it has one. Under an interpretation
  that gives a symbol a value outside its sort, an operator may have no value,
  and that does not take the file's meaning away.
  -/
  assertions : List (Option M.Val)

/-- Commands that do not bear on what the problem asks. -/
def skippedCommands : List String := ["set-logic", "set-info", "set-option"]

/--
The meaning of a problem file. `I` gives each declared symbol its value.

- `(declare-const x S)` and `(declare-fun x () S)` bring `x` into scope,
  standing for `I x`, a value of sort `S`.
- `(declare-fun f (S1 ... Sn) S)` brings `f` into scope, standing for `I f`, a
  function from those sorts to `S`.
- `(define-fun f ((y S) ...) S body)` brings `f` into scope, standing for a
  function of its arguments. The function reads `body` in the scope where the
  `define-fun` is written, with the parameters bound. Its sorts are not checked
  here: that is the parser's job.
- `(assert F)` contributes the value of `F`, if it has one.
- `(check-sat)` ends the problem.
- `set-logic`, `set-info` and `set-option` are skipped.

A file with no `check-sat` has no meaning, nor has one that declares a symbol of a
sort expression that denotes no sort. A name is declared or defined at most once.
-/
def problemMeaning (I : String → M.Val) : Env M → List Sexp → Option (Reading M)
  | _, [] => none
  | _, .expr [.atom "check-sat"] :: _ => some ⟨True, []⟩
  | ρ, .expr [.atom "declare-const", .atom x, s] :: rest => do
    let name ← symbolName x
    if (ρ name).isSome then none else
    let ty ← M.sort s
    let r ← problemMeaning I (ρ.bind name (.val (I name))) rest
    some { r with sorted := M.inSort ty (I name) ∧ r.sorted }
  | ρ, .expr [.atom "declare-fun", .atom x, .expr args, s] :: rest => do
    let name ← symbolName x
    if (ρ name).isSome then none else
    let tys ← sorts M args
    let ty ← M.sort s
    let r ← problemMeaning I (ρ.bind name (.val (I name))) rest
    let ok := if tys = [] then M.inSort ty (I name) else hasFunctionSort M (I name) tys ty
    some { r with sorted := ok ∧ r.sorted }
  | ρ, .expr [.atom "define-fun", .atom f, .expr params, _, body] :: rest => do
    let name ← symbolName f
    if (ρ name).isSome then none else
    let names ← paramNames params
    let g := fun args =>
      if args.length = names.length then denote M (ρ.bindAll (names.zip args)) body else none
    problemMeaning I (ρ.bind name (.fn names.length g)) rest
  | ρ, .expr [.atom "assert", F] :: rest => do
    let r ← problemMeaning I ρ rest
    some { r with assertions := denote M ρ F :: r.assertions }
  | ρ, .expr (.atom c :: _) :: rest =>
    if c ∈ skippedCommands then problemMeaning I ρ rest else none
  | _, _ => none

/--
Some interpretation, with every declared symbol of its declared sort, makes
every assertion true.
-/
def Satisfiable (problem : List Sexp) : Prop :=
  ∃ I r, problemMeaning M I .empty problem = some r ∧ r.sorted ∧
    ∀ v ∈ r.assertions, v = some M.true

/--
What a checker's `correct`, given this problem, should mean: the file has a
meaning, each assertion has a value under every interpretation that gives each
symbol a value of its sort, and the assertions cannot all hold. The first
conjunct stops a file that means nothing from counting as unsatisfiable.
-/
def Unsatisfiable (problem : List Sexp) : Prop :=
  (∀ I, ∃ r, problemMeaning M I .empty problem = some r ∧
    (r.sorted → ∀ v ∈ r.assertions, v.isSome)) ∧
  ¬ Satisfiable M problem

/-! ## The structure of a signature

The symbols an SMT-LIB problem can use, and their sorts, are a signature's: the
declarations and programs of a Eunoia file, such as `Cpc.eo`, read by
`Eunoia.elabSignature`. A sort expression such as `Int` or `(Array Int Int)`
denotes the sort of the type term the signature reads it as. A declared function
is applied one argument at a time, as a signature applies it. Its values, sorts
and Booleans are those of the model of the signature.

What the theory's operators mean, each applied to all of its arguments at once,
is SMT-LIB's own. The signature declares how it nests an operator, `(or a b c)`
as `(or a (or b (or c false)))` in CPC, but SMT-LIB does not require that of
`or`. So `op` stays a parameter, and `Problem.Link` states that the signature's
nesting gives it.
-/

/--
The SMT-LIB structure of a model `M` of the signature `sig`, with `op` giving the
theory's operators their meaning.
-/
abbrev Structure.ofSignature (M : Model) (sig : Eunoia.Scope)
    (op : String → Option (List M.Val → Option M.Val)) : Structure where
  Val := M.Val
  Ty := M.Ty
  sort s := (sig.readSort s).bind M.sort
  inSort := M.inSort
  bool := M.bool
  numeral n := M.numeral n
  op := op
  apply := M.applyAllV

end Noesis.SmtLib
