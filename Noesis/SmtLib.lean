import Noesis.Lexer
import Noesis.SmtLib.Syntax
import Noesis.Model

/-!
# What an SMT-LIB problem file means

We interpret the concrete expressions of `Noesis.SmtLib.Syntax` directly,
given a model and a value for each declared symbol. A bound name is looked up
in an environment. This avoids substitution and variable capture.

A problem file asks whether its assertions can all hold. So the commands given a
meaning here are the ones that bear on that: declarations, `define-fun`,
`assert` and the query. `Syntax.problem` has put an `assert` for each assumption of a
`check-sat-assuming`. Commands after the first query are not part of
the problem. SMT-LIB allows more than one query, and ethos and kairos
refuse a file that has more. A parser may refuse that too.

The definitions cover atoms (symbols, quoted symbols and literals), application,
indexed identifiers `(_ f i)`, qualified ones `(as f S)`, `let`, `forall`,
`exists` and annotations, and the declarations of constants, functions and sorts.
They leave out recursive definitions and `match`. Which of the
literals and identifiers have a value is up to the structure: a structure of the
Booleans and integers gives none to a string.

Names are scoped lexically, as SMT-LIB says. A CPC proof does not scope them that
way, and `Noesis.Eunoia` and `Noesis.Proof` give its meaning.
-/

namespace Noesis.SmtLib

/-! ## What the caller supplies -/

/-- An operator that a datatype's declaration brings. Constructors, and the fields of each,
are counted from 0. -/
inductive DatatypeOp where
  | constructor (i : Nat)
  /-- `(_ is C)`: whether a value was made by constructor `i`. -/
  | tester (i : Nat)
  /-- Field `j` of constructor `i`. -/
  | selector (i j : Nat)
  /-- `(_ update s)`: a value with another field `j`, if constructor `i` made it. -/
  | updater (i j : Nat)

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
  sort : Syntax.SortExpr → Option Ty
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
  /-- The value of a decimal, a bit-vector literal or a string, if the logic has them. -/
  literal : Literal → Option Val := fun _ => none
  /-- The operator `(_ f i ...)`, such as `(_ extract 7 0)`, or a constant such as
  `(_ bv5 8)`, which takes no arguments. -/
  indexed : String → List String → Option (List Val → Option Val) := fun _ _ => none
  /-- The operator `(as f S)`, such as the constant `(as seq.empty (Seq Int))`. -/
  qualified : String → Ty → Option (List Val → Option Val) := fun _ _ => none
  /-- A value where one of the sort is declared. A logic that reads `1` as a real where
  `Real` is declared says so here. -/
  cast : Ty → Val → Val := fun _ v => v
  /-- The operators of a datatype, if that is what the sort is. -/
  datatypeOp : Ty → DatatypeOp → List Val → Option Val := fun _ _ _ => none
  /-- The operators of a datatype with parameters, given its instances: `(cons 1 xs)` is a
  value of the only instance whose `cons` takes values of the sorts that `1` and `xs` have. -/
  instanceOp : List Ty → DatatypeOp → List Val → Option Val := fun _ _ _ => none
  /-- Whether what must hold for a quantifier to have a value does: that its body has one for
  each value of the variable. By default, nothing must hold. -/
  requires : Prop → Bool := fun _ => Bool.true
  /--
  `isFunction args result f`: `f`, a value, is a function from arguments of sorts
  `args` to a value of sort `result`. A structure whose values say what sort of
  function they are can use that instead.
  -/
  isFunction : List Ty → Ty → Val → Prop := fun args result f =>
    ∀ vs : List Val, vs.length = args.length → (∀ p ∈ args.zip vs, inSort p.1 p.2) →
      ∃ v, apply f vs = some v ∧ inSort result v

variable (M : Structure)

/-- What a name stands for: a value, or a defined function of some arity. -/
inductive Entry where
  | val (v : M.Val)
  | fn (arity : Nat) (f : List M.Val → Option M.Val)
  /-- A constructor of a datatype. It is a function too, but in `(as c S)` the sort can say which
  datatype it is of. -/
  | constructor (arity : Nat) (f : List M.Val → Option M.Val)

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

/-- The value of an atom: a literal, a name in scope, or a constant of the logic. -/
def denoteAtom (ρ : Env M) (a : String) : Option M.Val :=
  match numeralValue a with
  | some n => M.numeral n
  | none =>
    match symbolName a with
    | none => (literalValue a).bind M.literal
    | some x =>
      match ρ x with
      | some (.val v) => some v
      | some (.fn 0 f) | some (.constructor 0 f) => f []
      | some (.fn _ _) | some (.constructor _ _) => none
      | none => do let c ← M.op x; c []

/-- Apply what a name stands for to argument values. -/
def Entry.applyTo : Entry M → List M.Val → Option M.Val
  | .val v, args => M.apply v args
  | .fn n g, args | .constructor n g, args => if args.length = n then g args else none

/--
Apply the name `f` to argument values. A name in scope hides an operator of the
logic that has the same name.
-/
def applyName (ρ : Env M) (f : String) (args : List M.Val) : Option M.Val := do
  let x ← symbolName f
  match ρ x with
  | some e => e.applyTo M args
  | none => do let o ← M.op x; o args

/-!
A datatype's declaration also brings operators that are not symbols. They are in scope under
names that no symbol has, because a symbol's name has no `|`. So no binder hides them.
-/

/-- `(_ is c)` -/
def testerName (c : String) : String := "is|" ++ c

/-- `(_ update s)` -/
def updaterName (s : String) : String := "update|" ++ s

/-- `(as c x)` for a constructor `c` of a datatype `x`. This is used only where `c` itself still
stands for a constructor. So a binder of `c` does hide it. -/
def ascribedName (c x : String) : String := "as|" ++ c ++ "|" ++ x

/-- The name in scope of `(_ f i ...)`, if a datatype's declaration can bring it. -/
def declaredIndexed (f : String) (indices : List String) : Option String := do
  let [i] := indices | none
  match ← symbolName f with
  | "is" => return testerName (← symbolName i)
  | "update" => return updaterName (← symbolName i)
  | _ => none

/-- The name in scope of `(as f S)`, if a datatype's declaration can bring it. -/
def declaredQualified (f : String) : Syntax.SortExpr → Option String
  | .datatype x _ => do return ascribedName (← symbolName f) x
  | _ => none

/--
A quantifier over `vars`, one variable at a time:
`(forall ((x S) (y T)) b)` means `(forall ((x S)) (forall ((y T)) b))`.
`body` gives the value of the body in an environment.

This is where nothing is substituted. The body is read with `x` bound to a
value. It is not read with something put in place of `x`.

A structure can require the body to have a value for each value of `x`. Otherwise a body that
has none, because it is not well sorted, is like one that is false.
-/
def quantify (universal : Bool) (body : Env M → Option M.Val) :
    Env M → List Syntax.SortedVar → Option M.Val
  | ρ, [] => body ρ
  | ρ, (x, s) :: rest => do
    let name ← symbolName x
    let ty ← M.sort s
    let value := fun v => quantify universal body (ρ.bind name (.val v)) rest
    let holds := fun v => value v = some M.true
    if M.requires (∀ v, M.inSort ty v → (value v).isSome) = false then none
    else if universal then some (M.bool (∀ v, M.inSort ty v → holds v))
    else some (M.bool (∃ v, M.inSort ty v ∧ holds v))

open scoped Classical in
mutual

/-- The value of an expression in the environment `ρ`, if it has one. -/
noncomputable def denote : Env M → Syntax.Expr → Option M.Val
  | ρ, .atom a => denoteAtom M ρ a
  | ρ, .letE bindings body => do
    -- Every expression is read in the outer environment, `ρ`: SMT-LIB's `let` is parallel.
    let entries ← letBindings ρ bindings
    denote (ρ.bindEntries entries) body
  | ρ, .forallE vars body =>
    quantify M true (fun ρ' => denote ρ' body) ρ vars
  | ρ, .existsE vars body =>
    quantify M false (fun ρ' => denote ρ' body) ρ vars
  | ρ, .note body _ => denote ρ body
  | ρ, .app f args => do
    let values ← denoteList ρ args
    applyName M ρ f values
  | ρ, .indexed f indices args => do
    let values ← denoteList ρ args
    match (declaredIndexed f indices).bind ρ with
    | some e => e.applyTo M values
    | none => do let o ← M.indexed f indices; o values
  | ρ, .qualified f s args => do
    let values ← denoteList ρ args
    match (symbolName f).bind ρ with
    | some (.constructor _ _) => do
      let e ← (declaredQualified f s).bind ρ
      e.applyTo M values
    -- Any other name in scope, such as a variable, means the same with its sort as without.
    -- It hides the theory's symbol of that name.
    | some e => do
      let v ← e.applyTo M values
      let ty ← M.sort s
      if M.inSort ty v then some v else none
    | none => do
      let o ← M.qualified f (← M.sort s)
      o values

/-- The values of a list of expressions, all in `ρ`. -/
noncomputable def denoteList : Env M → List Syntax.Expr → Option (List M.Val)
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
noncomputable def letBindings : Env M → List (String × Syntax.Expr) → Option (List (String × Entry M))
  | _, [] => some []
  | ρ, (y, e) :: rest => do
    let name ← symbolName y
    let es ← letBindings ρ rest
    some ((name, .fn 0 fun _ => denote ρ e) :: es)

end

/-! ## Problem files -/

/-- The names of some sorted variables. -/
def paramNames : List Syntax.SortedVar → Option (List String)
  | [] => some []
  | (y, _) :: rest => do
    let name ← symbolName y
    let names ← paramNames rest
    some (name :: names)

/-- The sorts of a list of sort expressions. -/
def sorts : List Syntax.SortExpr → Option (List M.Ty)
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
  M.isFunction args result f

/-- What constructor `i` of a datatype brings into scope. `op` is what the datatype's operators
mean, and `sorts` has the sorts that the constructor can be ascribed, under their names. A
constructor that needs to be ascribed has no value by itself. -/
def constructorEntries (op : DatatypeOp → List M.Val → Option M.Val) (sorts : List (String × M.Ty))
    (c : Syntax.Constructor) (i : Nat) : Option (List (String × Entry M)) := do
  let name ← symbolName c.name
  let selectors ← paramNames c.fields
  let ascribed := sorts.map fun (x, ty) =>
    (ascribedName name x, .fn c.fields.length (M.datatypeOp ty (.constructor i)))
  let build := if c.inferred then op (.constructor i) else fun _ => none
  some ((name, .constructor c.fields.length build) :: ascribed ++
    (testerName name, .fn 1 (op (.tester i))) ::
    selectors.zipIdx.flatMap fun (s, j) =>
      [(s, .fn 1 (op (.selector i j))), (updaterName s, .fn 2 (op (.updater i j)))])

/-- What a block of datatypes brings into scope. -/
def datatypeEntries (block : List Syntax.Datatype) : Option (List (String × Entry M)) := do
  let sorts ← Syntax.blockSorts block
  let entries ← block.mapM fun d => do
    let x ← symbolName d.name
    let ty ← M.sort (.datatype x sorts)
    let entries ← d.constructors.zipIdx.mapM fun (c, i) =>
      constructorEntries M (M.datatypeOp ty) [(x, ty)] c i
    some entries.flatten
  some entries.flatten

/-- What a block of datatypes with parameters brings into scope, given the instances of each. -/
def instanceEntries (block : List (Syntax.Datatype × List Syntax.Instance)) :
    Option (List (String × Entry M)) := do
  let entries ← block.mapM fun (d, is) => do
    let tys ← sorts M (is.map (·.sort))
    let entries ← d.constructors.zipIdx.mapM fun (c, i) =>
      constructorEntries M (M.instanceOp tys) ((is.map (·.name)).zip tys) c i
    some entries.flatten
  some entries.flatten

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

/--
The meaning of a problem file. `I` gives each declared symbol its value.

- `(declare-const x S)` and `(declare-fun x () S)` bring `x` into scope,
  standing for `I x`, a value of sort `S`.
- `(declare-fun f (S1 ... Sn) S)` brings `f` into scope, standing for `I f`, a
  function from those sorts to `S`.
- `(define-fun f ((y S) ...) S body)` brings `f` into scope, standing for a
  function of its arguments. The function reads `body` in the scope where the
  `define-fun` is written, with the parameters bound. The structure may `cast` the
  arguments and the result to the sorts declared. That they have those sorts is not
  checked here: that is the parser's job. `(define-const x S body)` is read as a
  `define-fun` with no parameters.
- `(declare-datatypes ...)` brings the constructors, testers, selectors and updaters into
  scope. What they mean, and what the sorts are, is the structure's to say.
- `(assert F)` contributes the value of `F`, if it has one.
- `(check-sat)` ends the problem.
- `set-logic`, `set-info` and `set-option` are skipped. `Syntax.resolve` has put `1.0` for `1`
  where the logic has reals and no integers.
- `declare-sort` and `define-sort` have been replaced by `Syntax.expandSorts`. A block of
  datatypes with parameters now comes with its instances, and brings the same into scope.

A file with no query has no meaning, nor has one that declares a symbol of a
sort expression that denotes no sort. A name is declared or defined at most once.
-/
noncomputable def meaning (I : String → M.Val) : Env M → List Syntax.Command → Option (Reading M)
  | _, [] => none
  | _, .checkSat :: _ => some ⟨True, []⟩
  | ρ, .declareConst x s :: rest => do
    let name ← symbolName x
    if (ρ name).isSome then none else
    let ty ← M.sort s
    let r ← meaning I (ρ.bind name (.val (I name))) rest
    some { r with sorted := M.inSort ty (I name) ∧ r.sorted }
  | ρ, .declareFun x args s :: rest => do
    let name ← symbolName x
    if (ρ name).isSome then none else
    let tys ← sorts M args
    let ty ← M.sort s
    let r ← meaning I (ρ.bind name (.val (I name))) rest
    let ok := if tys = [] then M.inSort ty (I name) else hasFunctionSort M (I name) tys ty
    some { r with sorted := ok ∧ r.sorted }
  | ρ, .defineFun f params s body :: rest => do
    let name ← symbolName f
    if (ρ name).isSome then none else
    let names ← paramNames params
    let tys ← sorts M (params.map (·.2))
    let ty ← M.sort s
    let g := fun args =>
      if args.length = names.length then
        (denote M (ρ.bindAll (names.zip (List.zipWith M.cast tys args))) body).map (M.cast ty)
      else none
    meaning I (ρ.bind name (.fn names.length g)) rest
  | ρ, .declareDatatypes block :: rest => do
    let entries ← datatypeEntries M block
    let names := entries.map (·.1)
    if names.any (fun x => (ρ x).isSome) ∨ ¬ names.Nodup then none else
    meaning I (ρ.bindEntries entries) rest
  | ρ, .declareInstances block :: rest => do
    let entries ← instanceEntries M block
    let names := entries.map (·.1)
    if names.any (fun x => (ρ x).isSome) ∨ ¬ names.Nodup then none else
    meaning I (ρ.bindEntries entries) rest
  | ρ, .assertion F :: rest => do
    let r ← meaning I ρ rest
    some { r with assertions := denote M ρ F :: r.assertions }
  | ρ, .setLogic _ :: rest | ρ, .setInfo .. :: rest | ρ, .setOption .. :: rest =>
    meaning I ρ rest
  | _, .declareSort .. :: _ | _, .defineSort .. :: _ | _, .exit :: _ => none

/-- Give meaning only to a syntactically valid first query, once the sort symbols it
declares and defines have been replaced. `instances` has what those that take sorts make. -/
noncomputable def problemMeaning (I : String → M.Val) (ρ : Env M) (problem : List Sexp)
    (instances : List Syntax.Instance := []) : Option (Reading M) :=
  ((Syntax.problem problem).bind (Syntax.resolve · instances)).bind (meaning M I ρ)

/--
Some interpretation, with every declared symbol of its declared sort, makes
every assertion true.
-/
def Satisfiable (problem : List Sexp) (instances : List Syntax.Instance := []) : Prop :=
  ∃ I r, problemMeaning M I .empty problem instances = some r ∧ r.sorted ∧
    ∀ v ∈ r.assertions, v = some M.true

/--
What a checker's `correct`, given this problem, should mean: the file has a
meaning, each assertion has a value under every interpretation that gives each
symbol a value of its sort, and the assertions cannot all hold. The first
conjunct stops a file that means nothing from counting as unsatisfiable.
-/
def Unsatisfiable (problem : List Sexp) (instances : List Syntax.Instance := []) : Prop :=
  (∀ I, ∃ r, problemMeaning M I .empty problem instances = some r ∧
    (r.sorted → ∀ v ∈ r.assertions, v.isSome)) ∧
  ¬ Satisfiable M problem instances

/-- A sorted assignment satisfies the first query in this problem text. -/
def SatisfiableText (text : String) : Prop :=
  ∃ xs, Lexer.Reads .problem text.toList xs ∧ Satisfiable M xs

/-- The first query in this problem text has a meaning and is unsatisfiable. -/
def UnsatisfiableText (text : String) : Prop :=
  ∃ xs, Lexer.Reads .problem text.toList xs ∧ Unsatisfiable M xs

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
  sort s := (sig.readSort s.toSexp).bind M.sort
  inSort := M.inSort
  bool := M.bool
  numeral n := M.numeral n
  op := op
  apply := M.applyAllV

end Noesis.SmtLib
