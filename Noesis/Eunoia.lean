import Noesis.Sexp

/-!
# Eunoia: the term an expression stands for

The Eunoia user manual defines a term by building it. Sugar is expanded, a
`define` is expanded, and what is left is the term. So this definition builds a
term too. It is the reading ethos gives a file, written down. Types and
evaluation are part of it only where they decide which term that is.

**A variable is its name and its type.** `(forall ((x Int)) (P x))` binds the
symbol `x` to the variable `x` of type `Int` while its body is read. Two
variables with the same name and type are the same variable, wherever they were
written.

**A `define` is a macro, read where it is written.** Its body is read when the
`define` is, so a free symbol in it means what it meant there. Its parameters are
not variables. Using it puts the arguments in place of the parameters, and
nothing is renamed. So a binder in the body binds a variable of the same name
and type in an argument: the manual says that substitution captures, and ethos
does so.

**Sugar belongs to the written head.** `(or a b c)` is nested and closed with
`or`'s nil terminator because `or` was declared `:right-assoc-nil false`.
`(_ or a b c)` is not, and neither is an application whose head is a variable or
a parameter. A `define` with no parameters whose body is a constant stands for
that constant, attribute included: CPC's `@list` is such a `define`.

The rules follow
[sapheneia's account](https://github.com/ajreynol/eunoia/blob/75fd0d0f/tools/sapheneia/docs/manual.md#4-application-sugar),
and `Noesis.Probes` checks them against the terms ethos `e13c7a42` builds.

**Types matter in two places, and only there.** A name declared twice is
overloaded, and stands for its most recent declaration whose application has a
type. A nil terminator that mentions a parameter, such as `+`'s
`($arith_mk_zero T)`, is inferred from the type of the first argument and
evaluated. Elsewhere, which term `(< a b)` stands for depends on the attribute
`<` was declared with, not on its type, and a term is built whether or not it is
well typed. The typing and evaluation here follow ethos's `TypeChecker`.

**Literals are read as ethos reads them.** `-5` is a numeral, and `2/4` is the
rational `1/2`. In a proof, a decimal is a rational, so `0.5` is `1/2`, and a
hexadecimal is a binary, so `#xA` is `#b1010`. A signature keeps them apart,
and this fragment does not read decimals or hexadecimals there. Each category
needs its `declare-consts`.

**The first fragment** covers `declare-const`, `declare-parameterized-const`
whose parameters are implicit, or are written as arguments when it has no
attribute but `:binder`, `declare-consts`, `define` whose parameters carry no
attribute, and `program` whose parameters carry none. Its attributes are
`:right-assoc-nil`, `:left-assoc-nil`, `:right-assoc`, `:left-assoc`,
`:chainable`, `:pairwise`, `:arg-list` and `:binder`. Of Eunoia's evaluation it
has `eo::var`, because CPC's `@var` is a `define` over it, the operators that
CPC's types and nil terminators use, and programs that do not call themselves.

It leaves out `:list` parameters, `:let-binder`, decimals and hexadecimals in a
signature, numerals with a leading zero, `as` and `!`, and the other `eo::`
operators. A declaration it cannot read makes its name *outside*: an expression
that uses the name has no meaning here, and a parser may refuse it. Where typing
or evaluation needs what this fragment leaves out, it gives no term, rather than
another one.
-/

namespace Noesis.Eunoia

/-! ## Terms -/

/-- A Eunoia term, with every application spelled out. -/
inductive Term where
  /-- A constant: a builtin such as `Bool`, or one that a file declared. -/
  | const (name : String)
  /-- A variable: its name and its type. -/
  | var (name : String) (type : Term)
  /--
  The `i`th parameter of the `define` whose body this is. It does not survive
  into a term outside a `define`.
  -/
  | param (i : Nat)
  /-- The application of a function to one argument. `(f a b)` is `((f a) b)`. -/
  | app (f a : Term)
  | numeral (n : Int)
  /-- A rational in lowest terms: `den` is positive and shares no factor with `num`. -/
  | rational (num : Int) (den : Nat)
  /-- A binary constant, its bits from the most significant: `#b01` has width 2. -/
  | binary (bits : List Bool)
  | string (s : String)
  deriving DecidableEq, Repr, Inhabited

/--
`f` applied to `a`. `eo::var` applied to a string and a type is evaluated, to the
variable they name.
-/
def mkApp : Term → Term → Term
  | .app (.const "eo::var") (.string x), ty => .var x ty
  | f, a => .app f a

/-- `f` applied to each argument in turn. -/
def applyAll (f : Term) (args : List Term) : Term := args.foldl mkApp f

/--
The body of a `define` with the arguments in place of its parameters. Nothing is
renamed, so a binder in the body binds the variables of an argument.
-/
def Term.instantiate (args : List Term) : Term → Term
  | .param i => args.getD i (.param i)
  | .var x ty => .var x (ty.instantiate args)
  | .app f a => mkApp (f.instantiate args) (a.instantiate args)
  | t => t

/-! ## What a name stands for -/

/-- The attribute of a declared constant. A constant has at most one. -/
inductive Attr where
  | rightAssocNil (nil : Term)
  | leftAssocNil (nil : Term)
  | rightAssoc
  | leftAssoc
  | chainable (combiner : String)
  | pairwise (combiner : String)
  | argList (cons : String)
  | binder (cons : String)
  deriving Repr

/-- What a name stands for. -/
inductive Entry where
  /-- A declared constant, with its attribute. -/
  | const (attr : Option Attr)
  /--
  A name declared more than once: the constant each declaration made, with what
  it stands for, the most recent first. The first declaration of `f` makes the
  constant `f`, and the `k`th, for `k ≥ 2`, the constant `f|k`. No symbol has a
  `|` in it, so that is no other constant's name, and ethos prints each as `f`.
  -/
  | overloaded (decls : List (String × Entry))
  /-- A `define` of `arity` parameters. `body` mentions them as `param 0`, `param 1`, … -/
  | macro (arity : Nat) (body : Term)
  /-- A term: a variable a binder introduced, or a parameter while a body is read. -/
  | term (t : Term)
  /-- Declared by a command, or in a form, that this fragment does not read. -/
  | outside

/-- A program: how many arguments it takes, and its cases, in order. -/
structure Program where
  arity : Nat
  /--
  Each case: the arguments it matches, mentioning the program's parameters as
  `param 0`, `param 1`, …, and what it gives. A case this fragment cannot read
  is `none`, and evaluation that reaches it gives nothing.
  -/
  cases : List (Option (List Term × Term))

/-- What every name in scope stands for. -/
structure Scope where
  find : String → Option Entry
  /-- The literal categories that `declare-consts` has given a type. -/
  literals : List String
  /-- Whether the file being read is a proof, which may not name an `eo::` operator. -/
  inProof : Bool
  /--
  The type of each constant, by its name in a term, if this fragment reads it.
  A parameterized constant's type mentions its implicit parameters as `param 0`,
  `param 1`, …
  -/
  types : String → Option Term
  /-- The type that each literal category's `declare-consts` gives, with `eo::self` for the literal. -/
  literalTypes : String → Option Term
  /-- The programs, by name. -/
  programs : String → Option Program
  /--
  How many programs are declared. A program in this fragment calls only
  programs declared before it, so evaluation needs one step more than this.
  -/
  programCount : Nat

/-- `Γ` with `x` now standing for `e`. Any outer `x` is hidden, not changed. -/
def Scope.bind (Γ : Scope) (x : String) (e : Entry) : Scope :=
  { Γ with find := fun y => if y = x then some e else Γ.find y }

/-- `Γ` with the constant `c` of type `ty`, if this fragment reads its type. -/
def Scope.setType (Γ : Scope) (c : String) (ty : Option Term) : Scope :=
  { Γ with types := fun y => if y = c then ty else Γ.types y }

/-- `Γ` with `x` declared as `e`, of type `ty`. -/
def Scope.declare (Γ : Scope) (x : String) (e : Entry) (ty : Option Term) : Scope :=
  (Γ.bind x e).setType x ty

/-- `Γ` with each name bound to its term, in order. -/
def Scope.bindTerms (Γ : Scope) : List (String × Term) → Scope
  | [] => Γ
  | (x, t) :: rest => (Γ.bind x (.term t)).bindTerms rest

/-- What a name written in the file stands for. A proof cannot name an `eo::` operator. -/
def Scope.lookup (Γ : Scope) (x : String) : Option Entry :=
  if Γ.inProof ∧ x.startsWith "eo::" then none else Γ.find x

/-- Whether `x` is already declared or defined. -/
def Scope.declared (Γ : Scope) (x : String) : Bool := (Γ.find x).isSome

/-- `(-> a b)`. -/
def arrow (a b : Term) : Term := .app (.app (.const "->") a) b

/--
The builtins: `Type`, Booleans, `eo::List`, `eo::var`, `->`, and the `eo::`
operators that this fragment evaluates. `Type`, Booleans and `eo::List` have
ethos's types. `->` has none: an arrow is typed by its own rule. `eo::add` and
`eo::mul` take any number of arguments, nested to the left, as ethos nests them.
-/
def Scope.builtin : Scope where
  find
    | "Type" | "Bool" | "true" | "false" | "eo::List" | "eo::List::nil" | "eo::var"
    | "eo::requires" | "eo::to_bin" | "eo::not" | "eo::len" | "eo::neg" | "eo::gt" =>
      some (.const none)
    | "eo::add" | "eo::mul" => some (.const (some .leftAssoc))
    | "eo::List::cons" => some (.const (some (.rightAssocNil (.const "eo::List::nil"))))
    | "->" => some (.const (some .rightAssoc))
    | _ => none
  literals := []
  inProof := false
  types
    | "Type" | "Bool" | "eo::List" => some (.const "Type")
    | "true" | "false" => some (.const "Bool")
    | "eo::List::nil" => some (.const "eo::List")
    | "eo::List::cons" => some (arrow (.param 0) (arrow (.const "eo::List") (.const "eo::List")))
    | _ => none
  literalTypes _ := none
  programs _ := none
  programCount := 0

/-! ## Atoms -/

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

/-- The value of digits, if there are any and nothing else. -/
def digitsValue (cs : List Char) : Option Nat :=
  if cs ≠ [] ∧ cs.all Char.isDigit then
    some (cs.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0)
  else none

/-- The value of a numeral: `0`, or digits with no leading zero. -/
def numeralValue (a : String) : Option Nat :=
  match a.toList with
  | ['0'] => some 0
  | '0' :: _ => none
  | cs => digitsValue cs

/-- `-x` read with `x`'s reader, negated. -/
def signed (read : List Char → Option (Int × Nat)) : List Char → Option (Int × Nat)
  | '-' :: cs => (fun (n, d) => (-n, d)) <$> read cs
  | cs => read cs

/-- The whole part of a decimal or rational, read as a numeral is. -/
def wholePart (cs : List Char) : Option Nat := numeralValue (String.ofList cs)

/-- A rational `n/d`, as a numerator and a denominator, not yet in lowest terms. -/
def rationalParts (cs : List Char) : Option (Int × Nat) :=
  match cs.span (· ≠ '/') with
  | (n, '/' :: d) => do some ((← wholePart n : Nat), ← digitsValue d)
  | _ => none

/-- A decimal `w.f`, as a numerator and a denominator, not yet in lowest terms. -/
def decimalParts (cs : List Char) : Option (Int × Nat) :=
  match cs.span (· ≠ '.') with
  | (w, '.' :: f) => do
    let whole ← wholePart w
    let frac ← digitsValue f
    let den := 10 ^ f.length
    some ((whole * den + frac : Nat), den)
  | _ => none

/-- The rational `num/den` in lowest terms. A zero denominator has no meaning. -/
def mkRational (num : Int) (den : Nat) : Option Term :=
  if den = 0 then none else
  let g := Nat.gcd num.natAbs den
  some (.rational (num / (g : Int)) (den / g))

/-- The bits of one hexadecimal digit. -/
def hexBits (c : Char) : Option (List Bool) :=
  let v := if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none
  v.map fun n => [n / 8 % 2 = 1, n / 4 % 2 = 1, n / 2 % 2 = 1, n % 2 = 1]

/--
The literal an atom writes, other than a string, with the category whose
`declare-consts` it needs. `inProof` says whether decimals and hexadecimals are
read as rationals and binaries, as ethos reads them in a proof.
-/
def literalOf (inProof : Bool) (a : String) : Option (String × Term) :=
  let cs := a.toList
  match signed (fun ds => (fun n => ((n : Int), 1)) <$> numeralValue (String.ofList ds)) cs with
  | some (n, _) => some ("<numeral>", .numeral n)
  | none =>
  match signed rationalParts cs with
  | some (n, d) => (fun t => ("<rational>", t)) <$> mkRational n d
  | none =>
  match signed decimalParts cs with
  | some (n, d) => if inProof then (fun t => ("<rational>", t)) <$> mkRational n d else none
  | none =>
  match cs with
  | '#' :: 'b' :: bits@(_ :: _) =>
    if bits.all (fun c => c = '0' ∨ c = '1') then some ("<binary>", .binary (bits.map (· = '1')))
    else none
  | '#' :: 'x' :: digits@(_ :: _) =>
    if inProof then do
      let bits ← digits.mapM hexBits
      some ("<binary>", .binary bits.flatten)
    else none
  | _ => none

/-- `""` read as one quote. -/
def unescapeQuotes : List Char → List Char
  | '"' :: '"' :: rest => '"' :: unescapeQuotes rest
  | c :: rest => c :: unescapeQuotes rest
  | [] => []

/-- The text of a string literal: between quotes, with `""` for a quote. -/
def stringValue (a : String) : Option String :=
  match a.toList with
  | '"' :: rest =>
    match rest.reverse with
    | '"' :: inner => some (String.ofList (unescapeQuotes inner.reverse))
    | _ => none
  | _ => none

/-- The term an atom stands for. -/
def readAtom (Γ : Scope) (a : String) : Option Term :=
  match literalOf Γ.inProof a, stringValue a with
  | some (cat, t), _ => if cat ∈ Γ.literals then some t else none
  | none, some s => if "<string>" ∈ Γ.literals then some (.string s) else none
  | none, none => do
    let x ← symbolName a
    match Γ.lookup x with
    | some (.const _) => some (.const x)
    | some (.overloaded ((c, .const _) :: _)) => some (.const c)
    | some (.macro 0 body) => some body
    | some (.term t) => some t
    | _ => none

/-! ## Evaluation

Ethos evaluates a term as it builds it: an `eo::` operator applied to values,
and a program applied to arguments that match one of its cases, are replaced by
what they give. What cannot be evaluated stays, and is *stuck*. A type is
evaluated too, once its parameters are known, and a term whose type is stuck has
none. This section follows ethos's `TypeChecker::evaluate`.

Of the `eo::` operators, this fragment has `eo::requires`, `eo::to_bin`,
`eo::not`, `eo::len`, `eo::neg`, `eo::add`, `eo::mul` and `eo::gt`, which is
what CPC's types and nil terminators mostly use, and `eo::define` in a
signature. Where ethos would evaluate something this
definition does not, such as `eo::len` of a string, it gives nothing, rather
than a different answer.
-/

/-- Whether `t` mentions no parameter. -/
def Term.isGround : Term → Bool
  | .param _ => false
  | .var _ ty => ty.isGround
  | .app f a => f.isGround && a.isGround
  | _ => true

/-- `t` as a head applied to arguments: `((f a) b)` is `f` and `[a, b]`. -/
def Term.spine : Term → Term × List Term
  | .app f a => let (h, args) := f.spine; (h, args ++ [a])
  | t => (t, [])

/-- `t` with what `σ` binds each parameter to in its place. -/
def Term.subst (σ : List (Nat × Term)) : Term → Term
  | .param i => (σ.lookup i).getD (.param i)
  | .var x ty => .var x (ty.subst σ)
  | .app f a => mkApp (f.subst σ) (a.subst σ)
  | t => t

/-- The parameters `t` mentions. -/
def Term.params : Term → List Nat
  | .param i => [i]
  | .var _ ty => ty.params
  | .app f a => f.params ++ a.params
  | _ => []

/--
`(eo::quote p)`, the type of an argument that must be the parameter `p` itself,
for a parameter of type `ty`. Ethos makes it for a parameter written as an
argument that the declared type mentions. `eo::quote` is not in scope, so a
file cannot write this term.
-/
def quoteType (i : Nat) (ty : Term) : Term := .app (.app (.const "eo::quote") (.param i)) ty

/-- The `eo::` operators this fragment evaluates, each with how many arguments it takes. -/
def evalOps : List (String × Nat) :=
  [("eo::requires", 3), ("eo::to_bin", 2), ("eo::not", 1), ("eo::len", 1), ("eo::neg", 1),
   ("eo::add", 2), ("eo::mul", 2), ("eo::gt", 2)]

/-- Whether evaluation can replace an application of the constant `c`: an operator or a program. -/
def Scope.evaluates (Γ : Scope) (c : String) : Bool :=
  (evalOps.lookup c).isSome || (Γ.programs c).isSome

/--
Whether `t` mentions an operator or a program. Ethos calls such a term
*evaluatable*. Evaluation leaves one only where it is stuck.
-/
def Scope.evaluable (Γ : Scope) : Term → Bool
  | .const c => Γ.evaluates c
  | .var _ ty => Γ.evaluable ty
  | .app f a => Γ.evaluable f || Γ.evaluable a
  | _ => false

/-- The value of bits, the most significant first. -/
def bitsValue (bits : List Bool) : Nat := bits.foldl (fun n b => 2 * n + if b then 1 else 0) 0

/-- `n` modulo `2 ^ w` as `w` bits, the most significant first, as ethos makes a bit-vector. -/
def toBits (w : Nat) (n : Int) : List Bool :=
  let m := (n % ((2 ^ w : Nat) : Int)).toNat
  (List.range w).reverse.map m.testBit

/-- A value, to ethos's evaluation: a literal, or `true` or `false`. -/
def isValue : Term → Bool
  | .numeral _ | .rational _ _ | .binary _ | .string _ => true
  | .const c => c = "true" || c = "false"
  | _ => false

/-- The Boolean `b`. -/
def boolTerm (b : Bool) : Term := .const (if b then "true" else "false")

/-- `x` and `y` combined bit-wise by `op`, if they have the same width. -/
def sameWidth (x y : List Bool) (op : Nat → Nat → Int) : Option Term :=
  if x.length = y.length then some (.binary (toBits x.length (op (bitsValue x) (bitsValue y))))
  else none

/--
What the operator `op` gives the values `args`, as ethos's `Literal::evaluate`
computes it. Nothing means the application is stuck.
-/
def valueOp : String → List Term → Option Term
  | "eo::not", [.const c] =>
    if c = "true" then some (boolTerm false) else if c = "false" then some (boolTerm true) else none
  | "eo::not", [.binary bs] => some (.binary (bs.map (!·)))
  | "eo::neg", [.numeral n] => some (.numeral (-n))
  | "eo::neg", [.rational n d] => some (.rational (-n) d)
  | "eo::neg", [.binary bs] => some (.binary (toBits bs.length (-(bitsValue bs : Int))))
  | "eo::add", [.numeral a, .numeral b] => some (.numeral (a + b))
  | "eo::add", [.rational a b, .rational c d] => mkRational (a * d + c * b) (b * d)
  | "eo::add", [.binary x, .binary y] => sameWidth x y fun a b => a + b
  | "eo::mul", [.numeral a, .numeral b] => some (.numeral (a * b))
  | "eo::mul", [.rational a b, .rational c d] => mkRational (a * c) (b * d)
  | "eo::mul", [.binary x, .binary y] => sameWidth x y fun a b => a * b
  | "eo::len", [.binary bs] => some (.numeral bs.length)
  | "eo::gt", [.numeral a, .numeral b] => some (boolTerm (decide (a > b)))
  | "eo::gt", [.rational a b, .rational c d] => some (boolTerm (decide (a * d > c * b)))
  | "eo::gt", [.binary x, .binary y] =>
    if x.length = y.length then some (boolTerm (decide (bitsValue x > bitsValue y))) else none
  | "eo::to_bin", [.numeral w, .numeral n] =>
    if 0 ≤ w ∧ w < 2 ^ 32 then some (.binary (toBits w.toNat n)) else none
  | "eo::to_bin", [.numeral w, .binary bs] =>
    if 0 ≤ w ∧ w < 2 ^ 32 then some (.binary (toBits w.toNat (bitsValue bs))) else none
  | _, _ => none

/--
The operator `op` applied to evaluated arguments `args`, of the number it takes:
what it gives, or the application itself if it is stuck. `(eo::requires t s r)`
gives `r` if `t` and `s` are the same term, ground and not stuck. The others
need values. `eo::len` of a string is outside this fragment, since its length
depends on how ethos reads escapes.
-/
def Scope.evalOp (Γ : Scope) (op : String) (args : List Term) : Option Term :=
  let stuck := applyAll (.const op) args
  if op = "eo::requires" then
    match args with
    | [t, s, r] =>
      if t.isGround && !Γ.evaluable t && s.isGround && !Γ.evaluable s && t == s then some r
      else some stuck
    | _ => some stuck
  else if !(args.all isValue) then some stuck
  else match op, args with
    | "eo::len", [.string _] => none
    | _, _ => some ((valueOp op args).getD stuck)

/-- Matching, as ethos does: bindings of `p`'s parameters that make it `t`, extending `σ`. -/
def matchTerm (σ : List (Nat × Term)) (p t : Term) : Option (List (Nat × Term)) :=
  if p.isGround then (if p = t then some σ else none) else
  match p, t with
  | .param i, t =>
    match σ.lookup i with
    | some u => if u = t then some σ else none
    | none => some ((i, t) :: σ)
  | .app f a, .app g b => do
    let σ ← matchTerm σ f g
    matchTerm σ a b
  | .var x ty, .var y ty' => if x = y then matchTerm σ ty ty' else none
  | _, _ => none

/-- Each pattern matched against its argument, in turn, from `σ`. -/
def matchAll (σ : List (Nat × Term)) : List Term → List Term → Option (List (Nat × Term))
  | [], [] => some σ
  | p :: ps, t :: ts => do matchAll (← matchTerm σ p t) ps ts
  | _, _ => none

/--
The first case whose patterns match `args`, with its body and the bindings that
made it match. `some none` if no case does, which leaves the application stuck.
`none` if a case this fragment cannot read comes first.
-/
def firstCase (args : List Term) :
    List (Option (List Term × Term)) → Option (Option (Term × List (Nat × Term)))
  | [] => some none
  | none :: _ => none
  | some (pats, body) :: rest =>
    match matchAll [] pats args with
    | some σ => some (some (body, σ))
    | none => firstCase args rest

/--
`t` evaluated, if this fragment can say what ethos makes of it, where `run`
evaluates a program's body. Each application is evaluated after its arguments.
A program runs only on ground arguments that are not stuck.
-/
def Scope.evalWith (Γ : Scope) (run : Term → Option Term) : Term → Option Term
  | .app f a => do
    let f' ← Γ.evalWith run f
    let a' ← Γ.evalWith run a
    let t := mkApp f' a'
    match t.spine with
    | (.const c, args) =>
      match evalOps.lookup c, Γ.programs c with
      | some k, _ => if args.length = k then Γ.evalOp c args else some t
      | none, some p =>
        if args.length = p.arity ∧ args.all (fun a => a.isGround && !Γ.evaluable a) then
          match ← firstCase args p.cases with
          | some (body, σ) => run (body.subst σ)
          | none => some t
        else some t
      | none, none => some t
    | _ => some t
  | .var x ty => do some (.var x (← Γ.evalWith run ty))
  | t => some t

/--
`t` evaluated, with `fuel` steps: a program's body is evaluated with one step
less. A program in this fragment calls only programs declared before it, so
`Scope.fuel` steps are always enough.
-/
def Scope.eval (Γ : Scope) : Nat → Term → Option Term
  | 0, _ => none
  | n + 1, t => Γ.evalWith (Γ.eval n) t

/-- Enough steps to evaluate any term: one more than there are programs. -/
def Scope.fuel (Γ : Scope) : Nat := Γ.programCount + 1

/-! ## Typing

The type ethos gives a term, following `TypeChecker::getType`. An application
`(f a)` has a type if `f`'s type is `(-> D R)` and `D` matches `a`'s type: it
is `R`, with the parameters that matching bound in place, evaluated. Every
subterm must have a type, and no type may be ground and stuck.

`Scope.typeOf` gives `some (some T)` for the type `T`, `some none` if ethos
gives the term no type, and `none` where this fragment does not say: a
parameter, a constant whose declared type it cannot read, a program, an
operator, or an argument whose type has parameters.
-/

/-- `(-> d r)` as `d` and `r`. -/
def arrowParts : Term → Option (Term × Term)
  | .app (.app (.const "->") d) r => some (d, r)
  | _ => none

/-- A type as `getType` accepts it: not ground and stuck. -/
def Scope.accept (Γ : Scope) (ty : Term) : Option Term :=
  if ty.isGround && Γ.evaluable ty then none else some ty

/--
The type of a literal of the category `cat`: its `declare-consts` type, with the
literal for `eo::self`. With no `declare-consts`, it has none.
-/
def Scope.literalType (Γ : Scope) (cat : String) (lit : Term) : Option (Option Term) :=
  if cat ∉ Γ.literals then some none else do
  let ty ← Γ.literalTypes cat
  some (Γ.accept (← Γ.eval Γ.fuel (ty.subst [(0, lit)])))

/--
The type of a term whose subterms have the types `ts`, given by `rule` once they
all have one. If one has none, ethos gives the term none, whatever the others
have, so that does not wait on this fragment saying what they have.
-/
def typeAfter (ts : List (Option (Option Term))) (rule : List Term → Option (Option Term)) :
    Option (Option Term) :=
  if ts.any (· == some none) then some none else do rule (← (← ts.mapM id).mapM id)

/-- The type ethos gives `t`, as described above. -/
def Scope.typeOf (Γ : Scope) : Term → Option (Option Term)
  | .const c =>
    if Γ.evaluates c then none else do some (Γ.accept (← Γ.types c))
  | .param _ => none
  | .var x ty =>
    typeAfter [Γ.typeOf ty, Γ.literalType "<string>" (.string x)] fun
      | [.const "Type", _] => some (some ty)
      | _ => some none
  | .numeral n => Γ.literalType "<numeral>" (.numeral n)
  | .rational n d => Γ.literalType "<rational>" (.rational n d)
  | .binary bs => Γ.literalType "<binary>" (.binary bs)
  | .string s => Γ.literalType "<string>" (.string s)
  | .app (.app (.const "->") d) r =>
    typeAfter [Γ.typeOf d, Γ.typeOf r] fun _ => some (some (.const "Type"))
  | .app f a =>
    match Γ.typeOf f with
    | some (some fty) =>
      match arrowParts fty with
      -- A head whose type is not a function's gives no type, whatever the argument.
      | none => some none
      | some (d, r) =>
        typeAfter [Γ.typeOf a] fun
          | [aty] =>
            if !aty.isGround then none else
            match d with
            -- A quoted parameter is bound to the argument itself, of the parameter's type.
            | .app (.app (.const "eo::quote") (.param i)) pty =>
              if aty ≠ pty then some none else
              if !a.isGround then none else
              do some (Γ.accept (← Γ.eval Γ.fuel (r.subst [(i, a)])))
            | _ =>
              match matchTerm [] d aty with
              | none => some none
              | some σ => do some (Γ.accept (← Γ.eval Γ.fuel (r.subst σ)))
          | _ => none
    | tf => typeAfter [tf, Γ.typeOf a] fun _ => none

/-! ## Nil terminators with parameters

A nil terminator that mentions the constant's parameters, such as `+`'s
`($arith_mk_zero T)`, is inferred where the constant is applied, as ethos's
`evaluateNil` does: the first argument's type is matched against the type of
the constant's first argument (its second, if it is left associative), and the
nil terminator is evaluated with the parameters that bound. If the first
argument's type is not known and ground, or the nil terminator is stuck, this
fragment gives nothing: ethos would leave `(eo::nil f (eo::typeof t))` in its
place.
-/

/-- The nil terminator `nil` of `c`, for the arguments `ts`. -/
def Scope.nilFor (Γ : Scope) (c : String) (isLeft : Bool) (nil : Term) (ts : List Term) :
    Option Term :=
  if nil.isGround then some nil else
  match ts with
  | [] => none
  | t :: _ => do
    let ty ← (← Γ.typeOf t)
    if !ty.isGround then none else
    let (d, r) ← arrowParts (← Γ.types c)
    let (d2, _) ← arrowParts r
    let σ ← matchTerm [] (if isLeft then d2 else d) ty
    let v ← Γ.eval Γ.fuel (nil.subst σ)
    if Γ.evaluable v then none else some v

/-- The attribute of `c`, with its nil terminator inferred for the arguments `ts`. -/
def Scope.inferNil (Γ : Scope) (c : String) (ts : List Term) : Option Attr → Option (Option Attr)
  | some (.rightAssocNil nil) => do some (some (.rightAssocNil (← Γ.nilFor c false nil ts)))
  | some (.leftAssocNil nil) => do some (some (.leftAssocNil (← Γ.nilFor c true nil ts)))
  | attr => some attr

/-! ## Sugar -/

/-- `c` applied to `a` and then `b`. -/
def app2 (c : String) (a b : Term) : Term := applyAll (.const c) [a, b]

/-- `(c t1 (c t2 … (c tn-1 tn)))`. -/
def rightNest (c : String) : List Term → Term
  | [] => .const c
  | [t] => t
  | t :: ts => app2 c t (rightNest c ts)

/--
`c` applied to `ts`, nested as an associativity attribute says. With no attribute
it is the plain application. The other attributes are not associativity, and
give nothing here.
-/
def assoc (c : String) : Option Attr → List Term → Option Term
  | none, ts => some (applyAll (.const c) ts)
  | some (.rightAssocNil nil), ts =>
    if ts.isEmpty then none else some (ts.foldr (app2 c) nil)
  | some (.leftAssocNil nil), ts =>
    if ts.isEmpty then none else some (ts.foldl (app2 c) nil)
  | some .rightAssoc, ts =>
    if ts.length ≥ 3 then some (rightNest c ts) else some (applyAll (.const c) ts)
  | some .leftAssoc, t :: ts =>
    if ts.length ≥ 2 then some (ts.foldl (app2 c) t) else some (applyAll (.const c) (t :: ts))
  | some .leftAssoc, [] => some (.const c)
  | _, _ => none

/-- What a symbol at the head of an application stands for. -/
inductive Head where
  /-- A constant, whose attribute says how it is applied. -/
  | sugar (c : String) (attr : Option Attr)
  | macro (arity : Nat) (body : Term)
  /-- A term, applied plainly: a variable, a parameter, or a `define`'s body. -/
  | term (t : Term)

/--
What the name `x`, standing for `entry`, stands for at the head of an
application. A `define` with no parameters whose body is a constant stands for
that constant.
-/
def headOf (Γ : Scope) (x : String) : Option Entry → Option Head
  | some (.const attr) => some (.sugar x attr)
  | some (.macro 0 (.const c)) =>
    match Γ.find c with
    | some (.const attr) => some (.sugar c attr)
    | _ => some (.term (.const c))
  | some (.macro n body) => some (.macro n body)
  | some (.term t) => some (.term t)
  | _ => none

/--
What a name that a declaration refers to stands for, such as the `cons` of
`:binder cons`. It was written in the signature, so a proof may use it even if
it is an `eo::` name.
-/
def declHead (Γ : Scope) (x : String) : Option Head := headOf Γ x (Γ.find x)

/-- The constant `x` names, applied to `ts` with its associativity. -/
def assocHead (Γ : Scope) (x : String) (ts : List Term) : Option Term :=
  match declHead Γ x with
  | some (.sugar c attr) => do assoc c (← Γ.inferNil c ts attr) ts
  | _ => none

/-- The nil terminator of the combiner `x`, if it has one that mentions no parameter. -/
def nilOf (Γ : Scope) (x : String) : Option Term :=
  match declHead Γ x with
  | some (.sugar _ (some (.rightAssocNil nil))) => if nil.isGround then some nil else none
  | some (.sugar _ (some (.leftAssocNil nil))) => if nil.isGround then some nil else none
  | _ => none

/-- Every pair of the list, in order: `[a, b, c]` gives `(a, b)`, `(a, c)`, `(b, c)`. -/
def pairs : List Term → List (Term × Term)
  | [] => []
  | t :: ts => ts.map (t, ·) ++ pairs ts

/--
The constant `c`, declared with `attr`, applied to `ts`.

- `:chainable comb` and `:pairwise comb` fold `c` over adjacent pairs, or over
  every pair, and combine the results with `comb`, which is applied with its own
  attribute. With two arguments they do nothing, and with one they give `comb`'s
  nil terminator.
- `:arg-list cons` applies `c` to a single argument: the list `cons` builds.
- `:binder` does nothing here. Its variable list is read in `readTerm`.
-/
def desugar (Γ : Scope) (c : String) (attr : Option Attr) (ts : List Term) : Option Term :=
  match attr with
  | some (.chainable comb) =>
    match ts with
    | [] => none
    | [_] => nilOf Γ comb
    | [_, _] => some (applyAll (.const c) ts)
    | _ => assocHead Γ comb ((ts.zip ts.tail).map fun (a, b) => app2 c a b)
  | some (.pairwise comb) =>
    match ts with
    | [] => none
    | [_] => nilOf Γ comb
    | [_, _] => some (applyAll (.const c) ts)
    | _ => assocHead Γ comb ((pairs ts).map fun (a, b) => app2 c a b)
  | some (.argList cons) => do
    let list ← assocHead Γ cons ts
    some (mkApp (.const c) list)
  | some (.binder _) => some (applyAll (.const c) ts)
  | _ => assoc c attr ts

/--
The constant `c`, declared with `attr`, applied to `ts`: its nil terminator
inferred if it has parameters, the sugar expanded, and the result evaluated if
`c` is an operator or a program, as ethos evaluates a term it builds.
-/
def Scope.applyConst (Γ : Scope) (c : String) (attr : Option Attr) (ts : List Term) :
    Option Term := do
  let t ← desugar Γ c (← Γ.inferNil c ts attr) ts
  if Γ.evaluates c then Γ.eval Γ.fuel t else some t

/--
An overloaded name applied to `ts`: the most recent declaration whose
application has a type, as ethos's `getOverloadInternal` chooses. If this
fragment cannot say whether one has a type before it finds one that does, it
gives nothing.
-/
def Scope.chooseOverload (Γ : Scope) (ts : List Term) : List (String × Entry) → Option Term
  | (c, .const attr) :: rest => do
    let t ← Γ.applyConst c attr ts
    match ← Γ.typeOf t with
    | some _ => some t
    | none => Γ.chooseOverload ts rest
  | _ => none

/--
The symbol `x` applied to `ts`. A `define` of `n` parameters needs exactly `n`
arguments, and its body, with them in place, is evaluated, as ethos does when it
beta-reduces.
-/
def applyHead (Γ : Scope) (x : String) (ts : List Term) : Option Term :=
  match Γ.lookup x with
  | some (.overloaded decls) => Γ.chooseOverload ts decls
  | entry =>
    match headOf Γ x entry with
    | some (.sugar c attr) => Γ.applyConst c attr ts
    | some (.macro 0 body) => some (applyAll body ts)
    | some (.macro n body) => if ts.length = n then Γ.eval Γ.fuel (body.instantiate ts) else none
    | some (.term t) => some (applyAll t ts)
    | none => none

/-- If `x` is a constant declared `:binder cons`, then `cons`. -/
def binderCons (Γ : Scope) (x : String) : Option String :=
  match Γ.lookup x with
  | some (.const (some (.binder cons))) => some cons
  | _ => none

/-! ## Expressions -/

mutual

/-- The term an expression stands for in `Γ`, if it stands for one. -/
def readTerm (Γ : Scope) : Sexp → Option Term
  | .atom a => readAtom Γ a
  | .expr [] => none
  | .expr [.atom "_"] => none
  | .expr [.atom "eo::define", .expr bindings, body] => do
    -- `(eo::define ((x t) …) body)`: each `t` read here, then `body` with the
    -- names standing for them. Like a `define`, it may capture.
    if Γ.inProof then none else
    let bs ← defineBindings Γ bindings
    readTerm (Γ.bindTerms bs) body
  | .expr (.atom "_" :: f :: rest) => do
    -- `(_ f a …)`: the plain application, with no sugar.
    let t ← readTerm Γ f
    let ts ← readTerms Γ rest
    some (applyAll t ts)
  | .expr (.atom h :: first@(.expr vars) :: rest) => do
    let x ← symbolName h
    match binderCons Γ x, binderVars Γ vars with
    | some cons, some vs => do
      -- `(forall ((x T) …) body)`: the variables are bound while the rest is read,
      -- and the list is built with `cons`.
      let list ← assocHead Γ cons (vs.map fun (y, ty) => .var y ty)
      let ts ← readTerms (Γ.bindTerms (vs.map fun (y, ty) => (y, .var y ty))) rest
      some (applyAll (.const x) (list :: ts))
    | _, _ => do
      let t ← readTerm Γ first
      let ts ← readTerms Γ rest
      applyHead Γ x (t :: ts)
  | .expr (.atom h :: args) => do
    let x ← symbolName h
    let ts ← readTerms Γ args
    applyHead Γ x ts
  | .expr (f :: args) => do
    -- A head that is itself an expression is applied plainly.
    let t ← readTerm Γ f
    let ts ← readTerms Γ args
    some (applyAll t ts)

/-- The terms of a list of expressions, all in `Γ`. -/
def readTerms (Γ : Scope) : List Sexp → Option (List Term)
  | [] => some []
  | s :: ss => do
    let t ← readTerm Γ s
    let ts ← readTerms Γ ss
    some (t :: ts)

/-- The bindings of an `eo::define`, `((x t) …)`: each name with its term, read in `Γ`. -/
def defineBindings (Γ : Scope) : List Sexp → Option (List (String × Term))
  | [] => some []
  | .expr [.atom y, t] :: rest => do
    let name ← symbolName y
    let term ← readTerm Γ t
    let bs ← defineBindings Γ rest
    some ((name, term) :: bs)
  | _ => none

/-- A binder's variable list, `((x T) …)`: each name with its type, read in `Γ`. -/
def binderVars (Γ : Scope) : List Sexp → Option (List (String × Term))
  | [] => some []
  | .expr [.atom y, ty] :: rest => do
    let name ← symbolName y
    let t ← readTerm Γ ty
    let vs ← binderVars Γ rest
    some ((name, t) :: vs)
  | _ => none

end

/-! ## Declarations -/

/--
The parameters of a `define`, `((x T) …)`. Each type is read with the earlier
parameters in scope. A parameter with an attribute, such as `:implicit` or
`:list`, is outside the fragment.
-/
def defineParams (Γ : Scope) (i : Nat) : List Sexp → Option (List String)
  | [] => some []
  | .expr [.atom y, ty] :: rest => do
    let name ← symbolName y
    let _ ← readTerm Γ ty
    let names ← defineParams (Γ.bind name (.term (.param i))) (i + 1) rest
    some (name :: names)
  | _ => none

/--
What `(define f (params) body)` makes `f` stand for: its body, read where the
`define` is written, with the parameters as `param 0`, `param 1`, …
-/
def defineEntry (Γ : Scope) (params : List Sexp) (body : Sexp) : Option Entry := do
  let names ← defineParams Γ 0 params
  let Γ' := Γ.bindTerms (names.zipIdx.map fun (y, i) => (y, .param i))
  let t ← readTerm Γ' body
  some (.macro names.length t)

/-- A declaration's attribute, if it has one this fragment reads. -/
def readAttr (Γ : Scope) : List Sexp → Option (Option Attr)
  | [] => some none
  | [.atom ":right-assoc-nil", nil] => do some (some (.rightAssocNil (← readTerm Γ nil)))
  | [.atom ":left-assoc-nil", nil] => do some (some (.leftAssocNil (← readTerm Γ nil)))
  | [.atom ":right-assoc"] => some (some .rightAssoc)
  | [.atom ":left-assoc"] => some (some .leftAssoc)
  | [.atom ":chainable", .atom c] => do some (some (.chainable (← symbolName c)))
  | [.atom ":pairwise", .atom c] => do some (some (.pairwise (← symbolName c)))
  | [.atom ":arg-list", .atom c] => do some (some (.argList (← symbolName c)))
  | [.atom ":binder", .atom c] => do some (some (.binder (← symbolName c)))
  | _ => none

/-- Whether every parameter of a `declare-parameterized-const` is `:implicit`. -/
def allImplicit : List Sexp → Bool
  | [] => true
  | .expr [.atom _, _, .atom ":implicit"] :: rest => allImplicit rest
  | _ => false

/--
`Γ` with the implicit parameters of a `declare-parameterized-const`,
`((T Type :implicit) …)`, as `param i`, `param (i + 1)`, … Each parameter's type
is read with the earlier ones in scope.
-/
def implicitScope (Γ : Scope) (i : Nat) : List Sexp → Option Scope
  | [] => some Γ
  | .expr [.atom y, ty, .atom ":implicit"] :: rest => do
    let name ← symbolName y
    let _ ← readTerm Γ ty
    implicitScope (Γ.bind name (.term (.param i))) (i + 1) rest
  | _ => none

/-- How a parameter of a `declare-parameterized-const` is given. -/
inductive Passing where
  | implicit
  /-- `:opaque`: written as an argument, grouped with the constant. -/
  | opaqueArg
  /-- Written as an argument. -/
  | plainArg
  deriving DecidableEq

/--
The parameters of a `declare-parameterized-const`, `((x T attr) …)`, as
`param i`, `param (i + 1)`, …: the scope that binds them, and each one's type,
read with the earlier ones in scope, and how it is given.
-/
def readParams (Γ : Scope) (i : Nat) : List Sexp → Option (Scope × List (Term × Passing))
  | [] => some (Γ, [])
  | .expr (.atom y :: ty :: attr) :: rest => do
    let name ← symbolName y
    let t ← readTerm Γ ty
    let k ← match attr with
      | [] => some Passing.plainArg
      | [.atom ":implicit"] => some .implicit
      | [.atom ":opaque"] => some .opaqueArg
      | _ => none
    let (Γ', ps) ← readParams (Γ.bind name (.term (.param i))) (i + 1) rest
    some (Γ', (t, k) :: ps)
  | _ => none

/-- `t`'s argument types and result: `(-> a (-> b r))` is `[a, b]` and `r`. -/
def Term.functionType : Term → List Term × Term
  | .app (.app (.const "->") d) r => let (ds, res) := r.functionType; (d :: ds, res)
  | t => ([], t)

/--
The type ethos gives a constant declared with the parameters `ps` and the type
`ty`. Each parameter not `:implicit` becomes an argument, `:opaque` ones first,
as ethos requires: of the parameter's type, or `(eo::quote p)` if what follows
it mentions `p`, whose type must then be ground. A constant whose result
mentions a parameter that no argument's type does is *ambiguous*, which ethos
types otherwise, and has no type here.
-/
def declType (ty : Term) (ps : List (Term × Passing)) : Option Term := do
  let indexed := ps.zipIdx
  let opaques := indexed.filter (·.1.2 == .opaqueArg)
  let plains := indexed.filter (·.1.2 == .plainArg)
  if plains.any fun (_, i) => opaques.any fun (_, j) => i < j then none else
  let quoted (i : Nat) (pty t : Term) : Option Term :=
    if i ∈ t.params then (if pty.isGround then some (quoteType i pty) else none) else some pty
  let tp ← plains.foldr (fun ((pty, _), i) acc => do
    let t ← acc
    some (arrow (← quoted i pty t) t)) (some ty)
  let qs ← opaques.mapM fun ((pty, _), i) => quoted i pty tp
  let (args, res) := tp.functionType
  if res.params.any fun j => !((args ++ qs).any fun a => j ∈ a.params) then none else
  some (qs.foldr arrow tp)

/--
How many parameters of a `declare-parameterized-const` are written as
arguments, if each is plain, `:implicit` or `:opaque`. Ethos groups the written
ones with the constant, `(extract 1 0 v)` being `(_ (extract 1 0) v)`, and the
un-curried term is the same.
-/
def writtenParams : List Sexp → Option Nat
  | [] => some 0
  | .expr [.atom _, _, .atom ":implicit"] :: rest => writtenParams rest
  | .expr [.atom _, _, .atom ":opaque"] :: rest => (· + 1) <$> writtenParams rest
  | .expr [.atom _, _] :: rest => (· + 1) <$> writtenParams rest
  | _ => none

/--
What `(declare-const x T attr)` makes `x` stand for. If its attribute cannot be
read here, `x` is outside the fragment.
-/
def constEntry (Γ : Scope) (attrs : List Sexp) : Entry :=
  match readAttr Γ attrs with
  | some attr => .const attr
  | none => .outside

/-- Commands of a signature that introduce no term. -/
def termlessCommands : List String := ["declare-rule"]

/--
Commands of a signature whose name, the second element, this fragment does not
read. A `program` written other than with `:signature` is one.
-/
def outsideCommands : List String := ["declare-type", "program", "declare-oracle-fun"]

/--
`Γ` with the constant `x` declared as `e`, of type `ty`. A constant declared
again is overloaded: its `k`th declaration is the constant `x|k`. If an earlier
declaration is outside the fragment, or `x` names a program, so is `x`. Any
other name is declared at most once.
-/
def Scope.declareConst (Γ : Scope) (x : String) (e : Entry) (ty : Option Term) : Option Scope :=
  if (Γ.programs x).isSome then some (Γ.bind x .outside) else
  match Γ.find x with
  | none => some (Γ.declare x e ty)
  | some (.const a) =>
    some ((Γ.bind x (.overloaded [(x ++ "|2", e), (x, .const a)])).setType (x ++ "|2") ty)
  | some (.overloaded ds) =>
    let c := x ++ "|" ++ toString (ds.length + 1)
    some ((Γ.bind x (.overloaded ((c, e) :: ds))).setType c ty)
  | some .outside => some (Γ.bind x .outside)
  | some _ => none

/--
One case of the program `p`, `(($p pats…) body)`, read in `Γ`, which binds the
program's parameters. It needs one pattern for each of the `arity` arguments.
-/
def readCase (Γ : Scope) (p : String) (arity : Nat) : Sexp → Option (List Term × Term)
  | .expr [.expr (.atom h :: pats), body] => do
    if symbolName h ≠ some p then none else
    let ts ← readTerms Γ pats
    if ts.length ≠ arity then none else
    some (ts, ← readTerm Γ body)
  | _ => none

/--
The program `(program p (params) :signature (args) ret (cases))`, read in `Γ`.
Its parameters must carry no attribute. `p` is not in scope while its cases are
read, so a case that calls `p` cannot be read. A program declared without cases
is outside the fragment, since ethos lets cases be given later.
-/
def readProgram (Γ : Scope) (p : String) (params : List Sexp) (arity : Nat) :
    List Sexp → Option Program
  | [.expr cases] => do
    let names ← defineParams Γ 0 params
    let Γp := Γ.bindTerms (names.zipIdx.map fun (y, i) => (y, .param i))
    some ⟨arity, cases.map (readCase Γp p arity)⟩
  | [] => some ⟨arity, [none]⟩
  | _ => none

/--
The scope a signature leaves, read from `Γ`.

- `(declare-const x T attr)` declares the constant `x`, of type `T`.
- A constant declared again is overloaded (see `Scope.declareConst`).
- `(declare-parameterized-const x (params) T attr)` does the same when every
  parameter is `:implicit`. `T` and the nil terminator are read with the
  parameters as `param 0`, `param 1`, … A parameter that is plain or `:opaque` is
  written as an argument, so `x` is in the fragment with one only if it has no
  attribute, or `:binder` and that one parameter is the list. Its type is
  `declType`'s.
- `(declare-consts <numeral> T)`, and the like for the other categories, let
  literals of that category be written, of type `T`, in which `eo::self` stands
  for the literal.
- `(define f (params) body)` makes `f` a macro, or outside the fragment if its
  parameters or body cannot be read here.
- `(program p (params) :signature (args) ret (cases))` declares a program.
- `declare-rule` is skipped. `declare-type`, `declare-oracle-fun` and any other
  form of `program` make their name outside the fragment. Any other command has
  no meaning here.
-/
def elabSignature (Γ : Scope) : List Sexp → Option Scope
  | [] => some Γ
  | .expr (.atom "declare-const" :: .atom x :: ty :: attrs) :: rest => do
    let name ← symbolName x
    elabSignature (← Γ.declareConst name (constEntry Γ attrs) (readTerm Γ ty)) rest
  | .expr (.atom "declare-parameterized-const" :: .atom x :: .expr params :: ty :: attrs) :: rest => do
    let name ← symbolName x
    let entry := if allImplicit params then
        match implicitScope Γ 0 params with
        | some Γp => constEntry Γp attrs
        | none => .outside
      else
        match writtenParams params, readAttr Γ attrs with
        | some _, some none => .const none
        | some 1, some (some (.binder c)) => .const (some (.binder c))
        | _, _ => .outside
    let type := do
      let (Γp, ps) ← readParams Γ 0 params
      declType (← readTerm Γp ty) ps
    elabSignature (← Γ.declareConst name entry type) rest
  | .expr [.atom "declare-consts", .atom cat, ty] :: rest =>
    let lt := readTerm (Γ.bind "eo::self" (.term (.param 0))) ty
    elabSignature { Γ with
      literals := cat :: Γ.literals
      literalTypes := fun c => if c = cat then lt else Γ.literalTypes c } rest
  | .expr (.atom "define" :: .atom f :: .expr params :: body :: _) :: rest => do
    let name ← symbolName f
    if Γ.declared name then none else
    elabSignature (Γ.bind name ((defineEntry Γ params body).getD .outside)) rest
  | .expr (.atom "program" :: .atom x :: .expr params :: .atom ":signature" :: .expr args :: _ ::
      cases) :: rest => do
    let name ← symbolName x
    if Γ.declared name then elabSignature (Γ.bind name .outside) rest else
    match readProgram (Γ.bind name .outside) name params args.length cases with
    | some p => elabSignature { Γ.declare name (.const none) none with
        programs := fun y => if y = name then some p else Γ.programs y
        programCount := Γ.programCount + 1 } rest
    | none => elabSignature (Γ.bind name .outside) rest
  | .expr (.atom c :: .atom x :: _) :: rest =>
    if c ∈ termlessCommands then elabSignature Γ rest
    else if c ∈ outsideCommands then do
      let name ← symbolName x
      elabSignature (Γ.bind name .outside) rest
    else none
  | _ => none

/-! ## Proofs -/

/-- What a proof declares and assumes, as terms. -/
structure Proof where
  /-- The constants the proof declares, each with its type. -/
  consts : List (String × Term)
  /-- The term each assumption stands for, in order. -/
  assumptions : List Term
  deriving DecidableEq, Repr

/-- Commands of a proof that bear on no assumption. -/
def skippedProofCommands : List String :=
  ["step", "assume-push", "step-pop", "include", "reference"]

/-- What one command of a proof contributes. -/
inductive ProofStep where
  /-- The constant `x`, of type `t`. -/
  | declares (x : String) (t : Term)
  /-- An assumption, the term `t`. -/
  | assumes (t : Term)
  | nothing

/--
One command of a proof, read in `Γ`: the scope the next command is read in, and
what it contributes. `elabProofIn` describes the commands.
-/
def proofStep (Γ : Scope) : Sexp → Option (Scope × ProofStep)
  | .expr [.atom "declare-const", .atom x, ty] => do
    let name ← symbolName x
    if Γ.declared name then none else
    let t ← readTerm Γ ty
    some (Γ.declare name (.const none) (some t), .declares name t)
  | .expr (.atom "define" :: .atom f :: .expr params :: body :: _) => do
    let name ← symbolName f
    if Γ.declared name then none else
    let e ← defineEntry Γ params body
    some (Γ.bind name e, .nothing)
  | .expr [.atom "assume", .atom _, F] => do
    some (Γ, .assumes (← readTerm Γ F))
  | .expr (.atom c :: _) => if c ∈ skippedProofCommands then some (Γ, .nothing) else none
  | _ => none

/--
What a proof declares and assumes, read in `Γ`, the scope its signature left.

- `(declare-const x T)` declares the constant `x`.
- `(define f (params) body)` makes `f` a macro.
- `(assume @p F)` contributes the term `F` stands for.
- `step`, `assume-push` and `step-pop` are skipped: if a step is misread, a
  checker checks a different proof of the same assumptions. `include` and
  `reference` are skipped: the caller reads the signature and passes `Γ`.

A proof has no `let`, and cannot name an `eo::` operator.
-/
def elabProofIn (Γ : Scope) : List Sexp → Option Proof
  | [] => some ⟨[], []⟩
  | cmd :: rest => do
    let (Γ', step) ← proofStep Γ cmd
    let p ← elabProofIn Γ' rest
    match step with
    | .declares x t => some { p with consts := (x, t) :: p.consts }
    | .assumes t => some { p with assumptions := t :: p.assumptions }
    | .nothing => some p

/-- What a proof over the signature `sig` declares and assumes. -/
def elabProof (sig : Scope) (proof : List Sexp) : Option Proof :=
  elabProofIn { sig with inProof := true } proof

end Noesis.Eunoia
