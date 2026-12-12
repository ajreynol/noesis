import Noesis.Sexp

/-!
# Eunoia: the term an expression stands for

The Eunoia user manual defines a term by building it. Sugar is expanded, a
`define` is expanded, and what is left is the term. So this definition builds a
term too. It is the reading ethos gives a file, written down. Whether the term is
well typed, and what it evaluates to, are not part of it.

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

**A declared type does not matter.** Which term `(< a b)` stands for depends
on the attribute `<` was declared with, not on its type, so a type that only
typing could read, such as CPC's `(-> T T (eo::requires ($is_arith_type T) true
Bool))`, leaves `<` in the fragment. Types matter to the term only through
overloading and parametric nil terminators, which are outside it.

**Literals are read as ethos reads them.** `-5` is a numeral, and `2/4` is the
rational `1/2`. In a proof, a decimal is a rational, so `0.5` is `1/2`, and a
hexadecimal is a binary, so `#xA` is `#b1010`. A signature keeps them apart,
and this fragment does not read decimals or hexadecimals there. Each category
needs its `declare-consts`.

**The first fragment** covers `declare-const`, `declare-parameterized-const`
whose parameters are implicit, or are written as arguments when it has no
attribute but `:binder`, `declare-consts`, and `define` whose parameters carry
no attribute. Its attributes are
`:right-assoc-nil` and `:left-assoc-nil` with a nil that names no parameter,
`:right-assoc`, `:left-assoc`, `:chainable`, `:pairwise`, `:arg-list` and
`:binder`. Of Eunoia's evaluation it has only `eo::var`, because CPC's `@var` is a
`define` over it.

It leaves out overloading and everything else that needs types, `:list`
parameters, parametric nil terminators, `:let-binder`, decimals and
hexadecimals in a signature, numerals with a leading zero, `as` and `!`, and
every other `eo::` operator. A
declaration it cannot read makes its name *outside*: an expression that uses the
name has no meaning here, and a parser may refuse it.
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
  /-- A `define` of `arity` parameters. `body` mentions them as `param 0`, `param 1`, … -/
  | macro (arity : Nat) (body : Term)
  /-- A term: a variable a binder introduced, or a parameter while a body is read. -/
  | term (t : Term)
  /-- Declared by a command, or in a form, that this fragment does not read. -/
  | outside

/-- What every name in scope stands for. -/
structure Scope where
  find : String → Option Entry
  /-- The literal categories that `declare-consts` has given a type. -/
  literals : List String
  /-- Whether the file being read is a proof, which may not name an `eo::` operator. -/
  inProof : Bool

/-- `Γ` with `x` now standing for `e`. Any outer `x` is hidden, not changed. -/
def Scope.bind (Γ : Scope) (x : String) (e : Entry) : Scope :=
  { Γ with find := fun y => if y = x then some e else Γ.find y }

/-- `Γ` with each name bound to its term, in order. -/
def Scope.bindTerms (Γ : Scope) : List (String × Term) → Scope
  | [] => Γ
  | (x, t) :: rest => (Γ.bind x (.term t)).bindTerms rest

/-- What a name written in the file stands for. A proof cannot name an `eo::` operator. -/
def Scope.lookup (Γ : Scope) (x : String) : Option Entry :=
  if Γ.inProof ∧ x.startsWith "eo::" then none else Γ.find x

/-- Whether `x` is already declared or defined. -/
def Scope.declared (Γ : Scope) (x : String) : Bool := (Γ.find x).isSome

/-- The builtins: `Type`, Booleans, `eo::List` and `eo::var`. -/
def Scope.builtin : Scope where
  find
    | "Type" | "Bool" | "true" | "false" | "eo::List" | "eo::List::nil" | "eo::var" =>
      some (.const none)
    | "eo::List::cons" => some (.const (some (.rightAssocNil (.const "eo::List::nil"))))
    | "->" => some (.const (some .rightAssoc))
    | _ => none
  literals := []
  inProof := false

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
    | some (.macro 0 body) => some body
    | some (.term t) => some t
    | _ => none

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

/-- What the symbol `x`, written at the head of an application, stands for. -/
def head (Γ : Scope) (x : String) : Option Head := headOf Γ x (Γ.lookup x)

/--
What a name that a declaration refers to stands for, such as the `cons` of
`:binder cons`. It was written in the signature, so a proof may use it even if
it is an `eo::` name.
-/
def declHead (Γ : Scope) (x : String) : Option Head := headOf Γ x (Γ.find x)

/-- The constant `x` names, applied to `ts` with its associativity. -/
def assocHead (Γ : Scope) (x : String) (ts : List Term) : Option Term :=
  match declHead Γ x with
  | some (.sugar c attr) => assoc c attr ts
  | _ => none

/-- The nil terminator of the combiner `x`, if it has one. -/
def nilOf (Γ : Scope) (x : String) : Option Term :=
  match declHead Γ x with
  | some (.sugar _ (some (.rightAssocNil nil))) => some nil
  | some (.sugar _ (some (.leftAssocNil nil))) => some nil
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
The symbol `x` applied to `ts`. A `define` of `n` parameters needs exactly `n`
arguments.
-/
def applyHead (Γ : Scope) (x : String) (ts : List Term) : Option Term :=
  match head Γ x with
  | some (.sugar c attr) => desugar Γ c attr ts
  | some (.macro 0 body) => some (applyAll body ts)
  | some (.macro n body) => if ts.length = n then some (body.instantiate ts) else none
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
read here, `x` is outside the fragment. Its type does not matter.
-/
def constEntry (Γ : Scope) (attrs : List Sexp) : Entry :=
  match readAttr Γ attrs with
  | some attr => .const attr
  | none => .outside

/-- Commands of a signature that introduce no term. -/
def termlessCommands : List String := ["declare-rule"]

/-- Commands of a signature whose name, the second element, this fragment does not read. -/
def outsideCommands : List String := ["declare-type", "program", "declare-oracle-fun"]

/-- Whether declaring the constant `x` overloads one already declared. -/
def overloads (Γ : Scope) (x : String) : Bool :=
  match Γ.find x with
  | some (.const _) | some .outside => true
  | _ => false

/--
The scope a signature leaves, read from `Γ`.

- `(declare-const x T attr)` declares the constant `x`.
- A constant declared again is overloaded. Ethos chooses between its
  declarations by type, so the name is outside the fragment. Any other name is
  declared at most once.
- `(declare-parameterized-const x (params) T attr)` does the same when every
  parameter is `:implicit`. A nil terminator that names a parameter is
  parametric, and makes `x` outside the fragment. A parameter that is plain or
  `:opaque` is written as an argument, so `x` is in the fragment with one only if
  it has no attribute, or `:binder` and that one parameter is the list.
- `(declare-consts <numeral> T)`, and the like for the other categories, let
  literals of that category be written.
- `(define f (params) body)` makes `f` a macro, or outside the fragment if its
  parameters or body cannot be read here.
- `declare-rule` is skipped. `declare-type`, `program` and `declare-oracle-fun`
  make their name outside the fragment. Any other command has no meaning here.
-/
def elabSignature (Γ : Scope) : List Sexp → Option Scope
  | [] => some Γ
  | .expr (.atom "declare-const" :: .atom x :: _ :: attrs) :: rest => do
    let name ← symbolName x
    if overloads Γ name then elabSignature (Γ.bind name .outside) rest else
    if Γ.declared name then none else
    elabSignature (Γ.bind name (constEntry Γ attrs)) rest
  | .expr (.atom "declare-parameterized-const" :: .atom x :: .expr params :: _ :: attrs) :: rest => do
    let name ← symbolName x
    if overloads Γ name then elabSignature (Γ.bind name .outside) rest else
    if Γ.declared name then none else
    let entry := if allImplicit params then constEntry Γ attrs else
      match writtenParams params, readAttr Γ attrs with
      | some _, some none => .const none
      | some 1, some (some (.binder c)) => .const (some (.binder c))
      | _, _ => .outside
    elabSignature (Γ.bind name entry) rest
  | .expr [.atom "declare-consts", .atom cat, _] :: rest =>
    elabSignature { Γ with literals := cat :: Γ.literals } rest
  | .expr (.atom "define" :: .atom f :: .expr params :: body :: _) :: rest => do
    let name ← symbolName f
    if Γ.declared name then none else
    elabSignature (Γ.bind name ((defineEntry Γ params body).getD .outside)) rest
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
  | .expr [.atom "declare-const", .atom x, ty] :: rest => do
    let name ← symbolName x
    if Γ.declared name then none else
    let t ← readTerm Γ ty
    let p ← elabProofIn (Γ.bind name (.const none)) rest
    some { p with consts := (name, t) :: p.consts }
  | .expr (.atom "define" :: .atom f :: .expr params :: body :: _) :: rest => do
    let name ← symbolName f
    if Γ.declared name then none else
    let e ← defineEntry Γ params body
    elabProofIn (Γ.bind name e) rest
  | .expr [.atom "assume", .atom _, F] :: rest => do
    let t ← readTerm Γ F
    let p ← elabProofIn Γ rest
    some { p with assumptions := t :: p.assumptions }
  | .expr (.atom c :: _) :: rest =>
    if c ∈ skippedProofCommands then elabProofIn Γ rest else none
  | _ => none

/-- What a proof over the signature `sig` declares and assumes. -/
def elabProof (sig : Scope) (proof : List Sexp) : Option Proof :=
  elabProofIn { sig with inProof := true } proof

end Noesis.Eunoia
