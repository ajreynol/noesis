import Noesis.SmtLib

/-!
# The three parser bugs of logos #552, against the SMT-LIB definition

Each bug made logos read an assumption as a formula other than the one written,
and then refute that other formula. The fix said nothing about what the right
reading was. It changed the parser until the witnesses read differently.

The witnesses were proofs. Two of them use `let`, which a CPC proof may not
contain, so here each is written as a problem file instead, with `assert` for
`assume` and `define-fun` for `define`. The `let` bug was in every reader of
problem files that logos's authors compared it with, so the problem-file form is
the one that matters for them too. `Noesis.Probes` checks witness 1 as a proof.

Each witness is given its meaning in a small model of Booleans and integers.
Two theorems follow for each: the text as written is satisfiable, and the
formula logos used to read is not. So a parser that produced the old reading
cannot be proved to agree with the definition. The theorem it would need is
false, and the witness is the counterexample.
-/

namespace Noesis.Examples

open Noesis.SmtLib

inductive Val where
  | prop (p : Prop)
  | int (n : Int)

inductive Ty where
  | bool
  | int

def toySort : Syntax.SortExpr → Option Ty
  | .name "Bool" => some .bool
  | .name "Int" => some .int
  | _ => none

def toyInSort : Ty → Val → Prop
  | .bool, .prop _ => True
  | .int, .int _ => True
  | _, _ => False

def toyOp : String → Option (List Val → Option Val)
  | "true" => some fun | [] => some (.prop True) | _ => none
  | "false" => some fun | [] => some (.prop False) | _ => none
  | "not" => some fun | [.prop p] => some (.prop (¬p)) | _ => none
  | "=" => some fun
    | [.int a, .int b] => some (.prop (a = b))
    | [.prop p, .prop q] => some (.prop (p = q))
    | _ => none
  | _ => none

/--
Booleans and integers. A Boolean value is a proposition, so a quantifier's value
needs no decision procedure. Logos's model uses Booleans and a classical choice
instead. The two agree on which assumptions hold.
-/
abbrev Toy : Structure where
  Val := Val
  Ty := Ty
  sort := toySort
  inSort := toyInSort
  bool := .prop
  numeral n := some (.int n)
  op := toyOp
  apply _ _ := none

/--
Work out what a concrete file means: unfold the definition and evaluate the
toy model. Extra lemmas go in brackets, as with `simp`.
-/
syntax "meaning_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? :
  tactic

macro_rules
  | `(tactic| meaning_simp $[[$extra,*]]? $[$loc]?) => do
    let extra := extra.map (·.getElems) |>.getD #[]
    `(tactic| simp [problemMeaning, meaning, Syntax.problem, Syntax.resolve,
      Syntax.readNumerals, Syntax.Expr.numerals_false, Syntax.expandSorts,
      Syntax.Command.bindsSort, Syntax.command, Syntax.term,
      Syntax.symbol, Syntax.terms, Syntax.bindings, Syntax.sort, Syntax.sortedVar, List.mapM, List.mapM.loop,
      denote, denoteList, letBindings, denoteAtom, applyName, Entry.applyTo,
      quantify, paramNames, sorts, symbolName, numeralValue, reservedWords,
      Env.bind, Env.bindAll, Env.bindEntries, Env.empty, Toy, toySort, toyInSort, toyOp,
      Structure.true, Option.bind_some, $extra,*] $[$loc]?)

set_option linter.unusedSimpArgs false

open Sexp

/-- `(declare-const x Int)` -/
def declX : Sexp := expr [atom "declare-const", atom "x", atom "Int"]

/-- `(assert (= x 5))` -/
def xIs5 : Sexp := expr [atom "assert", expr [atom "=", atom "x", atom "5"]]

/-- `(check-sat)` -/
def checkSat : Sexp := expr [atom "check-sat"]

/-! ## 1. `|x|` and `x` are one symbol -/

/--
```
(declare-const x Int)
(assert (= x 5))
(assert (exists ((|x| Int)) (= x 6)))
(check-sat)
```
The `x` in `(= x 6)` is the bound one, so the second assertion says that some
integer is 6.
-/
def quoting : List Sexp :=
  [declX, xIs5,
   expr [atom "assert",
     expr [atom "exists", expr [expr [atom "|x|", atom "Int"]],
       expr [atom "=", atom "x", atom "6"]]],
   checkSat]

/-- Logos before #552 read the second assertion as `(= x 6)` about the declared `x`. -/
def quotingMisread : List Sexp :=
  [declX, xIs5,
   expr [atom "assert", expr [atom "=", atom "x", atom "6"]],
   checkSat]

/-- With `x` = 5, both assertions hold: 6 is the witness for the second. -/
theorem quoting_satisfiable : Satisfiable Toy quoting := by
  refine ⟨fun _ => .int 5, ?_⟩
  meaning_simp [quoting, declX, xIs5, checkSat]
  exact ⟨Val.int 6, trivial, by simp⟩

/-- No `x` is both 5 and 6. -/
theorem quotingMisread_unsatisfiable : ¬ Satisfiable Toy quotingMisread := by
  rintro ⟨I, r, h, -, hall⟩
  meaning_simp [quotingMisread, declX, xIs5, checkSat] at h
  generalize I "x" = x at h
  cases x with
  | prop =>
    -- `x` is not an integer, so neither assertion has a value.
    obtain rfl := Option.some.inj h
    simp at hall
  | int n =>
    obtain rfl := Option.some.inj h
    meaning_simp at hall
    omega

/-! ## 2. A definition is read where it is written -/

/--
```
(declare-const x Int)
(define-fun f ((y Int)) Bool (= x y))
(assert (let ((x 3)) (not (f x))))
(check-sat)
```
The `x` in `f`'s body is the declared one, so the assertion says that `x` is
not 3.
-/
def scope : List Sexp :=
  [declX,
   expr [atom "define-fun", atom "f", expr [expr [atom "y", atom "Int"]], atom "Bool",
     expr [atom "=", atom "x", atom "y"]],
   expr [atom "assert",
     expr [atom "let", expr [expr [atom "x", atom "3"]],
       expr [atom "not", expr [atom "f", atom "x"]]]],
   checkSat]

/-- Logos before #552 read the assertion as `(not (= 3 3))`. -/
def scopeMisread : List Sexp :=
  [declX,
   expr [atom "assert", expr [atom "not", expr [atom "=", atom "3", atom "3"]]],
   checkSat]

/-- With `x` = 0, the assertion holds. -/
theorem scope_satisfiable : Satisfiable Toy scope := by
  refine ⟨fun _ => .int 0, ?_⟩
  meaning_simp [scope, declX, checkSat]

/-- `(not (= 3 3))` holds under no interpretation. -/
theorem scopeMisread_unsatisfiable : ¬ Satisfiable Toy scopeMisread := by
  rintro ⟨I, r, h, -, hall⟩
  meaning_simp [scopeMisread, declX, checkSat] at h
  obtain rfl := Option.some.inj h
  meaning_simp at hall

/-! ## 3. `let` does not capture -/

/--
```
(assert (exists ((x Int)) (let ((y x)) (exists ((x Int)) (not (= y x))))))
(check-sat)
```
`y` is the outer `x`, so the assertion says that two integers differ.
-/
def capture : List Sexp :=
  [expr [atom "assert",
    expr [atom "exists", expr [expr [atom "x", atom "Int"]],
      expr [atom "let", expr [expr [atom "y", atom "x"]],
        expr [atom "exists", expr [expr [atom "x", atom "Int"]],
          expr [atom "not", expr [atom "=", atom "y", atom "x"]]]]]],
   checkSat]

/-- Substituting `y := x` under the inner binder gives `∃x. ∃x. ¬(x = x)`. -/
def captureMisread : List Sexp :=
  [expr [atom "assert",
    expr [atom "exists", expr [expr [atom "x", atom "Int"]],
      expr [atom "exists", expr [expr [atom "x", atom "Int"]],
        expr [atom "not", expr [atom "=", atom "x", atom "x"]]]]],
   checkSat]

/-- 0 and 1 differ. -/
theorem capture_satisfiable : Satisfiable Toy capture := by
  refine ⟨fun _ => .int 0, ?_⟩
  meaning_simp [capture, checkSat]
  exact ⟨Val.int 0, trivial, Val.int 1, trivial, by simp⟩

/-- No integer differs from itself. -/
theorem captureMisread_unsatisfiable : ¬ Satisfiable Toy captureMisread := by
  rintro ⟨I, r, h, -, hall⟩
  meaning_simp [captureMisread, checkSat] at h
  obtain rfl := Option.some.inj h
  meaning_simp at hall
  obtain ⟨-, b, -, hb⟩ := hall
  cases b <;> simp at hb

end Noesis.Examples
