import TelosTheories

open Noesis Noesis.LogosTheories Noesis.TelosTheories

run_cmd Lean.Elab.Command.liftCoreM do
  for thm in #[``solve_unsat_correct, ``solve_sat_correct] do
    let axioms ← Lean.collectAxioms thm
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on unexpected axiom {ax}"
    IO.println s!"{thm} axioms: {axioms}"

private def list := "(declare-datatypes ((Lst 0)) (((nil) (cons (head Int) (tail Lst)))))"

private def unsatCases : List (String × String) := [
  ("functions", "(declare-sort U 0) (declare-fun f (U) U) (declare-const a U)
    (assert (= (f a) a)) (assert (distinct (f (f a)) a))"),
  ("reals", "(declare-const x Real) (assert (< x 0.5)) (assert (> (* 2 x) 1))"),
  ("integers and reals", "(declare-const n Int) (declare-const x Real)
    (assert (= x n)) (assert (= n 1)) (assert (> x 1.5))"),
  ("arrays", "(declare-const a (Array Int Int)) (declare-const i Int)
    (assert (distinct (select (store a i 5) i) 5))"),
  ("bit-vectors", "(declare-const x (_ BitVec 8))
    (assert (distinct (bvand x #x0f) (bvand #x0f x)))"),
  ("bit-vector constants", "(assert (distinct (bvadd (_ bv3 4) #b0001) ((_ zero_extend 1) #b100)))"),
  ("strings", "(declare-const s String) (assert (= (str.len s) 2))
    (assert (= (str.++ s \"a\") \"ba\"))"),
  ("escapes", "(assert (distinct (str.len \"\\u{61}\"\"\") 2))"),
  ("regular expressions", "(assert (str.in_re \"abc\" (re.* (str.to_re \"ab\"))))"),
  ("sequences", "(declare-const x Int) (assert (distinct (seq.len (seq.unit x)) 1))"),
  ("sets", "(declare-const s (Set Int)) (assert (= s (as set.empty (Set Int))))
    (assert (set.member 3 s))"),
  ("constructors", list ++ " (assert (= (cons 1 nil) nil))"),
  ("selectors", list ++ " (declare-const x Lst) (assert (= x (cons 1 nil))) (assert (= (head x) 2))"),
  ("testers", list ++ " (declare-const x Lst) (assert (= x nil)) (assert ((_ is cons) x))"),
  ("ascribed constructor", list ++ " (assert (distinct (as nil Lst) nil))"),
  ("updaters", list ++ " (assert (distinct ((_ update head) (cons 1 nil) 2) (cons 2 nil)))"),
  ("mutual datatypes", "(declare-datatypes ((T 0) (F 0))
      (((node (label Int) (children F))) ((none) (more (first T) (rest F)))))
    (declare-const t T) (assert (= (children t) none)) (assert ((_ is more) (children t)))"),
  ("defined sort", "(define-sort Bits () (_ BitVec 2)) (declare-const x Bits)
    (assert (= x #b00)) (assert (= (bvnot x) #b00))"),
  ("defined function", "(define-fun twice ((x Int)) Int (* 2 x))
    (assert (= (twice 3) 7))"),
  ("numeral for a real", "(define-fun x () Real 7) (assert (distinct (to_int x) 7))"),
  ("numeral argument", "(define-fun f ((x Real)) Int (to_int x)) (assert (distinct (f 3) 3))"),
  ("one argument", "(declare-const p Bool) (assert (and p)) (assert (not p))")]

private def satCases : List (String × String) := [
  ("bit-vector model", "(declare-const x (_ BitVec 4)) (assert (= (bvadd x #x1) #x0))"),
  ("array model", "(declare-const a (Array Int Int)) (assert (= (select a 1) 2))"),
  ("datatype model", list ++ " (declare-const x Lst) (assert ((_ is cons) x))"),
  -- The value of a selector for another constructor is the model's choice.
  ("wrong selector", list ++ " (assert (= (head nil) 7))"),
  ("division by zero", "(declare-const x Int) (assert (= (div x 0) 5))")]

private def refused : List (String × String) := [
  ("ill-sorted", "(assert (= #b01 #b001))"),
  ("wrong width", "(declare-const x (_ BitVec 0)) (assert false)"),
  ("unused ill-sorted", "(assert false) (assert (str.len 3))"),
  ("unused ill-sorted definition", "(define-fun x () Bool 1) (assert false)"),
  ("unused ill-sorted function", "(define-fun f ((x Int)) Bool (str.len x)) (assert false)"),
  ("result of another sort", "(define-fun f ((x Int)) Bool x) (assert false)"),
  ("ill-sorted argument", "(define-fun f ((x Int)) Int 3) (assert (= (f true) 4))"),
  ("unknown sort", "(define-fun f ((x T)) Int 3) (assert false)"),
  ("missing argument", list ++ " (assert (= (cons 1) nil))"),
  ("field of another sort", list ++ " (assert (= (cons true nil) nil))"),
  ("ascribed to another sort", list ++ " (assert (= (as nil Int) nil)) (assert false)"),
  ("no value", "(declare-datatypes ((S 0)) (((s (next S))))) (assert false)"),
  ("repeated constructor", "(declare-datatypes ((A 0) (B 0)) (((c)) ((c)))) (assert false)"),
  ("datatype with parameters", "(declare-datatypes ((L 1)) ((par (T) ((e) (c (h T))))))
    (assert false)"),
  ("operator redeclared as tester", list ++ " (assert ((_ is head) nil)) (assert false)")]

private def script (body : String) : String := s!"(set-logic ALL) {body} (check-sat)"

private def check (name body : String) (expected : Telos.Solver.Answer) : IO Unit := do
  match solve (script body) with
  | .error msg => throw (IO.userError s!"{name}: {msg}")
  | .ok a =>
    unless a == expected do
      throw (IO.userError s!"{name}: expected {repr expected}, got {repr a}")
    IO.println s!"{name}: {repr a}"

/-- Compare the text with the script of another text. -/
private def mismatch (name body other : String) : IO Unit := do
  let .ok sc := Telos.Frontend.readScript (script other) | throw (IO.userError "bad fixture")
  match certify (script body) sc with
  | .error "Noesis and Telos read this problem differently" =>
    IO.println s!"{name}: disagreement detected"
  | .error msg => throw (IO.userError s!"{name}: unexpected error {msg}")
  | .ok _ => throw (IO.userError s!"{name}: accepted another problem")

/-- `y_n` stands for `2 ^ n` additions. -/
private def nested (n : Nat) : String :=
  (List.range n).foldr (fun i body => s!"(let ((y{i + 1} (+ y{i} y{i}))) {body})") s!"(> y{n} 0)"

def main : IO Unit := do
  for (name, body) in unsatCases do check name body .unsat
  for (name, body) in satCases do check name body .sat
  for (name, body) in refused do
    match solve (script body) with
    | .error _ => IO.println s!"{name}: rejected"
    | .ok a => throw (IO.userError s!"{name}: unexpected answer {repr a}")
  let bits := fun f => s!"(declare-const x (_ BitVec 4)) (assert (= ({f} x #x1) #x0))"
  mismatch "other operator" (bits "bvadd") (bits "bvsub")
  mismatch "signed comparison" (bits "bvadd" ++ "(assert (bvslt x #x1))")
    (bits "bvadd" ++ "(assert (bvult x #x1))")
  mismatch "other width" "(assert (= #b01 #b01))" "(assert (= #b001 #b001))"
  mismatch "other field" (list ++ "(assert (= (tail (cons 1 nil)) nil))")
    (list ++ "(assert (= (cons 1 nil) nil))")
  mismatch "other constructor order" (list ++ "(assert (= nil nil))")
    ("(declare-datatypes ((Lst 0)) (((cons (head Int) (tail Lst)) (nil))))" ++ "(assert (= nil nil))")
  mismatch "missing assertion" "(assert (= \"a\" \"b\")) (assert false)" "(assert (= \"a\" \"b\"))"
  match solve (script s!"(declare-const y0 Int) (assert {nested 40})") with
  | .error "this problem is too large to compare without sharing" => IO.println "nested lets: rejected"
  | .error msg => throw (IO.userError s!"nested lets: unexpected error {msg}")
  | .ok _ => throw (IO.userError "nested lets: expected a size limit")
