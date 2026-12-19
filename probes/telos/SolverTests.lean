import TelosSolver

open Noesis Noesis.TelosSolver

run_cmd Lean.Elab.Command.liftCoreM do
  for thm in #[``solve_unsat_correct, ``solve_sat_correct] do
    let axioms ← Lean.collectAxioms thm
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on unexpected axiom {ax}"
    IO.println s!"{thm} axioms: {axioms}"

private def unsatCases : List (String × String) := [
  ("bool", "(set-logic QF_UF)
    (declare-const |flag| Bool)
    (assert |flag|)
    (assert (not |flag|))
    (check-sat)"),
  ("int", "(set-logic QF_LIA)
    (declare-const x Int)
    (assert (<= x 0))
    (assert (>= x 1))
    (check-sat)"),
  ("add", "(set-logic QF_LIA)
    (declare-const x Int)
    (assert (= (+ x 1) 0))
    (assert (= x 0))
    (check-sat)"),
  ("let", "(set-logic QF_UF)
    (declare-const p Bool)
    (declare-const q Bool)
    (assert (let ((s (or p q))) (not s)))
    (assert p)
    (check-sat)"),
  ("unused", "(set-logic QF_UF)
    (declare-const p Bool)
    (declare-const q Bool)
    (assert p)
    (assert (not p))
    (assert q)
    (check-sat)"),
  ("ops", "(set-logic QF_LIA)
    (declare-const x Int)
    (declare-const y Int)
    (assert (=> (and (> x 0) (> y 0)) (> (+ x y) 0)))
    (assert (not (> (+ x y) 0)))
    (assert (> x 0))
    (assert (> y 0))
    (check-sat)"),
  ("sub", "(set-logic QF_LIA)
    (declare-const x Int)
    (declare-fun y () Int)
    (assert (< (- x y) 0))
    (assert (>= x y))
    (check-sat)"),
  ("neg", "(set-logic QF_LIA)
    (declare-const x Int)
    (assert (<= (- x) 0))
    (assert (< x 0))
    (check-sat)"),
  ("mul", "(set-logic QF_NIA)
    (declare-const x Int)
    (assert (< (* x x) 0))
    (check-sat)"),
  ("parallel", "(set-logic QF_UF)
    (declare-const p Bool)
    (declare-const q Bool)
    (assert (let ((p q) (q p)) (and (not p) q)))
    (assert q)
    (check-sat)"),
  ("nested", "(set-logic QF_UF)
    (set-info :status unsat)
    (declare-const p Bool)
    (assert (let ((q p)) (let ((p false)) (and (not p) q))))
    (assert (not p))
    (check-sat)
    (exit)"),
  ("eq", "(set-logic QF_UF)
    (declare-const p Bool)
    (assert (= p (not p)))
    (check-sat)"),
  ("multi", "(set-logic QF_LIA)
    (declare-const x Int)
    (assert (and (= (+ x 1 2) 5) (<= x 0) (>= x 0)))
    (check-sat)"),
  ("falsehood", "(set-logic QF_UF)
    (assert false)
    (check-sat)")]

private def satCases : List (String × String) := [
  ("empty", "(set-logic QF_UF) (check-sat)"),
  ("unused constants", "(set-logic QF_LIA)
    (declare-const flag Bool) (declare-fun x () Int) (check-sat)"),
  ("singleton", "(set-logic QF_UF)
    (declare-const |flag| Bool) (assert (not flag)) (check-sat)"),
  ("duplicate assertions", "(set-logic QF_UF)
    (declare-const p Bool) (assert p) (assert p) (check-sat)"),
  ("negative integer", "(set-logic QF_LIA)
    (declare-const x Int) (assert (= x (- 2))) (check-sat)"),
  ("two integer values", "(set-logic QF_LIA)
    (declare-const x Int) (declare-const y Int)
    (assert (= x 1)) (assert (= y 2)) (assert (< x y)) (check-sat)"),
  ("mixed assignments", "(set-logic QF_LIA)
    (declare-const x Int) (declare-const |unused| Int) (declare-const a Bool)
    (assert (not a)) (assert (= a (> x 0))) (assert (< x 0)) (check-sat)"),
  ("parallel shadowing", "(set-logic QF_LIA)
    (declare-const x Int) (assert (= x 7))
    (assert (let ((x 0) (y x)) (and (= y 7) (= x 0)))) (check-sat) (exit)"),
  ("quoted symbol", "(set-logic QF_LIA)
    (declare-const |a b| Int) (assert (= |a b| 9)) (check-sat)")]

private def refused : List (String × String) := [
  ("empty text", ""),
  ("two queries", "(set-logic QF_UF) (assert false) (check-sat) (check-sat)"),
  ("after exit", "(set-logic QF_UF) (check-sat) (exit) (assert false)"),
  ("no check-sat", "(set-logic QF_UF) (assert false)"),
  ("assuming", "(set-logic QF_UF) (check-sat-assuming (false))"),
  ("ill-sorted", "(set-logic QF_LIA) (assert false) (assert 1) (check-sat)"),
  ("duplicate declaration", "(set-logic QF_LIA)
    (declare-const x Int) (declare-const |x| Bool) (check-sat)"),
  ("function", "(set-logic QF_UF) (declare-fun f (Bool) Bool) (check-sat)"),
  ("quantifier", "(set-logic QF_UF) (assert (forall ((x Bool)) x)) (check-sat)")]

private def check (sig : Eunoia.Scope) (name text : String) (expected : Telos.Solver.Answer)
    (u : Telos.Preprocess.UserOptions := {}) (viaSat : Bool := false) : IO Unit := do
  match solve sig text u viaSat with
  | .error msg => throw (IO.userError s!"{name}: {msg}")
  | .ok a =>
    unless a == expected do
      throw (IO.userError s!"{name}: expected {repr expected}, got {repr a}")
    IO.println s!"{name}: {repr a}"

/-- Test the comparison itself by substituting another well-formed script. -/
private def mismatch (sig : Eunoia.Scope) (name text other : String) : IO Unit := do
  let .ok sc := Telos.Frontend.readScript other | throw (IO.userError "bad fixture")
  match certify sig text sc with
  | .error "unsupported assertion or disagreement with the Telos input" =>
    IO.println s!"{name}: disagreement detected"
  | .error msg => throw (IO.userError s!"{name}: unexpected error {msg}")
  | .ok _ => throw (IO.userError s!"{name}: accepted unrelated input")

def main (args : List String) : IO Unit := do
  let [sigFile] := args | throw (IO.userError "usage: SolverTests.lean SIGNATURE")
  let some sig := Eunoia.readSignatureText Eunoia.Scope.builtin (← IO.FS.readFile sigFile)
    | throw (IO.userError "could not read the signature")
  for (name, text) in unsatCases do check sig name text .unsat
  for (name, text) in satCases do check sig name text .sat
  for (name, text) in refused do
    match solve sig text with
    | .error _ => IO.println s!"{name}: rejected"
    | .ok a => throw (IO.userError s!"{name}: unexpected answer {repr a}")
  let choice := "(set-logic QF_UF) (declare-const p Bool) (declare-const q Bool)
    (assert (or p q)) (assert (or (not p) (not q))) (check-sat)"
  check sig "via SAT" choice .sat {} true
  check sig "resource limit" choice .unknown { rlimit := 1 } true
  let query := fun x => s!"(set-logic QF_UF) (declare-const p Bool) (declare-const q Bool)
    (assert p) (assert {x}) (check-sat)"
  mismatch sig "opposite answer" (query "(not p)") (query "p")
  mismatch sig "other variable" (query "(not q)") (query "(not p)")
  mismatch sig "missing assertion" (query "(not p)")
    "(set-logic QF_UF) (declare-const p Bool) (assert p) (check-sat)"
