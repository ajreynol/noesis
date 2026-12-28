import TelosAnswers

open Noesis Noesis.LogosTheories Noesis.TelosTheories

run_cmd Lean.Elab.Command.liftCoreM do
  for thm in #[``solve_unsat_correct, ``solve_sat_correct] do
    let axioms ← Lean.collectAxioms thm
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on unexpected axiom {ax}"
    IO.println s!"{thm} axioms: {axioms}"

private def list := "(declare-datatypes ((Lst 0)) (((nil) (cons (head Int) (tail Lst)))))"

private def lists := "(declare-datatypes ((List 1))
  ((par (T) ((nil) (cons (head T) (tail (List T)))))))"
private def pairs := "(declare-datatypes ((Pair 2)) ((par (X Y) ((pair (fst X) (snd Y))))))"
private def boxes := "(declare-datatypes ((Box 1)) ((par (T) ((empty) (box (open T))))))"
-- `(P Int)` is the sort of a field and an argument of another instance. Telos once made two sorts of it.
private def parametric := "(declare-datatypes ((P 1) (D 0) (U 0)) ((par (X) ((p (x X))))
  ((d (f (P Int)) (g (P (P Int))) (h (P U)) (k U))) ((a) (b)))) (declare-const e D)"
-- Telos once gave wrong answers for a datatype of this name.
private def type := "(declare-datatypes ((Type 0)) (((a) (b)))) (declare-const x Type) (declare-const p Bool)"

private def unsatCases : List (String × String) := [
  ("falsehood", "(assert false)"),
  ("integers", "(declare-const x Int) (declare-fun y () Int)
    (assert (=> (and (> x 0) (> y 0)) (> (+ x y) 0))) (assert (< (- x (- y)) 1))
    (assert (> x 0)) (assert (> y 0))"),
  ("parallel let", "(declare-const p Bool) (declare-const q Bool)
    (assert (let ((p q) (q p)) (and (not p) q))) (assert q)"),
  ("nested let", "(declare-const p Bool)
    (assert (let ((q p)) (let ((p false)) (and (not p) q)))) (assert (not p))"),
  ("capture", "(declare-fun r (Int Int) Bool) (assert (forall ((x Int))
    (let ((y x)) (forall ((x Int)) (r y x))))) (assert (not (r 1 2)))"),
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
  ("ascribed local variable with the name of a constructor", list ++ " (declare-const x Lst)
    (assert (let ((nil x)) (distinct (as nil Lst) x)))"),
  ("ascribed quantified variable with the name of a constructor", list ++ "
    (assert (exists ((nil Lst)) (distinct (as nil Lst) nil)))"),
  ("ascribed constant", "(declare-const x Int) (assert (distinct (as x Int) x))"),
  ("ascribed function", "(declare-fun f (Int) Bool) (assert (distinct ((as f Bool) 1) (f 1)))"),
  ("ascribed constant with the name of an operator",
    "(declare-const seq.empty String) (assert (distinct (as seq.empty String) seq.empty))"),
  ("divisibility", "(declare-const x Int) (assert ((_ divisible 6) x)) (assert (not ((_ divisible 3) x)))"),
  ("updaters", list ++ " (assert (distinct ((_ update head) (cons 1 nil) 2) (cons 2 nil)))"),
  ("mutual datatypes", "(declare-datatypes ((T 0) (F 0))
      (((node (label Int) (children F))) ((none) (more (first T) (rest F)))))
    (declare-const t T) (assert (= (children t) none)) (assert ((_ is more) (children t)))"),
  ("datatype called Type", type ++ " (assert false)"),
  ("defined sort", "(define-sort Bits () (_ BitVec 2)) (declare-const x Bits)
    (assert (= x #b00)) (assert (= (bvnot x) #b00))"),
  ("defined function", "(define-fun twice ((x Int)) Int (* 2 x))
    (assert (= (twice 3) 7))"),
  ("numeral for a real", "(define-fun x () Real 7) (assert (distinct (to_int x) 7))"),
  ("defined constant", "(define-const x Real 7) (assert (distinct (to_int x) 7))"),
  ("numeral argument", "(define-fun f ((x Real)) Int (to_int x)) (assert (distinct (f 3) 3))"),
  ("one argument", "(declare-const p Bool) (assert (and p)) (assert (not p))"),
  ("two instances", lists ++ " (declare-const x (List Int)) (declare-const y (List Bool))
    (assert (= x (cons 1 (as nil (List Int))))) (assert (= y (cons true (as nil (List Bool)))))
    (assert (= (head x) 2)) (assert (head y))"),
  ("applied constructor of an instance", lists ++ " (declare-const x (List Int))
    (assert (distinct ((as cons (List Int)) 1 x) (cons 1 x)))"),
  ("instance of an instance", lists ++ " (declare-const x (List (List Int)))
    (assert (= x (cons (cons 1 (as nil (List Int))) (as nil (List (List Int))))))
    (assert (= (head (head x)) 2))"),
  ("instance that no sort mentions", pairs ++ " (assert (= (fst (pair 1 true)) 2))"),
  ("tester and updater of an instance", lists ++ " (declare-const x (List Int))
    (assert ((_ is cons) x)) (assert (= ((_ update head) x 1) (as nil (List Int))))"),
  ("mutual datatypes with parameters", "(declare-datatypes ((Tree 1) (Forest 1))
      ((par (T) ((node (label T) (children (Forest T)))))
       (par (T) ((none) (more (first (Tree T)) (rest (Forest T)))))))
    (declare-const t (Tree Int))
    (assert (= t (node 1 (as none (Forest Int))))) (assert (= (label t) 2))"),
  ("a parameter for one datatype of two", "(declare-datatypes ((A 1) (B 0))
      ((par (T) ((a (val T)))) ((b (field (A Int))))))
    (assert (= (val (field (b (a 1)))) 2))"),
  ("an instance that is also an argument", parametric ++ "
    (assert (= (g e) (p (f e)))) (assert (distinct (f e) (x (g e))))"),
  ("a datatype of the block as an argument", parametric ++ "
    (assert (= (h e) (p (k e)))) (assert (distinct (x (h e)) (k e)))"),
  ("defined sort of an instance", lists ++ " (define-sort Ints () (List Int))
    (declare-const x Ints) (assert (= x (cons 1 x)))"),
  ("quantifier over an instance", boxes ++ " (declare-fun p ((Box Int)) Bool)
    (assert (forall ((b (Box Int))) (p b))) (assert (not (p (box 3))))"),
  ("declared sort with arguments", "(declare-sort F 2) (declare-sort U 0)
    (declare-const a (F Int U)) (declare-const b (F Int U)) (declare-fun f ((F Int U)) Int)
    (assert (= a b)) (assert (distinct (f a) (f b)))"),
  ("tuples", "(declare-const t (Tuple Int Bool))
    (assert (= t (tuple 1 true))) (assert (= ((_ tuple.select 0) t) 2))"),
  ("tuple update",
    "(assert (= ((_ tuple.select 1) ((_ tuple.update 1) (tuple 1 2 3) 5)) 4))"),
  ("a pattern that the body does not have", "(declare-fun p (Int) Bool) (declare-fun q (Int) Bool)
    (assert (forall ((x Int)) (! (p x) :pattern ((q x))))) (assert (not (p 1)))"),
  ("a function with the name of a tester", "(declare-fun is (Int Int) Int) (declare-const x Int)
    (assert (distinct (is x (+ 1 1)) (is x 2)))"),
  ("a function with the name of a tester, and a datatype", "(declare-datatype E ((a) (b))) (declare-fun is (E) Bool)
    (declare-const x E) (assert (= x a)) (assert (is x)) (assert (not (is a)))"),
  ("a constructor with the name of an operator", "(declare-datatype L ((nil) (set.insert (abs Int) (tl L))))
    (declare-const x L) (assert (= x (set.insert 1 nil))) (assert (= (abs x) 2))"),
  ("sets that the script declares", "(declare-sort Set 0) (declare-fun set.member (Int Set) Bool)
    (declare-fun set.insert (Set Int) Set) (declare-const s Set)
    (assert (forall ((t Set) (x Int)) (set.member x (set.insert t x)))) (assert (not (set.member 1 (set.insert s 1))))"),
  ("empty tuple", "(declare-const t UnitTuple) (assert (distinct t tuple.unit))"),
  ("instance for a tuple", boxes ++ " (assert (= (open (box (tuple 1 true))) (tuple 2 true)))")]

private def satCases : List (String × String) := [
  ("no assertions", ""),
  ("unused constants", "(declare-const flag Bool) (declare-fun x () Int)"),
  ("names in bars", "(declare-const |flag| Bool) (declare-const |a b| Int)
    (assert (not flag)) (assert (= |a b| (- 2)))"),
  ("parallel let model", "(declare-const x Int) (assert (= x 7))
    (assert (let ((x 0) (y x)) (and (= y 7) (= x 0))))"),
  ("bit-vector model", "(declare-const x (_ BitVec 4)) (assert (= (bvadd x #x1) #x0))"),
  ("array model", "(declare-const a (Array Int Int)) (assert (= (select a 1) 2))"),
  ("model with a datatype called Type", type ++ " (assert (not p)) (assert true)"),
  ("datatype model", list ++ " (declare-const x Lst) (assert ((_ is cons) x))"),
  -- The value of a selector for another constructor is the model's choice.
  ("wrong selector", list ++ " (assert (= (head nil) 7))"),
  ("division by zero", "(declare-const x Int) (assert (= (div x 0) 5))"),
  ("instance model", lists ++ " (declare-const x (List Int)) (assert ((_ is cons) x))"),
  ("tuple model", "(declare-const t (Tuple Int Bool)) (assert ((_ tuple.select 1) t))")]

private def refused : List (String × String) := [
  ("carriage return in a comment", "; a comment\r(assert false)\n"),
  ("ill-sorted", "(assert (= #b01 #b001))"),
  ("wrong width", "(declare-const x (_ BitVec 0)) (assert false)"),
  ("unused ill-sorted", "(assert false) (assert (str.len 3))"),
  ("unused ill-sorted definition", "(define-fun x () Bool 1) (assert false)"),
  ("unused ill-sorted constant", "(define-const x Bool 1) (assert false)"),
  ("use of a name from :named", "(declare-const p Bool) (assert (! p :named n)) (assert (not n))"),
  ("unused ill-sorted function", "(define-fun f ((x Int)) Bool (str.len x)) (assert false)"),
  ("result of another sort", "(define-fun f ((x Int)) Bool x) (assert false)"),
  ("ill-sorted argument", "(define-fun f ((x Int)) Int 3) (assert (= (f true) 4))"),
  ("ill-sorted pattern", "(declare-fun p (Int) Bool)
    (assert (forall ((x Int)) (! (p x) :pattern ((p true))))) (assert (not (p 1)))"),
  ("sets of the theory where the script declares Set", "(declare-sort Set 0) (declare-const s (Set Int)) (assert false)"),
  ("unknown sort", "(define-fun f ((x T)) Int 3) (assert false)"),
  ("missing argument", list ++ " (assert (= (cons 1) nil))"),
  ("field of another sort", list ++ " (assert (= (cons true nil) nil))"),
  ("ascribed to another sort", list ++ " (assert (= (as nil Int) nil)) (assert false)"),
  ("local variable ascribed to another sort", list ++ "
    (assert (let ((nil 1)) (= (as nil Lst) (cons 1 (as nil Lst))))) (assert false)"),
  ("constant ascribed to another sort", "(declare-const x Int) (assert (= (as x Bool) true)) (assert false)"),
  ("constructor ascribed where a variable hides it", list ++ " (declare-const x Lst)
    (assert (let ((cons 1)) (= ((as cons Lst) 1 x) x))) (assert false)"),
  ("no value", "(declare-datatypes ((S 0)) (((s (next S))))) (assert false)"),
  ("repeated constructor", "(declare-datatypes ((A 0) (B 0)) (((c)) ((c)))) (assert false)"),
  ("no value with a parameter", "(declare-datatypes ((S 1)) ((par (T) ((s (next (S T)))))))
    (declare-const x (S Int)) (assert false)"),
  ("too many sorts", boxes ++ " (declare-const x (Box Int Int)) (assert false)"),
  ("no sorts", boxes ++ " (declare-const x Box) (assert false)"),
  ("constructor without as", boxes ++ " (assert (= empty empty)) (assert false)"),
  ("field of another instance", lists ++ "
    (assert (= (cons 1 (as nil (List Bool))) (as nil (List Int)))) (assert false)"),
  ("two instances compared", boxes ++ " (assert (= (box 1) (box true))) (assert false)"),
  ("missing component", "(assert (= ((_ tuple.select 2) (tuple 1 true)) 1)) (assert false)"),
  ("operator redeclared as tester", list ++ " (assert ((_ is head) nil)) (assert false)")]

/-- Whole texts. -/
private def refusedTexts : List (String × String) := [
  ("empty text", ""),
  ("no check-sat", "(set-logic ALL) (assert false)"),
  ("check-sat-assuming", "(set-logic ALL) (check-sat-assuming (false))"),
  ("only after the exit", "(set-logic ALL) (assert false) (exit) (check-sat)"),
  ("name declared twice", "(set-logic ALL) (declare-const x Int) (declare-const |x| Bool) (check-sat)")]

/-- Numerals are reals in these. -/
private def realCases : List (String × String × Telos.Solver.Answer) := [
  ("numerals", "(declare-const x Real) (assert (< x 1)) (assert (> (* 2 x) 2))", .unsat),
  ("negative numeral", "(declare-const x Real) (assert (< x (- 3))) (assert (> x (- 3)))", .unsat),
  ("negative decimal", "(declare-const x Real) (assert (< x (- 3.0))) (assert (> x (- 3.0)))",
    .unsat),
  ("negative numbers of both kinds", "(assert (< (- 3) (- 3.0)))", .unsat),
  ("only numerals", "(assert (= (+ 1 2) 4))", .unsat),
  ("real model", "(declare-const x Real) (assert (= (* 2 x) 1))", .sat)]

private def script (body : String) (logic := "ALL") : String :=
  s!"(set-logic {logic}) {body} (check-sat)"

private def check (name body : String) (expected : Telos.Solver.Answer) (logic := "ALL")
    (u : Telos.Preprocess.UserOptions := {}) (viaSat := false) : IO Unit := do
  match solve (script body logic) u viaSat with
  | .error msg => throw (IO.userError s!"{name}: {msg}")
  | .ok a =>
    unless a == expected do
      throw (IO.userError s!"{name}: expected {repr expected}, got {repr a}")
    IO.println s!"{name}: {repr a}"

/-- Compare the text with the script of another text. -/
private def mismatch (name body other : String)
    (expected := "Noesis and Telos read this problem differently") : IO Unit := do
  let .ok sc := Telos.Frontend.readScript (script other) | throw (IO.userError "bad fixture")
  match certify (script body) sc with
  | .ok _ => throw (IO.userError s!"{name}: accepted another problem")
  | .error msg =>
    unless msg == expected do throw (IO.userError s!"{name}: unexpected error {msg}")
    IO.println s!"{name}: disagreement detected"

/-- Telos records why it could not read an assertion and reads on. A later
false must not turn that into an answer. -/
private def checkUnreadable : IO Unit := do
  let text := script "(declare-const p Bool) (assert (= p r)) (assert false)"
  let .ok sc := Telos.Frontend.readScript text | throw (IO.userError "unreadable: bad script")
  let [.error _, .ok _] := sc.assertions.map Telos.Frontend.Assertion.node
    | throw (IO.userError "unreadable: expected a failed assertion followed by false")
  let .error msg := Telos.Frontend.inputAssertions sc
    | throw (IO.userError "unreadable: accepted an assertion that was not read")
  unless msg.contains "unknown identifier r" do
    throw (IO.userError s!"unreadable: unexpected error {msg}")
  IO.println "unreadable assertion: rejected"

/-- `y_n` stands for `2 ^ n` additions. -/
private def nested (n : Nat) : String :=
  (List.range n).foldr (fun i body => s!"(let ((y{i + 1} (+ y{i} y{i}))) {body})") s!"(> y{n} 0)"

def main : IO Unit := do
  for (name, body) in unsatCases do check name body .unsat
  for (name, body) in satCases do check name body .sat
  for (name, body, expected) in realCases do check name body expected "QF_LRA"
  for (name, body) in refused do
    match solve (script body) with
    | .error _ => IO.println s!"{name}: rejected"
    | .ok a => throw (IO.userError s!"{name}: unexpected answer {repr a}")
  for (name, text) in refusedTexts do
    match solve text with
    | .error _ => IO.println s!"{name}: rejected"
    | .ok a => throw (IO.userError s!"{name}: unexpected answer {repr a}")
  let choice := "(declare-const p Bool) (declare-const q Bool)
    (assert (or p q)) (assert (or (not p) (not q)))"
  check "via SAT" choice .sat (viaSat := true)
  check "resource limit" choice .unknown (u := { rlimit := 1 }) (viaSat := true)
  checkUnreadable
  let query := fun x => s!"(declare-const p Bool) (declare-const q Bool) (assert p) (assert {x})"
  mismatch "other variable" (query "(not q)") (query "(not p)")
  let bits := fun f => s!"(declare-const x (_ BitVec 4)) (assert (= ({f} x #x1) #x0))"
  mismatch "other operator" (bits "bvadd") (bits "bvsub")
  mismatch "signed comparison" (bits "bvadd" ++ "(assert (bvslt x #x1))")
    (bits "bvadd" ++ "(assert (bvult x #x1))")
  mismatch "other width" "(assert (= #b01 #b01))" "(assert (= #b001 #b001))"
  mismatch "other field" (list ++ "(assert (= (tail (cons 1 nil)) nil))")
    (list ++ "(assert (= (cons 1 nil) nil))")
  mismatch "other constructor order" (list ++ "(assert (= nil nil))")
    ("(declare-datatypes ((Lst 0)) (((cons (head Int) (tail Lst)) (nil))))" ++ "(assert (= nil nil))")
  mismatch "other instance" (lists ++ "(assert (= (as nil (List Int)) (as nil (List Int))))")
    (lists ++ "(assert (= (as nil (List Bool)) (as nil (List Bool))))")
  mismatch "other component" "(assert (= ((_ tuple.select 0) (tuple 1 2)) 1))"
    "(assert (= ((_ tuple.select 1) (tuple 1 2)) 1))"
  -- The script supplies the instances, but it cannot make up for a missing `as`.
  mismatch "ambiguous constructor" (boxes ++ "(assert (< 0.0 (open empty) 1.0))")
    (boxes ++ "(assert (< 0.0 (open (as empty (Box Real))) 1.0))")
    "Noesis cannot read this problem"
  mismatch "missing instance" (pairs ++ "(assert (forall ((x Int)) (= (fst (pair x true)) x)))")
    (pairs ++ "(assert (forall ((x Int)) (= (fst (pair x x)) x)))")
    "Noesis cannot read this problem"
  mismatch "missing assertion" "(assert (= \"a\" \"b\")) (assert false)" "(assert (= \"a\" \"b\"))"
  -- The theorem about Telos's parser covers this text, so `solve` does not compare its terms.
  let shared := script s!"(declare-const y0 Int) (assert {nested 40})"
  check "nested lets" s!"(declare-const y0 Int) (assert {nested 40})" .sat
  -- The same with an instance of a datatype, which `solve` finds.
  check "nested lets and an instance" (lists ++ s!"(declare-const x (List Int)) (declare-const y0 Int)
    (assert ((_ is cons) x)) (assert (= (head x) y0)) (assert {nested 40})") .sat
  let .ok sc := Telos.Frontend.readScript shared | throw (IO.userError "bad fixture")
  match certify shared sc with
  | .error "this problem is too large to compare without sharing" =>
    IO.println "comparison of nested lets: rejected"
  | .error msg => throw (IO.userError s!"nested lets: unexpected error {msg}")
  | .ok _ => throw (IO.userError "nested lets: expected a size limit")
