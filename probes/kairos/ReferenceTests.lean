import Reference

/-! Reference pairs from cvc5 a307c0f79e with safe mode and proof-print-reference.
The extra-assertion case deliberately reuses a proof of a strict subset. -/

open Noesis Noesis.KairosReference

run_cmd Lean.Elab.Command.liftCoreM do
  let axioms ← Lean.collectAxioms ``correct_reference
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "correct_reference depends on unexpected axiom {ax}"
  IO.println s!"correct_reference axioms: {axioms}"

private def positive : List (String × String × String) := [
  ("bool",
   "(set-logic QF_UF)
(declare-const |flag| Bool)
(assert |flag|)
(assert (not |flag|))
(check-sat)",
   "(assume @p1 flag)
(assume @p2 (not flag))
(step @p3 false :rule contra :premises (@p1 @p2))"),
  ("int",
   "(set-logic QF_LIA)
(declare-const x Int)
(assert (<= x 0))
(assert (>= x 1))
(check-sat)",
   "(define @t1 () (+ 0 1))
(define @t2 () (>= x @t1))
(assume @p1 (<= x 0))
(assume @p2 (>= x 1))
(step @p3 :rule evaluate :args (@t1))
(step @p4 :rule cong :premises (@p3) :args (@t2))
(step @p5 :rule cong :premises (@p4) :args ((not @t2)))
(step @p6 :rule arith-leq-norm :args (x 0))
(step @p7 :rule trans :premises (@p6 @p5))
(step @p8 :rule eq_resolve :premises (@p1 @p7))
(step @p9 false :rule contra :premises (@p2 @p8))"),
  ("add",
   "(set-logic QF_LIA)
(declare-const x Int)
(assert (= (+ x 1) 0))
(assert (= x 0))
(check-sat)",
   "(define @t1 () (+ x 1))
(define @t2 () (= @t1 0))
(define @t3 () (= x 0))
(define @t4 () (+ 1 x))
(assume @p1 @t2)
(assume @p2 @t3)
(step @p3 :rule evaluate :args ((= -1 0)))
(step @p4 :rule refl :args (0))
(step @p5 :rule arith_poly_norm :args ((= (* 1 (- @t4 0)) (* 1 (- x -1)))))
(step @p6 :rule arith_poly_norm_rel :premises (@p5) :args ((= (= @t4 0) (= x -1))))
(step @p7 :rule arith_poly_norm :args ((= @t1 @t4)))
(step @p8 :rule cong :premises (@p7 @p4) :args (@t2))
(step @p9 :rule eq_resolve :premises (@p1 @p8))
(step @p10 :rule eq_resolve :premises (@p9 @p6))
(step @p11 :rule cong :premises (@p10 @p4) :args (@t3))
(step @p12 :rule trans :premises (@p11 @p3))
(step @p13 false :rule eq_resolve :premises (@p2 @p12))"),
  ("let",
   "(set-logic QF_UF)
(declare-const p Bool)
(declare-const q Bool)
(assert (let ((s (or p q))) (not s)))
(assert p)
(check-sat)",
   "(define @t1 () (or p q))
(assume @p1 (not @t1))
(assume @p2 p)
(step @p3 :rule cnf_or_neg :args (@t1 0))
(step @p4 :rule resolution :premises (@p3 @p2) :args (false p))
(step @p5 false :rule contra :premises (@p4 @p1))"),
  ("sub",
   "(set-logic QF_LIA)
(declare-const x Int)
(declare-fun y () Int)
(assert (< (- x y) 0))
(assert (>= x y))
(check-sat)",
   "(define @t1 () (- x y))
(define @t2 () (>= x y))
(define @t3 () (+ x (* -1 y)))
(define @t4 () (>= @t1 0))
(assume @p1 (< @t1 0))
(assume @p2 @t2)
(step @p3 :rule refl :args (0))
(step @p4 :rule arith_poly_norm :args ((= @t1 @t3)))
(step @p5 :rule cong :premises (@p4 @p3) :args (@t4))
(step @p6 :rule cong :premises (@p5) :args ((not @t4)))
(step @p7 :rule arith-elim-lt :args (@t1 0))
(step @p8 :rule trans :premises (@p7 @p6))
(step @p9 :rule eq_resolve :premises (@p1 @p8))
(step @p10 :rule arith_poly_norm :args ((= (* 1 @t1) (* 1 (- @t3 0)))))
(step @p11 :rule arith_poly_norm_rel :premises (@p10) :args ((= @t2 (>= @t3 0))))
(step @p12 :rule eq_resolve :premises (@p2 @p11))
(step @p13 false :rule contra :premises (@p12 @p9))"),
  ("neg",
   "(set-logic QF_LIA)
(declare-const x Int)
(assert (<= (- x) 0))
(assert (< x 0))
(check-sat)",
   "(define @t1 () (- x))
(define @t2 () (<= @t1 0))
(define @t3 () (* -1 x))
(assume @p1 @t2)
(assume @p2 (< x 0))
(step @p3 :rule arith-elim-lt :args (x 0))
(step @p4 :rule eq_resolve :premises (@p2 @p3))
(step @p5 :rule arith_poly_norm :args ((= (* 1 (- 0 @t3)) (* 1 (- x 0)))))
(step @p6 :rule arith_poly_norm_rel :premises (@p5) :args ((= (>= 0 @t3) (>= x 0))))
(step @p7 :rule arith-elim-leq :args (@t3 0))
(step @p8 :rule trans :premises (@p7 @p6))
(step @p9 :rule refl :args (0))
(step @p10 :rule arith_poly_norm :args ((= @t1 @t3)))
(step @p11 :rule cong :premises (@p10 @p9) :args (@t2))
(step @p12 :rule trans :premises (@p11 @p8))
(step @p13 :rule eq_resolve :premises (@p1 @p12))
(step @p14 false :rule contra :premises (@p13 @p4))"),
  ("parallel",
   "(set-logic QF_UF)
(declare-const p Bool)
(declare-const q Bool)
(assert (let ((p q) (q p)) (and (not p) q)))
(assert q)
(check-sat)",
   "(assume @p1 (and (not q) p))
(assume @p2 q)
(step @p3 :rule and_elim :premises (@p1) :args (0))
(step @p4 false :rule contra :premises (@p2 @p3))"),
  ("nested",
   "(set-logic QF_UF)
(set-info :status unsat)
(declare-const p Bool)
(assert (let ((q p)) (let ((p false)) (and (not p) q))))
(assert (not p))
(check-sat)
(exit)",
   "(assume @p1 (and (not false) p))
(assume @p2 (not p))
(step @p3 :rule and_elim :premises (@p1) :args (1))
(step @p4 false :rule contra :premises (@p3 @p2))"),
  ("eq",
   "(set-logic QF_UF)
(declare-const p Bool)
(assert (= p (not p)))
(check-sat)",
   "(assume @p1 (= p (not p)))
(step @p2 :rule bool-eq-nrefl :args (p))
(step @p3 false :rule eq_resolve :premises (@p1 @p2))")]

private def checkPair (sig : Eunoia.Scope) (name problem proof : String) (expected : Bool) :
    IO Unit := do
  match checkReference sig problem proof with
  | .ok () =>
    unless expected do throw (IO.userError s!"{name}: unexpected success")
  | .error msg =>
    if expected then throw (IO.userError s!"{name}: {msg}")
  IO.println s!"{name} passed"

def main (args : List String) : IO Unit := do
  let [sigFile] := args | throw (IO.userError "usage: ReferenceTests.lean SIGNATURE")
  let some sig := Eunoia.readSignatureText Eunoia.Scope.builtin (← IO.FS.readFile sigFile)
    | throw (IO.userError "could not read the signature")
  for (name, problem, proof) in positive do
    checkPair sig name problem proof true
  let (_, problem, proof) :: _ := positive | throw (IO.userError "missing Boolean fixture")
  let insert := fun s => problem.replace "(check-sat)" (s ++ "\n(check-sat)")
  checkPair sig "strict subset" (insert "(assert true)") proof true
  -- Compare and type-check an arithmetic assertion unused by the Boolean refutation.
  let extra := "(declare-const x Int) (assert (=> (> x 0) (> (+ (* x x 2) x 1) 0)))"
  checkPair sig "additional arithmetic" ((insert extra).replace "QF_UF" "QF_NIA") proof true
  checkPair sig "mismatched assumptions" (problem.replace "(not |flag|)" "|flag|") proof false
  checkPair sig "empty let" (problem.replace "(assert |flag|)" "(assert (let () |flag|))") proof false
  checkPair sig "second query" (problem ++ "(check-sat)") proof false
  checkPair sig "query after exit" (problem ++ "(exit) (check-sat)") proof false
  checkPair sig "assuming" (problem.replace "(check-sat)" "(check-sat-assuming ())") proof false
  checkPair sig "positive arity" (insert "(declare-fun f (Bool) Bool)") proof false
  checkPair sig "unused ill-sorted assertion" (insert "(assert 1)") proof false
  checkPair sig "no refutation" problem "(assume @p1 flag)" false
  let .ok (some p) := Kairos.Parser.parseProof proof (some problem)
    | throw (IO.userError "could not read the valid pair")
  -- A refuted Kairos input alone must never certify a different problem.
  match certify sig (problem.replace "(not |flag|)" "|flag|") p with
  | .ok _ => throw (IO.userError "accepted an unrelated Kairos input")
  | .error _ => IO.println "unrelated Kairos input rejected"
