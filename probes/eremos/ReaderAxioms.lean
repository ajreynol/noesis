import EremosAnswers
import EremosBlockCommands

/-! Which axioms the theorems about Eremos's reader use, and some texts that they cover or leave out. -/

open Noesis

run_cmd Lean.Elab.Command.liftCoreM do
  for thm in #[``EremosNodes.mk_ok, ``EremosNodes.problem_terms, ``EremosSorts.readSort_ok,
      ``EremosBlocks.datatype_ok, ``EremosBlocks.datatypes_ok,
      ``EremosNodes.reads_same, ``EremosNodes.assertion_same,
      ``EremosCommands.readProblem?_terms] do
    let axioms ← Lean.collectAxioms thm
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on unexpected axiom {ax}"
    IO.println s!"{thm} axioms: {axioms}"

run_cmd do
  for (text, expected) in [
      ("(declare-const x Int) (assert (> x 0)) (check-sat)", true),
      ("(set-logic QF_LRA) (set-info :status sat) (declare-fun f (Real) Real) (assert (< (f 1) 2)) (check-sat)", true),
      ("(define-sort I () Int) (declare-sort U 0) (declare-fun f (U) I) (assert (forall ((x U)) (! (= (f x) 1) :pattern ((f x))))) (check-sat)", true),
      -- Nothing after the first `check-sat` matters.
      ("(assert true) (check-sat) (define-fun f () Int 1) (check-sat)", true),
      ("(assert true)", false),
      ("(define-fun f () Int 1) (assert (= f 1)) (check-sat)", false),
      ("(declare-datatype E ((a) (b))) (declare-const x E) (assert (= x a)) (check-sat)", true),
      ("(declare-datatypes ((T 0) (L 0)) (((node (kids L))) ((nil) (cons (hd T) (tl L))))) (declare-const x L) (assert (and ((_ is cons) x) (is-nil (tl x)) (= (kids (hd x)) (as nil L)))) (check-sat)", true),
      -- Logos writes these names of datatypes in another way than Eremos.
      ("(declare-datatype |a b| ((c) (d))) (declare-const x |a b|) (assert (= x c)) (check-sat)", false),
      ("(declare-datatypes ((A 0) (.B 0)) (((a)) ((b)))) (declare-const x A) (assert (= x a)) (check-sat)", false),
      ("(declare-datatype E ((a) (b))) (define-fun f () E a) (assert (= f b)) (check-sat)", false),
      -- Eremos does not know that this logic has no integers.
      ("(set-logic QF_NRAT) (assert (= (+ 1 2) 4)) (check-sat)", false),
      ("(declare-sort U 0) (declare-const a U) (assert (distinct a a)) (check-sat)", true),
      ("(declare-sort U 0) (declare-const a U) (assert (! (distinct a a) :weight 3)) (check-sat)", false),
      ("(declare-sort U 0) (declare-const a U) (assert (! (= a a) :weight 3)) (check-sat)", true),
      ("(declare-const x Int) (assert (= (as x Int) 1)) (check-sat)", true)] do
    unless EremosTheories.covers text = expected do throwError "covered: {!expected}, expected {expected}: {text}"
  Lean.logInfo "the texts that the theorem covers are as expected"
