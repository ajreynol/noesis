import TelosScript

/-! Which axioms the theorems about Telos's reader use, and some texts that they cover or leave out. -/

open Noesis

run_cmd Lean.Elab.Command.liftCoreM do
  for thm in #[``TelosLexer.readSexps_ok, ``TelosTerms.yields_term, ``TelosDefinitions.moves_macro,
      ``TelosInputs.reads_inputs, ``SortDefinitions.reads_inline,
      ``TelosScript.prepare_ok, ``TelosScript.readScript_terms] do
    let axioms ← Lean.collectAxioms thm
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on unexpected axiom {ax}"
    IO.println s!"{thm} axioms: {axioms}"

/-- Whether the theorem about Telos's reader covers a text. -/
def covers (text : String) : Bool :=
  (Lexer.readText .problem text).any TelosScript.okScript

def tree := "(declare-datatypes ((Tree 0) (Forest 0))
  (((leaf) (node (val Int) (red Bool) (kids Forest))) ((nil) (cons (head Tree) (tail Forest)))))"

def f := "(declare-fun f (Int) Int) "

run_cmd do
  for (text, expected) in [
      ("(declare-const x Int) (assert (> x 0)) (check-sat)", true),
      (tree ++ " (declare-const x Tree) (assert ((_ is node) x)) (assert (red (head (kids x)))) (check-sat)", true),
      ("(declare-datatype E ((a) (b))) (declare-const x E) (assert (= x a)) (check-sat)", true),
      ("(declare-sort Type 0) (declare-const x Type) (assert (= x x)) (check-sat)", true),
      ("(declare-datatype E ((a) (b))) (declare-const x E) (assert (is-a x)) (check-sat)", false),
      ("(declare-datatype E ((a) (a))) (declare-const x E) (assert (= x a)) (check-sat)", false),
      ("(declare-datatype P (par (X) ((p (q X))))) (declare-const x (P Int)) (assert (= x x)) (check-sat)", false),
      ("(define-fun f () Int 1) (assert (= f 1)) (check-sat)", true),
      ("(define-const c Int 1) (assert (= c 1)) (check-sat)", true),
      ("(define-fun f ((x Int) (y Int)) Bool (< x y)) (declare-const a Int) (assert (f a (+ a 1))) (check-sat)", true),
      ("(define-fun f ((x Int)) Bool (exists ((y Int)) (< x y))) (assert (forall ((z Int)) (f z))) (check-sat)", true),
      -- Telos renames the `y` of the definition here.
      ("(define-fun f ((x Int)) Bool (exists ((y Int)) (< x y))) (assert (forall ((y Int)) (f y))) (check-sat)", false),
      ("(define-fun-rec f ((x Int)) Int (f x)) (assert (= (f 1) 1)) (check-sat)", false),
      ("(define-sort I () Int) (define-sort A () (Array I I)) (declare-const a A) (assert (forall ((i I)) (= (select a i) i))) (check-sat)", true),
      ("(declare-const s (Set Int)) (assert (distinct s (as set.empty (Set Int)))) (check-sat)", true),
      ("(define-sort S () (Set Int)) (declare-const s S) (assert (= s (as set.empty S))) (check-sat)", true),
      ("(declare-const s (Seq Int)) (assert (= s (as seq.empty (Seq Int)))) (check-sat)", true),
      ("(declare-datatype E ((a) (b))) (declare-const x E) (assert (= x (as a E))) (check-sat)", false),
      ("(define-sort P (X) (Array X X)) (declare-const a (P Int)) (assert (= a a)) (check-sat)", false),
      (f ++ "(assert (forall ((x Int)) (! (> (f x) 0) :pattern ((f x))))) (check-sat)", true),
      (f ++ "(assert (exists ((x Int)) (! (> (f x) x) :qid q :pattern ((f x) x) :pattern ((> (f x) x))))) (check-sat)", true),
      (f ++ "(assert (forall ((x Int)) (! (> (f x) 0) :no-pattern (f x) :weight 3 :skolemid s))) (check-sat)", true),
      (f ++ "(define-sort I () Int) (assert (forall ((x I)) (! (> (f x) 0) :pattern ((f x))))) (check-sat)", true),
      (f ++ "(define-fun p () Bool (forall ((x Int)) (! (> (f x) 0) :pattern ((f x))))) (assert p) (check-sat)", true),
      -- Noesis does not read the pattern, so it must occur in the body.
      (f ++ "(assert (forall ((x Int)) (! (> (f x) 0) :pattern ((f (f x)))))) (check-sat)", false),
      (f ++ "(assert (forall ((x Int)) (! (> (f x) 0) :pattern (f x)))) (check-sat)", false),
      (f ++ "(assert (forall ((x Int)) (! (> (f x) 0) :named n))) (check-sat)", false),
      (f ++ "(assert (! (> (f 1) 0) :pattern ((f 1)))) (check-sat)", false),
      -- There may be anything after the first `check-sat`, and Noesis reads nothing of it.
      ("(declare-const x Int) (assert (> x 0)) (check-sat) (get-value (x (+ x 1)))", true),
      ("(declare-const x Int) (assert (> x 0)) (check-sat) (get-value ((! x :named y))) (check-sat) (get-info :all-statistics)", true),
      ("(define-sort I () Int) (declare-const x I) (assert (> x 0)) (check-sat) (define-sort P (X) X) (declare-const y (P I))", true),
      ("(declare-const x Int) (get-value (x)) (assert (> x 0)) (check-sat)", false),
      ("(declare-const x Int) (assert (> x 0))", false)] do
    unless covers text = expected do throwError "covered: {!expected}, expected {expected}: {text}"
  Lean.logInfo "the texts that the theorem covers are as expected"
