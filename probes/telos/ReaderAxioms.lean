import TelosScript

/-! Which axioms the theorems about Telos's reader use, and some texts that they cover or leave out. -/

open Noesis

run_cmd Lean.Elab.Command.liftCoreM do
  for thm in #[``TelosLexer.readSexps_ok, ``TelosTerms.yields_term, ``TelosInputs.reads_inputs,
      ``TelosScript.prepare_ok, ``TelosScript.readScript_terms] do
    let axioms ← Lean.collectAxioms thm
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on unexpected axiom {ax}"
    IO.println s!"{thm} axioms: {axioms}"

/-- Whether the theorem about Telos's reader covers a text. -/
def covers (text : String) : Bool :=
  (Lexer.readText .problem text).any (TelosInputs.okFile [])

def tree := "(declare-datatypes ((Tree 0) (Forest 0))
  (((leaf) (node (val Int) (red Bool) (kids Forest))) ((nil) (cons (head Tree) (tail Forest)))))"

run_cmd do
  for (text, expected) in [
      ("(declare-const x Int) (assert (> x 0)) (check-sat)", true),
      (tree ++ " (declare-const x Tree) (assert ((_ is node) x)) (assert (red (head (kids x)))) (check-sat)", true),
      ("(declare-datatype E ((a) (b))) (declare-const x E) (assert (= x a)) (check-sat)", true),
      ("(declare-sort Type 0) (declare-const x Type) (assert (= x x)) (check-sat)", true),
      ("(declare-datatype E ((a) (b))) (declare-const x E) (assert (is-a x)) (check-sat)", false),
      ("(declare-datatype E ((a) (a))) (declare-const x E) (assert (= x a)) (check-sat)", false),
      ("(declare-datatype P (par (X) ((p (q X))))) (declare-const x (P Int)) (assert (= x x)) (check-sat)", false),
      ("(define-fun f () Int 1) (assert (= f 1)) (check-sat)", false)] do
    unless covers text = expected do throwError "covered: {!expected}, expected {expected}: {text}"
  Lean.logInfo "the texts that the theorem covers are as expected"
