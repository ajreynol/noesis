import Noesis.Proof.ProblemAgrees
import Noesis.Proof.ProofReader
import Noesis.Proof.BoolInt

/-! # Concrete grammar examples, checked by the kernel -/

namespace Noesis.SyntaxExamples

open Eunoia (Scope)

/-- Parsing retains the two bound names and the written application. It needs
no interpretation of `Int`, `p` or `=`. -/
example :
    (match SmtLib.Syntax.readProblem
        "(assert (forall ((|x| Int)) (let ((p (= x 0))) p))) (check-sat)" with
     | some [.assertion (.forallE [("|x|", .name "Int")]
         (.letE [("p", .app "=" [.atom "x", .atom "0"])] (.atom "p"))), .checkSat] => true
     | _ => false) = true := by decide +kernel

example : Problem.readText Scope.initial "(assert (let () false)) (check-sat)" = none := by
  decide +kernel

example : (Cvc5.readText "(set-logic QF_UF) (assert (let () false)) (check-sat)").isNone := by
  decide +kernel

/-- Grammar checks also apply in unused bindings, metadata and sort positions. -/
example : ["(assert (let ((unused (f))) true))", "(assert (exists () false))",
    "(assert (forall ((x)) true))", "(declare-const x (Array))", "(set-logic)",
    "(set-info :status sat extra)", "(set-option bad true)", "(assert 007)", "(assert 1/2)"].all
    (fun s => (SmtLib.Syntax.readProblem (s ++ "(check-sat)")).isNone) := by decide +kernel

/-- The problem grammar covers the first query. The cvc5 model checks the
whole script and requires exactly one query. -/
example :
    (SmtLib.Syntax.readProblem "(check-sat) (check-sat)").isSome ∧
    (Cvc5.readText "(set-logic QF_UF) (check-sat) (check-sat)").isNone := by decide +kernel

/-- The grammar has a production for define-fun even though the generic
reader into signature terms does not implement it yet. -/
example :
    let text := "(define-fun f () Bool true) (assert f) (check-sat)"
    (SmtLib.Syntax.readProblem text).isSome ∧ (Problem.readText Scope.initial text).isNone := by
  decide +kernel

/-- `define-const` is a `define-fun` with no parameters. -/
example :
    (match SmtLib.Syntax.readProblem "(define-const |c| Int 1) (check-sat)" with
     | some [.defineFun "|c|" [] (.name "Int") (.atom "1"), .checkSat] => true
     | _ => false) = true := by decide +kernel

example : ["(define-const c Int)", "(define-const c () Int 1)", "(define-const 1 Int 1)",
    "(define-const c Int 1 2)"].all
    (fun s => (SmtLib.Syntax.readProblem (s ++ "(check-sat)")).isNone) := by decide +kernel

/-- The AST retains the label, rule, premises and arguments before the
assumption semantics projects them away. -/
example :
    (match Eunoia.Syntax.readProof "(step s false :rule r :premises (p q) :args ((f x)))" with
     | some [.step ⟨"s", some (.atom "false"), "r", [.atom "p", .atom "q"],
         [.call "f" [.atom "x"]]⟩] => true
     | _ => false) = true := by decide +kernel

example : Proof.readText Scope.initial "(assume p false) (step)" = none := by decide +kernel

example : ["(step s :rule)", "(step s true :args ())", "(assume-push p)",
    "(step-pop s :rule r :premises p)", "(step s :rule r :args () extra)", "(assume 5 true)",
    "(define f () true extra)"].all (fun s => (Eunoia.Syntax.readProof s).isNone) := by
  decide +kernel

/-- A syntactically valid term can fail to resolve. A syntactically valid
reference is excluded by the standalone policy. -/
example : ["(assume p unknown)", "(reference \"p.smt2\")"].all (fun s =>
    (Eunoia.Syntax.readProof s).isSome && (Proof.readText Scope.initial s).isNone) := by
  decide +kernel

example : ["(declare-rule r ())", "(declare-rule r () :requires ((true)) :conclusion true)",
    "(program p () :signature () Bool)", "(program p () :signature (Bool) Bool (((p true))))",
    "(declare-const x Bool extra)"].all (fun s => (Eunoia.Syntax.readSignature s).isNone) := by
  decide +kernel

/-- Whether the written call nests with a nil is decided after syntax. -/
example :
    (do
      let sig ← Eunoia.readSignatureText Scope.initial
        "(declare-const or (-> Bool Bool Bool) :right-assoc-nil false)"
      Proof.readText sig "(assume a (or true)) (step s :rule r :premises (a))") =
    some ⟨[], [Eunoia.app2 "or" (.const "true") (.const "false")]⟩ := by decide +kernel

end Noesis.SyntaxExamples

namespace Noesis.Cvc5.Reference

/-- The integration checks the entire script, including unused assertions
and the suffix after the first query. -/
example : ["(check-sat) (exit) (check-sat)", "(check-sat) (assert true)",
    "(check-sat-assuming ())", "(assert false) (assert 1) (check-sat)",
    "(declare-fun f (Int) Bool) (check-sat)", "(assert (< 0 1 2)) (check-sat)",
    "(assert (distinct 0 1)) (check-sat)", "(assert (let () true)) (check-sat)"].all
    (fun s => (readText ("(set-logic QF_UFLIA)" ++ s)).isNone) := by decide +kernel

example : (readText "(set-logic QF_LIA) (declare-fun x () Int)
    (assert (let ((x 0) (y x)) (and (= x 0) (>= (+ y 1 2) x)))) (check-sat) (exit)").isSome :=
  by decide +kernel

end Noesis.Cvc5.Reference
