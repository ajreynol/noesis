import EremosTerms
import Reader
import Eremos.Script
import EremosProofs.Correct

/-!
# Eremos answers about SMT-LIB text

Eremos proves that its answers are right for the `Problem` that it solves. That this is the problem
in the file is up to its reader, which is not proven. Here we read the text as `Reader.lean` does,
which is proven, and give an answer only if both readings have the same terms. So the answer is
right for the text.
-/

namespace Noesis.EremosTheories

open Smtm SmtEval LogosTheories
open Eremos (Limits Result)

/-- Eremos keeps the name in the file. -/
def naming (_ : Nat) (name : String) : native_String := native_string_lit name

/-- What a definite answer says about the text. -/
def Correct (text : String) : Result → Prop
  | .unsat => UnsatisfiableText text
  | .sat _ => SatisfiableText text
  | .unknown _ => True

/-- The terms that Eremos solves. -/
def termsOf (p : Eremos.Problem) : List SmtTerm :=
  let terms := p.terms
  p.asserts.toList.map (terms.getD · default)

private theorem conjunction_true (M : SmtModel) (f : Nat → SmtTerm) (as : List Nat) :
    __smtx_model_eval M (as.foldr (fun a t => .and (f a) t) (.Boolean true)) = .Boolean true ↔
      ∀ a ∈ as, __smtx_model_eval M (f a) = .Boolean true := by
  have and_true : ∀ a b : SmtValue, __smtx_model_eval_and a b = .Boolean true ↔
      a = .Boolean true ∧ b = .Boolean true := by
    intro a b
    cases a <;> cases b <;> simp [__smtx_model_eval_and, native_and]
  induction as with
  | nil => simp [__smtx_model_eval]
  | cons a as ih =>
    simp only [List.mem_cons, forall_eq_or_imp]
    exact (and_true _ _).trans (and_congr_right fun _ => ih)

theorem correct_of_equal {naming text instances p q limits}
    (hp : readProblem naming text instances = some p) (he : termsOf q = p.assertions) :
    Correct text (Eremos.solve q limits) := by
  have holds : ∀ M, __smtx_model_eval M q.toSmt = .Boolean true ↔
      ∀ t ∈ p.assertions, __smtx_model_eval M t = .Boolean true := by
    intro M
    rw [← he, termsOf]
    refine (conjunction_true M q.term q.asserts.toList).trans ?_
    simp only [List.forall_mem_map]
    rfl
  cases ha : Eremos.solve q limits with
  | unknown => trivial
  | unsat =>
    refine unsatisfiableText hp fun M hM hall => ?_
    cases Eremos.solve_unsat ha with
    | intro_false hf =>
      have := (holds M).mpr hall
      rw [hf M hM] at this
      contradiction
  | sat m =>
    cases Eremos.solve_sat ha with
    | intro_true ht =>
      obtain ⟨M, hM, hv⟩ := ht
      exact satisfiableText hp hM ((holds M).mp hv)

/-- What Eremos asks its engines at the first `check-sat`. Its script and its reader are not
trusted here. The sorts are numbered from 1, as in `Theories.lean`. -/
partial def readProblem? (text : String) : Except String Eremos.Problem :=
  go 0 { builder := { declaredSorts := 1 } }
where
  input := text.toUTF8
  go (pos : Nat) (s : Eremos.Script) : Except String Eremos.Problem := do
    match Eremos.Sexp.next input pos with
    | .error e => throw s!"Eremos cannot read this problem: {e.message}"
    | .ok none => throw "there is no check-sat"
    | .ok (some (.list [.reserved "check-sat"], _)) =>
      match s.blocked with
      | some reason => throw s!"Eremos cannot read this problem: {reason}"
      | none => return Eremos.Reader.problem s.builder s.asserts
    | .ok (some (t, next)) =>
      match s.step t with
      | .error message => throw s!"Eremos cannot read this problem: {message}"
      | .exit => throw "there is no check-sat"
      | .continue s _ => go next s

def certify (text : String) (q : Eremos.Problem) (limits : Limits) :
    Except String { a : Result // Correct text a } :=
  match hp : readProblem naming text with
  | none => throw "Noesis cannot read this problem"
  | some p =>
    if p.size > maxSize then throw "this problem is too large to compare without sharing" else
    if he : termsOf q = p.assertions then return ⟨Eremos.solve q limits, correct_of_equal hp he⟩
    else throw "Noesis and Eremos read this problem differently"

def solve (text : String) (limits : Limits := {}) : Except String Result := do
  return (← certify text (← readProblem? text) limits).val

theorem solve_correct {text limits a} (h : solve text limits = .ok a) : Correct text a := by
  unfold solve at h
  cases hq : readProblem? text with
  | error => simp [hq, bind, Except.bind] at h
  | ok q =>
    cases hc : certify text q limits with
    | error => simp [hq, hc, bind, Except.bind] at h
    | ok r =>
      simp only [hq, hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      exact h ▸ r.property

theorem solve_unsat_correct {text limits} (h : solve text limits = .ok .unsat) :
    UnsatisfiableText text := solve_correct h

theorem solve_sat_correct {text limits m} (h : solve text limits = .ok (.sat m)) :
    SatisfiableText text := solve_correct h

end Noesis.EremosTheories
