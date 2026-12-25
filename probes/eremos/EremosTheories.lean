import EremosLexer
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

/-- Eremos runs a command: it goes on, or this is a `check-sat` and it asks its engines. -/
def runCommand (s : Eremos.Script) :
    Eremos.Sexp → Except String (Eremos.Script ⊕ Eremos.Problem)
  | .list [.reserved "check-sat"] =>
    match s.blocked with
    | some reason => .error s!"Eremos cannot read this problem: {reason}"
    | none => .ok (.inr (Eremos.Reader.problem s.builder s.asserts))
  | command =>
    match s.step command with
    | .error message => .error s!"Eremos cannot read this problem: {message}"
    | .exit => .error "there is no check-sat"
    | .continue s _ => .ok (.inl s)

/-- What Eremos asks its engines at the first `check-sat` of `commands`. -/
def problemOf (s : Eremos.Script) : List Eremos.Sexp → Except String Eremos.Problem
  | [] => .error "there is no check-sat"
  | command :: commands =>
    match runCommand s command with
    | .error message => .error message
    | .ok (.inr q) => .ok q
    | .ok (.inl s) => problemOf s commands

/-- The same for the text from `pos` on, which Eremos reads one command at a time. -/
def readFrom (input : ByteArray) (pos : Nat) (s : Eremos.Script) : Except String Eremos.Problem :=
  match Eremos.Sexp.next input pos with
  | .error e => .error s!"Eremos cannot read this problem: {e.message}"
  | .ok none => .error "there is no check-sat"
  | .ok (some (command, next)) =>
    match runCommand s command with
    | .error message => .error message
    | .ok (.inr q) => .ok q
    | .ok (.inl s) => readFrom input next s
partial_fixpoint

/-- The sorts are numbered from 1, as in `Theories.lean`. -/
def start : Eremos.Script := { builder := { declaredSorts := 1 } }

/-- What Eremos asks its engines at the first `check-sat`. What it makes of the commands is not
trusted here. -/
def readProblem? (text : String) : Except String Eremos.Problem := readFrom text.toUTF8 0 start

theorem readFrom_ok {b q} : ∀ {xs i s}, EremosLexer.Rest b i xs → readFrom b i s = .ok q →
    problemOf s (xs.map EremosLexer.ofSexp) = .ok q
  | [], i, s, h, hq => by
    rw [readFrom, EremosLexer.next_nil h] at hq
    contradiction
  | x :: xs, i, s, h, hq => by
    rw [readFrom] at hq
    split at hq
    · contradiction
    · contradiction
    · rename_i hr
      obtain ⟨j, he, hj⟩ := EremosLexer.next_cons h hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      rw [List.map_cons, problemOf]
      split at hq
      · contradiction
      · exact hq
      · exact readFrom_ok hj hq

/-- **Eremos solves the commands of the text.** They are the ones that `Noesis.Lexer` defines, so
that all that is left to compare is what Eremos makes of them. -/
theorem readProblem?_ok {text : String} {xs q} (hx : Lexer.Reads .problem text.toList xs)
    (h : readProblem? text = .ok q) : problemOf start (xs.map EremosLexer.ofSexp) = .ok q :=
  readFrom_ok (EremosLexer.rest_start hx) h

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
