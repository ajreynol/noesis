import EremosCommands

/-!
# Eremos answers about SMT-LIB text

Eremos's reader is proved to read the right terms in the texts that `covers` accepts
(`EremosCommands.lean`). There Noesis only has to read the text itself. For the other texts it
compares Eremos's terms with its own.
-/

namespace Noesis.EremosTheories

open LogosTheories
open Eremos (Limits Result)

/-- Whether the theorem about Eremos's reader covers a text. -/
def covers (text : String) : Bool :=
  (Lexer.readText .problem text).any EremosCommands.okScript

theorem right_of_covers {text p q} (hc : covers text = true)
    (hp : readProblem naming text = some p) (hq : readProblem? text = .ok q) :
    termsOf q = p.assertions :=
  EremosCommands.readProblem?_terms hp (fun xs hxs => by simpa [covers, hxs] using hc) hq

private def verify (text : String) (limits : Limits) :
    Except String { a : Result // Correct text a } :=
  match hq : readProblem? text with
  | .error msg => throw msg
  | .ok q =>
    if hc : covers text then
      match hp : readProblem naming text with
      | some _ => return ⟨Eremos.solve q limits, correct_of_equal hp (right_of_covers hc hp hq)⟩
      | none => throw "Noesis cannot read this problem"
    else certify text q limits

def solve (text : String) (limits : Limits := {}) : Except String Result :=
  (verify text limits).map Subtype.val

theorem solve_correct {text limits a} (h : solve text limits = .ok a) : Correct text a := by
  unfold solve at h
  cases hv : verify text limits with
  | ok result => rw [hv] at h; cases h; exact result.property
  | error msg => rw [hv] at h; contradiction

theorem solve_unsat_correct {text limits} (h : solve text limits = .ok .unsat) :
    UnsatisfiableText text := solve_correct h

theorem solve_sat_correct {text limits m} (h : solve text limits = .ok (.sat m)) :
    SatisfiableText text := solve_correct h

end Noesis.EremosTheories
