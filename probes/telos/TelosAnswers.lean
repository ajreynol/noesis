import TelosScript

/-!
# Telos answers about SMT-LIB text

Telos's parser is proved to read the right terms in the texts that `covers` accepts
(`TelosScript.lean`). There Noesis only has to read the text itself. For the other texts it
compares Telos's terms with its own.
-/

namespace Noesis.TelosTheories

open LogosTheories
open Telos.Frontend (inputAssertions)
open Telos.Solver (Answer)

/-- Whether the theorem about Telos's parser covers a text. -/
def covers (text : String) : Bool :=
  (Lexer.readText .problem text).any TelosScript.okScript

theorem right_of_covers {text p sc ns} (hc : covers text = true)
    (hp : readProblem naming text = some p) (hs : Telos.Frontend.readScript text = .ok sc)
    (hn : inputAssertions sc = .ok ns) : ns.map termOf = p.assertions :=
  TelosScript.readScript_terms hp (fun xs hxs => by simpa [covers, hxs] using hc) hs hn

private def verify (text : String) (u : Telos.Preprocess.UserOptions) (viaSat : Bool) :
    Except String { a : Answer // Correct text a } :=
  match hsc : Telos.Frontend.readScript text with
  | .error msg => throw msg
  | .ok sc =>
    if hc : covers text then
      match hp : readProblem naming text, hn : inputAssertions sc with
      | some _, .ok _ =>
        match hs : Telos.Frontend.solve sc u viaSat with
        | .error msg => throw msg
        | .ok a => return ⟨a, correct_of_equal hp hn (right_of_covers hc hp hsc hn) hs⟩
      | _, _ => certify text sc u viaSat
    else certify text sc u viaSat

def solve (text : String) (u : Telos.Preprocess.UserOptions := {}) (viaSat : Bool := false) :
    Except String Answer :=
  (verify text u viaSat).map Subtype.val

theorem solve_correct {text u viaSat a} (h : solve text u viaSat = .ok a) : Correct text a := by
  unfold solve at h
  cases hv : verify text u viaSat with
  | ok result => rw [hv] at h; cases h; exact result.property
  | error msg => rw [hv] at h; contradiction

theorem solve_unsat_correct {text u viaSat} (h : solve text u viaSat = .ok .unsat) :
    UnsatisfiableText text := solve_correct h

theorem solve_sat_correct {text u viaSat} (h : solve text u viaSat = .ok .sat) :
    SatisfiableText text := solve_correct h

end Noesis.TelosTheories
