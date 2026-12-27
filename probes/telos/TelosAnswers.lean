import TelosScript

/-!
# Telos answers about SMT-LIB text

Telos's parser is proved to read the right terms in the texts that `covers` accepts
(`TelosScript.lean`), and in those that `listed` gives a list of instances for. There Noesis only has to
read the text itself. For the other texts it compares Telos's terms with its own.
-/

namespace Noesis.TelosTheories

open LogosTheories
open Telos.Frontend (inputAssertions)
open Telos.Solver (Answer)

/-- Whether the theorem about Telos's parser covers a text. -/
def covers (text : String) : Bool :=
  (Lexer.readText .problem text).any (TelosScript.okScript false)

/-- The instances of the sorts with parameters in a text, if the theorem covers the text with them. They have to
fit what Telos has made by the end of the text. So the search for them is not trusted. -/
def listed (text : String) : Option (List SmtLib.Syntax.Instance) :=
  if (Lexer.readText .problem text).any (TelosScript.okScript true) then
    (TelosScript.tablesOf text).bind fun f =>
      let is := Search.findInstances text (f.instances.toList.map fun i => i.2.toEo)
      if TelosInstances.fits is f then some is else none
  else none

/-- The instances to read a text with, if the theorem covers it. -/
def proved (text : String) : Option (List SmtLib.Syntax.Instance) := if covers text then some [] else listed text

theorem right_of_proved {text is p sc ns} (hc : proved text = some is)
    (hp : readProblem naming text is = some p) (hs : Telos.Frontend.readScript text = .ok sc)
    (hn : inputAssertions sc = .ok ns) : ns.map termOf = p.assertions := by
  unfold proved at hc
  split at hc
  · rename_i h
    obtain rfl := Option.some.inj hc
    exact TelosScript.readScript_terms hp (fun xs hxs => by simpa [covers, hxs] using h) hs hn
  · unfold listed at hc
    split at hc <;> try contradiction
    rename_i h
    obtain ⟨f, hf, hc⟩ := Option.bind_eq_some_iff.mp hc
    dsimp only at hc
    split at hc <;> try contradiction
    rename_i hfits
    obtain rfl := Option.some.inj hc
    exact TelosScript.readScript_terms_generic hp hf hfits (fun xs hxs => by simpa [hxs] using h) hs hn

private def verify (text : String) (u : Telos.Preprocess.UserOptions) (viaSat : Bool) :
    Except String { a : Answer // Correct text a } :=
  match hsc : Telos.Frontend.readScript text with
  | .error msg => throw msg
  | .ok sc =>
    match hc : proved text with
    | some is =>
      match hp : readProblem naming text is, hn : inputAssertions sc with
      | some _, .ok _ =>
        match hs : Telos.Frontend.solve sc u viaSat with
        | .error msg => throw msg
        | .ok a => return ⟨a, correct_of_equal hp hn (right_of_proved hc hp hsc hn) hs⟩
      | _, _ => certify text sc u viaSat
    | none => certify text sc u viaSat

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
