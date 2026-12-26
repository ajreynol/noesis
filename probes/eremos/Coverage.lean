import EremosAnswers
import Serve

open Noesis LogosTheories EremosTheories

/-- Whether Eremos and Noesis read the same terms, and otherwise Eremos's message. It is `proved`
where `solve` does not compare. -/
def reading (text : String) : String :=
  match readProblem naming text, readProblem? text with
  | none, .error e => s!"neither\t{e}"
  | none, .ok _ => "only Noesis"
  | some _, .error e => s!"only checker\t{e}"
  | some p, .ok q =>
    if covers text then "proved"
    else if p.size > maxSize then "too large"
    else if termsOf q = p.assertions then "same" else "differ"

def answer (text : String) : String :=
  match solve text { steps := 20000 } with
  | .ok (.sat _) => "sat"
  | .ok .unsat => "unsat"
  | .ok (.unknown _) => "unknown"
  | .error e => s!"error\t{e}"

def main : IO Unit := serve fun
  | ["read", file] => return reading (← IO.FS.readFile file)
  | ["solve", file] => return answer (← IO.FS.readFile file)
  | _ => throw (IO.userError "unknown request")
