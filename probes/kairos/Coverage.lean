import KairosTheories
import Serve

open Noesis LogosTheories KairosTheories Smtm

/-- The words of a term as Lean prints it. -/
def words (t : SmtTerm) : List String :=
  let spaced := (toString (repr t)).map fun c => if c = '(' ∨ c = ')' ∨ c = '\n' then ' ' else c
  (spaced.splitOn " ").filter (¬·.isEmpty)

/-- Where Noesis and Kairos first read a problem differently: a word of Kairos's term and one
of Noesis's. A problem with definitions has a reading with more assertions, too. -/
def difference (problem proof : String) : String :=
  match Kairos.Parser.parseProof proof (some problem) with
  | .ok (some q) =>
    let theirs := q.toLogos.assertions.map __eo_to_smt
    let instances := if (readProblem naming problem).isSome then [] else
      Search.findInstances problem q.toLogos.assertions
    let readings := ((readProblem naming problem instances).map (·.assertions)).toList ++
      ((readAssertedProblem naming problem instances).map (·.assertions)).toList
    match readings.find? (·.length = theirs.length) with
    | none => "a different number of assertions"
    | some ours =>
      match (theirs.zip ours).find? fun (a, b) => a ≠ b with
      | none => "no difference"
      | some (a, b) =>
        match ((words a).zip (words b)).find? fun (x, y) => x ≠ y with
        | some (x, y) => s!"{x}\t{y}"
        | none => "one term is longer"
  | _ => "Kairos cannot read the proof"

def main : IO Unit := serve fun
  | ["check", problem, proof] => do
      match check (← IO.FS.readFile problem) (← IO.FS.readFile proof) with
      | .ok () => return "verified"
      | .error e => return s!"error\t{e}"
  | ["difference", problem, proof] => do
      return difference (← IO.FS.readFile problem) (← IO.FS.readFile proof)
  | _ => throw (IO.userError "unknown request")
