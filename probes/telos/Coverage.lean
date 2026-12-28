import TelosAnswers
import Serve

open Noesis LogosTheories TelosTheories

/-- Whether Telos and Noesis read the same terms, and otherwise Telos's message. It is `proved` where
`solve` does not compare. -/
def reading (text : String) : String :=
  let theirs := do
    let sc ← Telos.Frontend.readScript text
    sc.checkQueries
    Telos.Frontend.inputAssertions sc
  let alone := readProblem naming text
  let ours := match alone, theirs with
    | none, .ok nodes =>
      readProblem naming text (Search.findInstances text (nodes.map fun (n : Telos.Node) => n.toEo))
    | p, _ => p
  let sure := ((proved text).bind (readProblem naming text ·)).isSome
  match ours, theirs with
  | none, .error e => s!"neither\t{e}"
  | none, .ok _ => "only Noesis"
  | some _, .error e => s!"only checker\t{e}"
  | some p, .ok nodes =>
    if sure then "proved"
    else if p.size > maxSize then "too large"
    else if nodes.map termOf = p.assertions then "same" else "differ"

def answer (text : String) : String :=
  match solve text with
  | .ok .sat => "sat"
  | .ok .unsat => "unsat"
  | .ok .unknown => "unknown"
  | .error e => s!"error\t{e}"

def main : IO Unit := serve fun
  | ["read", file] => return reading (← IO.FS.readFile file)
  | ["solve", file] => return answer (← IO.FS.readFile file)
  | _ => throw (IO.userError "unknown request")
