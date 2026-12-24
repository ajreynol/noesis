import KairosTheories

open Noesis

def main (args : List String) : IO Unit := do
  let [problemFile, proofFile] := args
    | throw (IO.userError "usage: CheckTheories.lean PROBLEM PROOF")
  match KairosTheories.check (← IO.FS.readFile problemFile) (← IO.FS.readFile proofFile) with
  | .ok () => IO.println s!"{problemFile}: verified unsatisfiable"
  | .error msg => throw (IO.userError s!"{problemFile}: {msg}")
