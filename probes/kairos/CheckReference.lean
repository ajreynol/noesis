import Reference

open Noesis

def main (args : List String) : IO Unit := do
  let [sigFile, problemFile, proofFile] := args
    | throw (IO.userError "usage: CheckReference.lean SIGNATURE PROBLEM PROOF")
  let some sig := Eunoia.readSignatureText Eunoia.Scope.builtin (← IO.FS.readFile sigFile)
    | throw (IO.userError s!"{sigFile}: Noesis could not read the signature")
  let problem ← IO.FS.readFile problemFile
  let proof ← IO.FS.readFile proofFile
  match KairosReference.checkReference sig problem proof with
  | .ok () => IO.println s!"{problemFile}: reference verified unsatisfiable"
  | .error msg => throw (IO.userError s!"{problemFile}: {msg}")
