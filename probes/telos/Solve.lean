import TelosSolver

open Noesis

def main (args : List String) : IO Unit := do
  let sigFile :: files@(_ :: _) := args
    | throw (IO.userError "usage: Solve.lean SIGNATURE PROBLEM...")
  let some sig := Eunoia.readSignatureText Eunoia.Scope.builtin (← IO.FS.readFile sigFile)
    | throw (IO.userError s!"{sigFile}: Noesis could not read the signature")
  for file in files do
    match TelosSolver.solve sig (← IO.FS.readFile file) with
    | .ok .sat => IO.println s!"{file}: sat"
    | .ok .unsat => IO.println s!"{file}: unsat"
    | .ok .unknown => IO.println s!"{file}: unknown"
    | .error msg => throw (IO.userError s!"{file}: {msg}")
