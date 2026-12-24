import TelosTheories

open Noesis

def main (files : List String) : IO Unit := do
  if files.isEmpty then throw (IO.userError "usage: SolveTheories.lean PROBLEM...")
  for file in files do
    match TelosTheories.solve (← IO.FS.readFile file) with
    | .ok .sat => IO.println s!"{file}: sat"
    | .ok .unsat => IO.println s!"{file}: unsat"
    | .ok .unknown => IO.println s!"{file}: unknown"
    | .error msg => throw (IO.userError s!"{file}: {msg}")
