import EremosTheories

open Noesis

def main (files : List String) : IO Unit := do
  if files.isEmpty then throw (IO.userError "usage: SolveTheories.lean PROBLEM...")
  for file in files do
    match EremosTheories.solve (← IO.FS.readFile file) with
    | .ok (.sat _) => IO.println s!"{file}: sat"
    | .ok .unsat => IO.println s!"{file}: unsat"
    | .ok (.unknown reason) => IO.println s!"{file}: unknown ({reason})"
    | .error msg => throw (IO.userError s!"{file}: {msg}")
