/-! The loop shared by the coverage programs, which [`coverage.py`](coverage.py) drives. -/

namespace Noesis

/-- Answer every line of standard input, whose fields are separated by tabs, with one line.
A program that takes too long is stopped from outside, since Lean cannot stop a computation. -/
partial def serve (answer : List String → IO String) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let say (s : String) : IO Unit := do
    output.putStrLn (s.replace "\n" " ")
    output.flush
  let rec loop : IO Unit := do
    let line ← input.getLine
    unless line.isEmpty do
      say (← try answer (line.trimAsciiEnd.toString.splitOn "\t") catch e => pure s!"error\t{e}")
      loop
  say "ready"
  loop

end Noesis
