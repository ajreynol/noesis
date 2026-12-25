import Noesis.Proof.Lexer
import Noesis.Eunoia.Ethos
import Noesis.Tool.Show
import Noesis.Proof.Cvc5Lowering

/-!
# The `noesis` command

```
noesis tokens (--signature | --proof | --problem) FILE
noesis signature FILE
noesis proof [--signature SIG] FILE
noesis problem [--signature SIG] FILE
noesis cvc5 [--signature SIG] FILE
```

`tokens` prints the tokens of a file, one per line, with `\`, newline, return
and tab escaped. It exits 1 if the grammar (`Noesis.Lexer`) does not read the
file. `probes/lexer/` compares this with ethos's own lexer.

`signature` prints, for each command of a signature, what the Eunoia definition
makes of it: `in` the fragment, `outside` it, `skipped` because it bears on no
term, or `none`, no meaning. Then it counts them.

`proof` prints the term the definition gives each assumption of a proof, escaped
as `tokens` escapes a token, and each command it gives no meaning. The signature is `SIG` and the files the proof
includes. `probes/terms/` compares the terms with the ones ethos builds.

`problem` prints the term the problem reader (`Noesis.Problem`) gives each
assertion of an SMT-LIB problem, escaped in the same way, and each command it
refuses. `probes/problems/` checks that a proof's assumptions are among them.

`cvc5` prints the typed assertion trees of the pre-solving parser model.
With `--signature`, it prints the explicit CPC terms of the assertions.

`include` is resolved from the directory of the file that has it, and a file
already included is not read again. The definitions do not read `include`:
this command puts the file's commands in its place.
-/

open Noesis Noesis.Lexer Noesis.Eunoia Noesis.Show

def escape (tok : List Char) : String :=
  String.join <| tok.map fun
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | c => c.toString

def usage : String :=
  "usage: noesis tokens (--signature | --proof | --problem) FILE\n" ++
  "       noesis signature FILE\n" ++
  "       noesis proof [--signature SIG] FILE\n" ++
  "       noesis problem [--signature SIG] FILE\n" ++
  "       noesis cvc5 [--signature SIG] FILE"

def lexicon? : String → Option Lexicon
  | "--signature" => some .signature
  | "--proof" => some .proof
  | "--problem" => some .problem
  | _ => none

def readText (file : System.FilePath) : IO String := do
  let some text := String.fromUTF8? (← IO.FS.readBinFile file)
    | throw (IO.userError s!"{file}: not UTF-8")
  return text

/-- The file an `include` names, from the directory of `from`. -/
def includePath (src : System.FilePath) : Sexp → Option System.FilePath
  | .expr [.atom "include", .atom p] =>
    let p := if p.startsWith "\"" ∧ p.endsWith "\"" ∧ p.length ≥ 2 then
      (p.drop 1).dropEnd 1 |>.toString else p
    some ((src.parent.getD ".") / p)
  | _ => none

/--
The commands of `file`, read in lexicon `L`, with each `include` replaced by
the commands of the signature it names. `seen` holds the files already read.
-/
partial def load (L : Lexicon) (file : System.FilePath) (seen : IO.Ref (List String)) :
    IO (List Sexp) := do
  let real ← IO.FS.realPath file
  if (← seen.get).contains real.toString then return []
  seen.modify (real.toString :: ·)
  let some cmds := Lexer.readText L (← readText file)
    | throw (IO.userError s!"{file}: the lexical grammar does not read it")
  let mut out := #[]
  for cmd in cmds do
    match includePath file cmd with
    | some p => out := out ++ (← load .signature p seen)
    | none => out := out.push cmd
  return out.toList

def countStatus (lines : List (Sexp × Status)) (s : Status) : Nat :=
  (lines.filter (·.2 = s)).length

def runSignature (file : String) : IO UInt32 := do
  let cmds ← load .signature file (← IO.mkRef [])
  let (_, lines) := readSignature Scope.builtin cmds
  for (cmd, s) in lines do
    IO.println s!"{s.label}\t{commandHead cmd}\t{commandName cmd}"
  let whole := (elabSignature Scope.builtin cmds).isSome
  IO.println s!"# {lines.length} commands: {countStatus lines .inFragment} in, \
    {countStatus lines .untyped} in without the type of what they declare, \
    {countStatus lines .outside} outside, {countStatus lines .skipped} skipped, \
    {countStatus lines .noMeaning} with no meaning. \
    The definition reads the whole signature: {if whole then "yes" else "no"}."
  return 0

def runProof (sig : Option String) (file : String) : IO UInt32 := do
  let seen ← IO.mkRef []
  let sigCmds ← match sig with
    | some s => load .signature s seen
    | none => pure []
  -- The proof's own includes are signatures, read before its other commands.
  let proofCmds ← load .proof file seen
  let isFromProof := fun (c : Sexp) => commandHead c ∈ ["declare-const", "define", "assume",
    "step", "assume-push", "step-pop", "declare-sort", "declare-datatype",
    "declare-datatypes", "reference"]
  let (inc, own) := proofCmds.partition (fun c => !isFromProof c)
  let (Γ, sigLines) := readSignature Scope.builtin (sigCmds ++ inc)
  let sigNone := countStatus sigLines .noMeaning
  let lines := readProof Γ own
  let mut read := 0
  let mut assumes := 0
  let mut none := 0
  for l in lines do
    match l with
    | .assume name t =>
      read := read + 1
      IO.println s!"assume\t{name}\t{escape (showTerm t).toList}"
    | .noMeaning cmd =>
      none := none + 1
      if commandHead cmd = "assume" then assumes := assumes + 1
      IO.println s!"none\t{commandHead cmd}\t{commandName cmd}"
  IO.println s!"# {read} of {read + assumes} assumptions read; {none} commands of the proof \
    and {sigNone} of the signature with no meaning."
  return 0

def runProblem (sig : Option String) (file : String) : IO UInt32 := do
  let sigCmds ← match sig with
    | some s => load .signature s (← IO.mkRef [])
    | none => pure []
  let (Γ, _) := readSignature Scope.builtin sigCmds
  let some cmds := Lexer.readText .problem (← readText file)
    | throw (IO.userError s!"{file}: the lexical grammar does not read it")
  let lines := Show.readProblem Γ cmds
  let mut read := 0
  let mut refused := 0
  for l in lines do
    match l with
    | .assert t =>
      read := read + 1
      IO.println s!"assert\t{escape (showTerm t).toList}"
    | .refused cmd =>
      refused := refused + 1
      IO.println s!"none\t{commandHead cmd}\t{commandName cmd}"
  let whole := (Problem.readProblem Γ cmds).isSome
  IO.println s!"# {read} assertions read; {refused} commands refused. \
    The reader reads the whole problem: {if whole then "yes" else "no"}."
  return 0

def runCvc5 (signature : Option String) (file : String) : IO UInt32 := do
  let some problem := Cvc5.readText (← readText file)
    | IO.eprintln s!"{file}: outside the cvc5 parser fragment"; return 1
  match signature with
  | none =>
    for expr in problem.assertions do
      IO.println (Cvc5.showExpr expr)
  | some sig =>
    let cmds ← load .signature sig (← IO.mkRef [])
    let some scope := elabSignature Scope.builtin cmds
      | IO.eprintln s!"{sig}: could not read the signature"; return 1
    let some terms := Cvc5.lowerScript scope problem
      | IO.eprintln s!"{file}: could not lower every assertion to CPC"; return 1
    for term in terms.formulas do
      IO.println (escape (showTerm term).toList)
  return 0

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["tokens", mode, file] =>
      let some L := lexicon? mode | IO.eprintln usage; return 2
      let some toks := tokenize L (← readText file).toList
        | IO.eprintln s!"{file}: refused"; return 1
      let out ← IO.getStdout
      for t in toks do
        out.putStrLn (escape t)
      return 0
    | ["signature", file] => runSignature file
    | ["proof", "--signature", sig, file] => runProof (some sig) file
    | ["proof", file] => runProof none file
    | ["problem", "--signature", sig, file] => runProblem (some sig) file
    | ["problem", file] => runProblem none file
    | ["cvc5", "--signature", sig, file] => runCvc5 (some sig) file
    | ["cvc5", file] => runCvc5 none file
    | _ => IO.eprintln usage; return 2
  catch e =>
    IO.eprintln e
    return 2
