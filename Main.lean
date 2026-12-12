import Noesis.Lexer

/-!
# The `noesis` command

`noesis tokens (--signature | --proof) FILE` prints the tokens of a file, one per
line, with `\`, newline, return and tab escaped. It exits 1 if the grammar
(`Noesis.Lexer`) does not read the file. `probes/lexer/` compares this with
ethos's own lexer.
-/

open Noesis.Lexer

def escape (tok : List Char) : String :=
  String.join <| tok.map fun
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | c => c.toString

def usage : String := "usage: noesis tokens (--signature | --proof) FILE"

def lexicon? : String → Option Lexicon
  | "--signature" => some .signature
  | "--proof" => some .proof
  | _ => none

def main (args : List String) : IO UInt32 := do
  match args with
  | ["tokens", mode, file] =>
    let some L := lexicon? mode | IO.eprintln usage; return 2
    let some text := String.fromUTF8? (← IO.FS.readBinFile file)
      | IO.eprintln s!"{file}: not UTF-8"; return 2
    let some toks := tokenize L text.toList
      | IO.eprintln s!"{file}: refused"; return 1
    let out ← IO.getStdout
    for t in toks do
      out.putStrLn (escape t)
    return 0
  | _ => IO.eprintln usage; return 2
