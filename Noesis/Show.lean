import Noesis.Eunoia
import Noesis.Problem

/-!
# Printing what the definitions give a file

Tooling for the `noesis` command. Nothing here is part of a definition. It
prints terms, and it walks a file one command at a time, so that a command the
definition gives no meaning can be reported and stepped over. The definition
itself gives a file with such a command no meaning at all.
-/

namespace Noesis.Show

open Noesis.Eunoia

/-- A string literal, with `"` doubled. -/
def quoteString (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c => if c = '"' then "\"\"" else c.toString) ++ "\""

mutual

/--
A term as text, with each application written out flat: `((f a) b)` is
`(f a b)`. A variable is written as ethos prints one, `(eo::var "x" T)`.
-/
def showTerm : Term → String
  | .const c => c
  | .var x ty => "(eo::var " ++ quoteString x ++ " " ++ showTerm ty ++ ")"
  | .param i => s!"$param{i}"
  | .numeral n => toString n
  | .rational n d => s!"{n}/{d}"
  | .binary bits => "#b" ++ String.join (bits.map fun b => if b then "1" else "0")
  | .string s => quoteString s
  | .app f a => showApp f [showTerm a]

/-- `f` applied to the arguments already written, `args`. -/
def showApp : Term → List String → String
  | .app f a, args => showApp f (showTerm a :: args)
  | h, args => "(" ++ " ".intercalate (showTerm h :: args) ++ ")"

end

/-- The command's name, such as `declare-const`. -/
def commandHead : Sexp → String
  | .expr (.atom c :: _) => c
  | _ => "?"

/-- The name a command declares, as written, if it has one. -/
def commandName : Sexp → String
  | .expr (.atom _ :: .atom x :: _) => x
  | _ => ""

/-- What the definition makes of one command of a signature. -/
inductive Status where
  /-- It declares a name the fragment reads, or literals. -/
  | inFragment
  /-- It declares a name, but the fragment does not read its declaration. -/
  | outside
  /-- It bears on no term, such as `declare-rule`. -/
  | skipped
  /-- The definition gives it no meaning, and so gives none to the file. -/
  | noMeaning
  deriving DecidableEq, Repr

def Status.label : Status → String
  | .inFragment => "in"
  | .outside => "outside"
  | .skipped => "skipped"
  | .noMeaning => "none"

/--
One command of a signature, read in `Γ`. A command with no meaning leaves its
name, if it has one, outside the fragment, so that the commands after it can
still be measured.
-/
def stepSignature (Γ : Scope) (cmd : Sexp) : Scope × Status :=
  match elabSignature Γ [cmd] with
  | some Γ' =>
    let status := match symbolName (commandName cmd) with
      | some x =>
        if commandHead cmd = "declare-consts" then .inFragment
        else match Γ'.find x, Γ.find x with
          | some .outside, _ => .outside
          | some _, none => .inFragment
          | _, _ => .skipped
      | none => if commandHead cmd = "declare-consts" then .inFragment else .skipped
    (Γ', status)
  | none =>
    match symbolName (commandName cmd) with
    | some x => if Γ.declared x then (Γ, .noMeaning) else (Γ.bind x .outside, .noMeaning)
    | none => (Γ, .noMeaning)

/-- A signature's commands, read in turn from `Γ`, each with what became of it. -/
def readSignature (Γ : Scope) : List Sexp → Scope × List (Sexp × Status)
  | [] => (Γ, [])
  | cmd :: rest =>
    let (Γ', s) := stepSignature Γ cmd
    let (Γ'', out) := readSignature Γ' rest
    (Γ'', (cmd, s) :: out)

/-- What the command reports for one command of a proof. -/
inductive ProofLine where
  /-- An assumption, with its name and the term the definition gives it. -/
  | assume (name : String) (term : Term)
  /-- A command the definition gives no meaning, and so none to the proof. -/
  | noMeaning (cmd : Sexp)

/--
A proof's commands, read in turn over the signature `sig`. Each command that
bears on assumptions is read after the ones kept so far, by `elabProof` itself.
If the definition gives it no meaning, it is reported and not kept.
-/
def readProof (sig : Scope) (cmds : List Sexp) : List ProofLine :=
  go [] cmds
where
  go (kept : List Sexp) : List Sexp → List ProofLine
    | [] => []
    | cmd :: rest =>
      if commandHead cmd ∈ skippedProofCommands then go kept rest
      else
        match elabProof sig (kept ++ [cmd]) with
        | some p =>
          let line := if commandHead cmd = "assume" then
              match p.assumptions.getLast? with
              | some t => [ProofLine.assume (commandName cmd) t]
              | none => []
            else []
          line ++ go (kept ++ [cmd]) rest
        | none => .noMeaning cmd :: go kept rest

/-- What the command reports for one command of an SMT-LIB problem. -/
inductive ProblemLine where
  /-- An assertion, with the term the problem reader gives it. -/
  | assert (term : Term)
  /-- A command the reader refuses. -/
  | refused (cmd : Sexp)

/--
A problem's commands, read in turn over the signature `sig` by the problem
reader, up to the first `check-sat`. A command it refuses is reported and
stepped over, and a symbol it does not declare is then unknown to it.
-/
def readProblem (sig : Scope) (cmds : List Sexp) : List ProblemLine :=
  go .empty cmds
where
  go (Δ : Problem.Locals) : List Sexp → List ProblemLine
    | [] => []
    | .expr [.atom "check-sat"] :: _ => []
    | cmd@(.expr [.atom "declare-const", .atom x, s]) :: rest =>
      match Problem.declared sig Δ x (Problem.readSort sig s) with
      | some (name, _) => go (Δ.bind name .const) rest
      | none => .refused cmd :: go Δ rest
    | cmd@(.expr [.atom "declare-fun", .atom x, .expr args, s]) :: rest =>
      match Problem.declared sig Δ x (Problem.funSort sig args s) with
      | some (name, _) => go (Δ.bind name .const) rest
      | none => .refused cmd :: go Δ rest
    | cmd@(.expr [.atom "assert", F]) :: rest =>
      match Problem.readExpr sig Δ F with
      | some t => .assert t :: go Δ rest
      | none => .refused cmd :: go Δ rest
    | cmd :: rest =>
      if commandHead cmd ∈ SmtLib.skippedCommands then go Δ rest else .refused cmd :: go Δ rest

end Noesis.Show
