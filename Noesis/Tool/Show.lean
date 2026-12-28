import Noesis.Eunoia
import Noesis.Proof.Problem
import Noesis.Proof.ProofReader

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

/-- The name a constant is written with: an overload `f|k` is written `f`, as ethos writes it. -/
def constName (c : String) : String := (c.splitOn "|").headD c

mutual

/--
A term as text, with each application written out flat: `((f a) b)` is
`(f a b)`. A variable is written as ethos prints one, `(eo::var "x" T)`, and so
is the binary of width 0, which `#b` cannot write: `(eo::to_bin 0 0)`.
-/
def showTerm : Term → String
  | .const c => constName c
  | .var x ty => "(eo::var " ++ quoteString x ++ " " ++ showTerm ty ++ ")"
  | .param i => s!"$param{i}"
  | .numeral n => toString n
  | .rational n d => s!"{n}/{d}"
  | .binary [] => "(eo::to_bin 0 0)"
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
  /--
  It declares a constant the fragment reads, but not the constant's type: a term
  is outside wherever that type would decide it.
  -/
  | untyped
  /-- It declares a name, but the fragment does not read its declaration. -/
  | outside
  /-- It bears on no term, such as `declare-rule`. -/
  | skipped
  /-- The definition gives it no meaning, and so gives none to the file. -/
  | noMeaning
  deriving DecidableEq, Repr

def Status.label : Status → String
  | .inFragment => "in"
  | .untyped => "untyped"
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
    -- A constant's declaration is in if its type, under the name `y`, is read.
    let typed (y : String) : Status :=
      if commandHead cmd ∈ ["declare-const", "declare-parameterized-const"] ∧
        (Γ'.types y).isNone then .untyped else .inFragment
    let status :=
      if commandHead cmd = "declare-consts" then
        if (Γ'.literalTypes (commandName cmd)).isNone then .untyped else .inFragment
      else match symbolName (commandName cmd) with
      | some x =>
        match Γ'.find x, Γ.find x with
          | some .outside, _ => .outside
          | some (.overloaded ((_, .outside) :: _)), _ => .outside
          | some (.overloaded ((y, _) :: _)), _ => typed y
          | some _, none => typed x
          | _, _ => .skipped
      | none => .skipped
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
A proof's commands, read in turn over the signature `sig` by `Proof.step`, the
step `Proof.elaborate` takes for each command, in the scope the commands kept so far
left. If the definition gives a command no meaning, it is reported and not kept.
-/
def readProof (sig : Scope) (cmds : List Sexp) : List ProofLine :=
  go { sig with inProof := true } cmds
where
  go (Γ : Scope) : List Sexp → List ProofLine
    | [] => []
    | cmd :: rest =>
      match (Syntax.command cmd).bind (Proof.step Γ) with
      | some (Γ', step) =>
        let line := match step with
          | .assumes t => [ProofLine.assume (commandName cmd) t]
          | _ => []
        line ++ go Γ' rest
      | none => .noMeaning cmd :: go Γ rest

/-- What the command reports for one command of an SMT-LIB problem. -/
inductive ProblemLine where
  /-- An assertion, with the term the problem reader gives it. -/
  | assert (term : Term)
  /-- A command the reader refuses. -/
  | refused (cmd : Sexp)

/--
A problem's commands, read in turn over the signature `sig` by the problem
reader, up to the first query. A command it refuses is reported and
stepped over, and a symbol it does not declare is then unknown to it.
-/
def readProblem (sig : Scope) (cmds : List Sexp) : List ProblemLine :=
  go .empty cmds
where
  go (Δ : Problem.Locals) : List Sexp → List ProblemLine
    | [] => []
    | .expr [.atom "check-sat-assuming", .expr ts] :: _ => ts.map fun t =>
      match (SmtLib.Syntax.term t).bind (Problem.readExpr sig Δ) with
      | some t => .assert t
      | none => .refused (.expr [.atom "assert", t])
    | cmd :: rest =>
      match SmtLib.Syntax.command cmd with
      | some .checkSat => []
      | some (.declareConst x s) =>
        match Problem.declared sig Δ x (sig.readSort s.toSexp) with
        | some (name, _) => go (Δ.bind name .const) rest
        | none => .refused cmd :: go Δ rest
      | some (.declareFun x args s) =>
        match Problem.declared sig Δ x (Problem.funSort sig args s) with
        | some (name, _) => go (Δ.bind name .const) rest
        | none => .refused cmd :: go Δ rest
      | some (.assertion f) =>
        match Problem.readExpr sig Δ f with
        | some t => .assert t :: go Δ rest
        | none => .refused cmd :: go Δ rest
      | some (.setLogic _) | some (.setInfo ..) | some (.setOption ..) => go Δ rest
      | _ => .refused cmd :: go Δ rest

end Noesis.Show
