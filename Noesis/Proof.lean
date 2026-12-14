import Noesis.Model
import Noesis.Lexer

/-!
# What the assumptions of a proof mean

A proof is a Eunoia file over a signature. Its terms are read by the Eunoia
definition, `Noesis.Eunoia`, with the signature's declarations in scope. This
file says which constants a proof declares and which terms it assumes, and what
a checker's `correct` about the proof should mean when it is not given the
problem: those terms, valued in a model of the signature (`Noesis.Model`),
cannot all hold.

Nothing here is particular to CPC. CPC is the signature this project is for,
and its examples use CPC's declarations. The signature's own rules and programs
are not studied here: a proof's steps are skipped, since if a step is misread,
the checker checks a different proof of the same assumptions.
-/

namespace Noesis.Proof

open Noesis.Eunoia

/-! ## Elaboration -/

/-- Commands of a proof that bear on no assumption. -/
def skippedCommands : List String :=
  ["step", "assume-push", "step-pop", "include", "reference"]

/-- What one command of a proof contributes. -/
inductive Step where
  /-- The constant `x`, of type `t`. -/
  | declares (x : String) (t : Term)
  /-- An assumption, the term `t`. -/
  | assumes (t : Term)
  | nothing

/--
One command of a proof, read in `Γ`: the scope the next command is read in, and
what it contributes. `elaborateIn` describes the commands.
-/
def step (Γ : Scope) : Sexp → Option (Scope × Step)
  | .expr [.atom "declare-const", .atom x, ty] => do
    let name ← symbolName x
    if Γ.declared name then none else
    let t ← readTerm Γ ty
    some (Γ.declare name (.const none) (some t), .declares name t)
  | .expr (.atom "define" :: .atom f :: .expr params :: body :: _) => do
    let name ← symbolName f
    if Γ.declared name then none else
    let e ← defineEntry Γ params body
    some (Γ.bind name e, .nothing)
  | .expr [.atom "assume", .atom _, F] => do
    some (Γ, .assumes (← readTerm Γ F))
  | .expr (.atom c :: _) => if c ∈ skippedCommands then some (Γ, .nothing) else none
  | _ => none

/--
What a proof declares and assumes, read in `Γ`, the scope its signature left.

- `(declare-const x T)` declares the constant `x`.
- `(define f (params) body)` makes `f` a macro.
- `(assume @p F)` contributes the term `F` stands for.
- `step`, `assume-push` and `step-pop` are skipped: if a step is misread, a
  checker checks a different proof of the same assumptions. `include` and
  `reference` are skipped: the caller reads the signature and passes `Γ`.

A proof has no `let`, and cannot name an `eo::` operator.
-/
def elaborateIn (Γ : Scope) : List Sexp → Option Query
  | [] => some ⟨[], []⟩
  | cmd :: rest => do
    let (Γ', s) ← step Γ cmd
    let p ← elaborateIn Γ' rest
    match s with
    | .declares x t => some { p with consts := (x, t) :: p.consts }
    | .assumes t => some { p with formulas := t :: p.formulas }
    | .nothing => some p

/-- What a proof over the signature `sig` declares and assumes. -/
def elaborate (sig : Scope) (proof : List Sexp) : Option Query :=
  elaborateIn { sig with inProof := true } proof

/-! ## Verdicts -/

variable (M : Model)

/--
Some interpretation of the proof's constants, each of its declared type, makes
every assumption true.
-/
def Satisfiable (sig : Scope) (proof : List Sexp) : Prop :=
  ∃ p, elaborate sig proof = some p ∧ M.SatisfiableTerms sig p.consts p.formulas

/--
What a checker's `correct` should mean when it is not given the problem: the
proof has a meaning, and its assumptions are refuted.
-/
def Refuted (sig : Scope) (proof : List Sexp) : Prop :=
  ∃ p, elaborate sig proof = some p ∧ M.RefutedTerms sig p.consts p.formulas

/-! ## Standalone proof text -/

/-- Standalone proof text uses the supplied signature and declares its own constants. -/
def standalone (cmds : List Sexp) : Bool :=
  cmds.all fun
    | .expr (.atom "include" :: _) | .expr (.atom "reference" :: _) => false
    | _ => true

/-- Read all declarations and assumptions over an already elaborated signature. -/
def readText (sig : Scope) (text : String) : Option Query := do
  let cmds ← Lexer.readText .proof text
  if standalone cmds then elaborate sig cmds else none

/-- The reader returns exactly the declarations and assumptions the text writes. -/
theorem readText_iff {sig : Scope} {text : String} {p : Query} :
    readText sig text = some p ↔
      ∃ cmds, Lexer.Reads .proof text.toList cmds ∧
        standalone cmds = true ∧ elaborate sig cmds = some p := by
  simp [readText, Option.bind_eq_bind, Option.bind_eq_some_iff, Lexer.readText_iff]

/-- The declarations and assumptions of this standalone text have a meaning and are refuted. -/
def RefutedText (sig : Scope) (text : String) : Prop :=
  ∃ cmds, Lexer.Reads .proof text.toList cmds ∧ standalone cmds = true ∧ Refuted M sig cmds

/-- A checker can establish refutation using the exact declarations and assumptions read. -/
theorem refutedText_iff {sig : Scope} {text : String} :
    RefutedText M sig text ↔
      ∃ p, readText sig text = some p ∧ M.RefutedTerms sig p.consts p.formulas := by
  constructor
  · rintro ⟨cmds, hlex, hstandalone, p, helab, hrefuted⟩
    exact ⟨p, readText_iff.mpr ⟨cmds, hlex, hstandalone, helab⟩, hrefuted⟩
  · rintro ⟨p, hread, hrefuted⟩
    obtain ⟨cmds, hlex, hstandalone, helab⟩ := readText_iff.mp hread
    exact ⟨cmds, hlex, hstandalone, p, helab, hrefuted⟩

end Noesis.Proof
