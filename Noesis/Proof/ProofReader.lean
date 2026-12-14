import Noesis.Proof
import Noesis.Proof.Lexer

/-!
# A reader for standalone proof text

`readText` reads a standalone proof over an elaborated signature, all or
nothing. `readText_iff` proves that it returns exactly what the grammar and
`Proof.elaborate` give, and `refutedText_iff` reduces `Proof.RefutedText` to
refutation of the terms it returns, which is what a checker proves about the
terms it checked. Nothing here is part of the definition.
-/

namespace Noesis.Proof

open Noesis.Eunoia

variable (M : Model)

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
