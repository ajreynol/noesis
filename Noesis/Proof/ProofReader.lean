import Noesis.Proof
import Noesis.Proof.SyntaxReader

/-!
# A reader for standalone proof text

`readText` reads a standalone proof over an elaborated signature, all or
nothing. `readText_iff` proves that it returns exactly what the grammar and
`Proof.elaborateIn` give, and `refutedText_iff` reduces `Proof.RefutedText` to
refutation of the terms it returns, which is what a checker proves about the
terms it checked. Nothing here is part of the definition.
-/

namespace Noesis.Proof

open Noesis.Eunoia

variable (M : Model)

/-- Read all declarations and assumptions over an already elaborated signature. -/
def readText (sig : Scope) (text : String) : Option Query := do
  let cmds ← Syntax.readProof text
  if Syntax.standalone cmds then elaborateIn { sig with inProof := true } cmds else none

/-- The reader returns exactly the declarations and assumptions the text writes. -/
theorem readText_iff {sig : Scope} {text : String} {p : Query} :
    readText sig text = some p ↔
      ∃ xs cmds, Lexer.Reads .proof text.toList xs ∧ Syntax.proof xs = some cmds ∧
        Syntax.standalone cmds = true ∧ elaborateIn { sig with inProof := true } cmds = some p := by
  simp [readText, Option.bind_eq_bind, Option.bind_eq_some_iff, Syntax.readProof_iff]
  exact ⟨fun ⟨cs, ⟨xs, hl, hs⟩, h⟩ => ⟨xs, hl, cs, hs, h⟩,
    fun ⟨xs, hl, cs, hs, h⟩ => ⟨cs, ⟨xs, hl, hs⟩, h⟩⟩

/-- A checker can establish refutation using the exact declarations and assumptions read. -/
theorem refutedText_iff {sig : Scope} {text : String} :
    RefutedText M sig text ↔
      ∃ p, readText sig text = some p ∧ M.RefutedTerms sig p.consts p.formulas := by
  constructor
  · rintro ⟨xs, cmds, hlex, hsyntax, hstandalone, p, helab, hrefuted⟩
    simp only [elaborate, hsyntax, Option.bind_some] at helab
    exact ⟨p, readText_iff.mpr ⟨xs, cmds, hlex, hsyntax, hstandalone, helab⟩, hrefuted⟩
  · rintro ⟨p, hread, hrefuted⟩
    obtain ⟨xs, cmds, hlex, hsyntax, hstandalone, helab⟩ := readText_iff.mp hread
    exact ⟨xs, cmds, hlex, hsyntax, hstandalone, p, by simp [elaborate, hsyntax, helab], hrefuted⟩

end Noesis.Proof
