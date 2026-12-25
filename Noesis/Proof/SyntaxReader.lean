import Noesis.Proof.Lexer
import Noesis.Eunoia
import Noesis.SmtLib.Syntax

/-!
# Reading concrete syntax without a scope or model

The syntax modules define the grammars on s-expressions. Here we compose each
one with the verified lexer. A successful read witnesses both layers, including
the spelling of quoted symbols and the choice of lexicon.
-/

namespace Noesis

namespace Eunoia

def Syntax.readProof (text : String) : Option (List Syntax.Command) :=
  (Lexer.readText .proof text).bind Syntax.proof

def Syntax.readSignature (text : String) : Option (List Syntax.Declaration) :=
  (Lexer.readText .signature text).bind Syntax.signature

theorem Syntax.readProof_iff {text cmds} :
    Syntax.readProof text = some cmds ↔
      ∃ xs, Lexer.Reads .proof text.toList xs ∧ Syntax.proof xs = some cmds := by
  simp only [Syntax.readProof, Option.bind_eq_some_iff, Lexer.readText_iff]

theorem Syntax.readSignature_iff {text decls} :
    Syntax.readSignature text = some decls ↔
      ∃ xs, Lexer.Reads .signature text.toList xs ∧ Syntax.signature xs = some decls := by
  simp only [Syntax.readSignature, Option.bind_eq_some_iff, Lexer.readText_iff]

/-- Read an already flattened signature from the supplied initial scope. -/
def readSignatureText (Γ : Scope) (text : String) : Option Scope :=
  (Syntax.readSignature text).bind (elabDeclarations Γ)

theorem readSignatureText_iff {Γ text sig} :
    readSignatureText Γ text = some sig ↔
      ∃ xs, Lexer.Reads .signature text.toList xs ∧ elabSignature Γ xs = some sig := by
  simp only [readSignatureText, Syntax.readSignature, Option.bind_assoc, elabSignature,
    Option.bind_eq_some_iff, Lexer.readText_iff]

end Eunoia

namespace SmtLib.Syntax

def readProblem (text : String) : Option (List Command) :=
  (Lexer.readText .problem text).bind problem

theorem readProblem_iff {text cmds} :
    readProblem text = some cmds ↔
      ∃ xs, Lexer.Reads .problem text.toList xs ∧ problem xs = some cmds := by
  simp only [readProblem, Option.bind_eq_some_iff, Lexer.readText_iff]

end SmtLib.Syntax
end Noesis
