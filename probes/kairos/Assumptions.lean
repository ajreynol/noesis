import Noesis.Proof.ProofReader
import Noesis.Eunoia.Ethos
import Kairos.Checker.Api
import Kairos.Translate.Check
import Cpc.Api

/-! The standalone reader and Kairos on the same Boolean and integer proof inputs. -/

namespace Noesis.KairosProbe

open Eunoia

/-- Translate the explicit terms of this probe into Logos's checker terms. -/
def toLogos (consts : List (String × Eo.Term)) : Term → Option Eo.Term
  | .const c =>
    let name := match c with
      | "eo::List::cons" => "@list"
      | "eo::List::nil" => "@list.nil"
      | _ => c
    (consts.lookup c).orElse fun _ => do
      let op ← Eo.parserConfig.ops.find? (·.name == name)
      Eo.parserHeadTerm op.head []
  | .var x ty => do
    let mkVar ← Eo.parserBuilder.var
    return (mkVar x (Eo.ParserTerm.ofTerm (← toLogos consts ty))).value
  | .app f a => return .Apply (← toLogos consts f) (← toLogos consts a)
  | .numeral n => some (.Numeral n)
  | _ => none

def check (sig : Scope) (text : String) : Except String Unit := do
  let some p := Proof.readText sig text | throw "Noesis could not read the proof"
  -- For fresh constant declarations only, Logos numbers them from one, in order.
  let some consts := p.consts.zipIdx.mapM (fun ((name, ty), i) => do
    let type := Eo.ParserTerm.ofTerm (← toLogos [] ty)
    return (name, (Eo.parserBuilder.uconst name (i + 1) type).value))
    | throw "a declaration type could not be translated"
  let some assums := p.formulas.mapM (toLogos consts)
    | throw "an assumption could not be translated"
  let (logosAssums, cmds) ← Eo.parseProof text
  unless assums = logosAssums do
    throw "the translated Noesis assumptions differ from Logos's assumptions"
  unless Kairos.Checker.kairos_checker_is_refutation (Eo.logos_assumption_arglist assums) cmds do
    throw "Kairos rejected the refutation"
  unless Kairos.Translate.kairos_check_translation assums cmds do
    throw "Kairos rejected the translation"

def run (sigFile : String) (proofs : List String) : IO Unit := do
  let signature ← IO.FS.readFile sigFile
  let some sig := readSignatureText Scope.builtin signature
    | throw (IO.userError s!"{sigFile}: Noesis could not read the signature")
  for proof in proofs do
    match check sig (← IO.FS.readFile proof) with
    | .ok () => IO.println s!"{proof}: assumptions agree and Kairos returned correct"
    | .error msg => throw (IO.userError s!"{proof}: {msg}")

end Noesis.KairosProbe

def main : List String → IO Unit
  | sig :: proofs@(_ :: _) => Noesis.KairosProbe.run sig proofs
  | _ => throw (IO.userError "usage: lean --run Assumptions.lean SIGNATURE PROOF...")
