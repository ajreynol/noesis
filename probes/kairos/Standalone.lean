import Noesis.Proof.ProofReader
import KairosBridge

/-! # Checking the assumptions of standalone CPC text -/

namespace Noesis.KairosStandalone

open Eunoia SmtEval Smtm LogosBridge KairosBridge

/-- A Kairos verdict on corresponding assumptions refutes the standalone CPC text
    in every well-formed interpretation of the model's functions. -/
theorem refutedText_of_check {sig : Scope} {text : String} {p : Query}
    {ds : Declarations} {assums : List Eo.Term} {cmds : Eo.CCmdList}
    (hread : Proof.readText sig text = some p) (hd : ds.valid) (hc : p.consts = ds.constants)
    (ha : List.Forall₂ (fun t e => Agrees sig ds [] t (__eo_to_smt e)) p.formulas assums)
    (hk : Kairos.Checker.kairos_checker_is_refutation (Eo.logos_assumption_arglist assums) cmds = true)
    (ht : Kairos.Translate.kairos_check_translation assums cmds = true)
    (M : SmtModel) (hM : model_wf M) : Proof.RefutedText (model M) sig text := by
  apply (Proof.refutedText_iff (model M)).mpr
  refine ⟨p, hread, ?_⟩
  rw [Kairos.Translate.kairos_check_translation_eq, Bool.and_eq_true] at ht
  exact refutedTerms_of_kairos hd hc ha (Kairos.Soundness.correct___kairos_is_refutation _ _
    (Eo.translatableAssumptionList_of_check _ ht.1) (Eo.cmdListTranslationOk_of_check _ ht.2) hk) M hM

/-- Check the original proof text and return its refutation in the CPC text semantics. -/
def check (sig : Scope) (text : String) :
    Except String (PLift (∀ M, model_wf M → Proof.RefutedText (model M) sig text)) := do
  match hread : Proof.readText sig text with
  | none => throw "Noesis could not read the proof"
  | some p =>
    let (assums, cmds) ← Eo.parseProof text
    let some ⟨ds, hd, hc⟩ := allocate (fun i _ => i) 1 p.consts
      | throw "a declaration is outside the verified fragment"
    let some ⟨ha⟩ := checkFormulas sig ds p.formulas assums
      | throw "an assumption is outside the verified fragment or differs from Kairos's assumption"
    if hk : Kairos.Checker.kairos_checker_is_refutation (Eo.logos_assumption_arglist assums) cmds then
      if ht : Kairos.Translate.kairos_check_translation assums cmds then
        return ⟨refutedText_of_check hread hd hc ha hk ht⟩
      else throw "Kairos rejected the translation"
    else throw "Kairos rejected the refutation"

end Noesis.KairosStandalone

def main (args : List String) : IO Unit := do
  let sigFile :: proofs@(_ :: _) := args
    | throw (IO.userError "usage: lean --run Standalone.lean SIGNATURE PROOF...")
  let signature ← IO.FS.readFile sigFile
  let some sig := Noesis.Eunoia.readSignatureText Noesis.Eunoia.Scope.builtin signature
    | throw (IO.userError s!"{sigFile}: Noesis could not read the signature")
  for proof in proofs do
    match Noesis.KairosStandalone.check sig (← IO.FS.readFile proof) with
    | .ok _ => IO.println s!"{proof}: standalone proof verified"
    | .error msg => throw (IO.userError s!"{proof}: {msg}")
