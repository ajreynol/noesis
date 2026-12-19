import KairosBridge
import Kairos.Parser

/-!
# Reference checking from SMT-LIB text

Check the reference assertions decoded from the same store whose verdict
Kairos proves sound. The parser may fail or supply an arbitrary input. Its
output must pass the comparison with the independently read problem.
-/

namespace Noesis.KairosReference

open Eunoia Smtm SmtEval LogosBridge KairosBridge

theorem refutedTerms_of_reference {sig : Scope} {q : Query} {ds : Declarations} (p : Kairos.Input)
    (hd : ds.valid) (hc : q.consts = ds.constants)
    (ha : List.Forall₂ (fun t e => Agrees sig ds [] t (__eo_to_smt e)) q.formulas p.toLogos.assertions)
    (hr : p.assertions.isSome = true) (hin : p.inReference = true)
    (hk : p.verdict = some true) (ht : p.translation = true)
    (M : SmtModel) (hM : model_wf M) :
    Model.RefutedTerms (model M) sig q.consts q.formulas := by
  have hu := Kairos.Soundness.correct___kairos_input p hin hk ht
  simp only [hr, ↓reduceIte] at hu
  exact refutedTerms_of_kairos hd hc ha hu M hM

/-- Certify a reference input, including every assertion, even an unused one. -/
def certify (sig : Scope) (problem : String) (p : Kairos.Input) :
    Except String (PLift (SmtLib.UnsatisfiableText SmtLib.BoolInt.smt problem)) := do
  match hread : Cvc5.Reference.readText problem with
  | none => throw "unsupported or malformed Boolean/integer reference script"
  | some script =>
    match hlower : Cvc5.lowerScript sig script with
    | none => throw "could not lower the reference assertions to CPC"
    | some q => do
      let some ⟨ds, hd, hc⟩ := allocate (fun i _ => i) 1 q.consts
        | throw "unsupported declaration"
      let some ⟨ha⟩ := checkFormulas sig ds q.formulas p.toLogos.assertions
        | throw "unsupported assertion or disagreement with the Kairos reference"
      if hh : headsOk sig q then
        if hr : p.assertions.isSome then
          if hin : p.inReference then
            if hk : p.verdict = some true then
              if ht : p.translation then
                return ⟨by
                  obtain ⟨M, hM⟩ := exists_total_typed_model
                  exact Cvc5.Reference.unsatisfiableText_of_refuted (embedding hh M) hread hlower
                    (refutedTerms_of_reference p hd hc ha hr hin hk ht M hM)⟩
              else throw "Kairos rejected the translation"
            else throw "Kairos did not verify the refutation"
          else throw "a proof assumption is absent from the reference"
        else throw "Kairos input has no reference"
      else throw "the declared symbols conflict with the Boolean/integer operators"

def verify (sig : Scope) (problem proof : String) :
    Except String (PLift (SmtLib.UnsatisfiableText SmtLib.BoolInt.smt problem)) := do
  let some p ← Kairos.Parser.parseProof proof (some problem)
    | throw "Kairos could not construct a complete input"
  certify sig problem p

def checkReference (sig : Scope) (problem proof : String) : Except String Unit :=
  (verify sig problem proof).map fun _ => ()

/-- The only premise is success of the integrated checker. The conclusion
uses the mathematical structure independently of the supplied CPC signature. -/
theorem correct_reference (sig : Scope) (problem proof : String)
    (h : checkReference sig problem proof = .ok ()) :
    SmtLib.UnsatisfiableText SmtLib.BoolInt.smt problem := by
  unfold checkReference at h
  cases hv : verify sig problem proof with
  | ok cert => exact cert.down
  | error msg => rw [hv] at h; contradiction

end Noesis.KairosReference
