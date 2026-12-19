import LogosBridge
import KairosVerification.Soundness

/-! Kairos encodes assertions and standalone assumptions with the same conjunction. -/

namespace Noesis.KairosBridge

open Eunoia Smtm SmtEval LogosBridge

/-- Decode the false conjunct provided by Kairos's soundness theorem. -/
theorem refutedTerms_of_kairos {sig : Scope} {p : Query}
    {ds : Declarations} {es : List Eo.Term}
    (hd : ds.valid) (hc : p.consts = ds.constants)
    (ha : List.Forall₂ (fun t e => Agrees sig ds [] t (__eo_to_smt e)) p.formulas es)
    (hFalse : eo_satisfiability (Eo.logos_assumption_term es) false)
    (M : SmtModel) (hM : model_wf M) :
    Model.RefutedTerms (model M) sig p.consts p.formulas := by
  refine refutedTerms_of_agreement hd hc ha ?_ M hM
  intro W hw hall
  have hEval := (RuleProofs.smt_satisfiability_false_iff _).mp hFalse W hw
  obtain ⟨e, he, hf⟩ := Kairos.Soundness.false_conjunct _ _ hEval
  have ht := hall e ((Kairos.Checker.mem_logos_assumption_arglist _ _).mp he)
  rw [hf] at ht
  contradiction

end Noesis.KairosBridge
