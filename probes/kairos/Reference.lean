import Noesis.Proof.BoolInt
import KairosBridge
import Kairos.Parser
import Cpc.Proofs.TypePreservation.Nonvacuity

/-!
# Reference checking from SMT-LIB text

Check the reference assertions decoded from the same store whose verdict
Kairos proves sound. The parser may fail or supply an arbitrary input. Its
output must pass the comparison with the independently read problem.
-/

namespace Noesis.KairosReference

open Eunoia Smtm SmtEval KairosBridge
open Cvc5.Reference (Embedding Operations)

private def encode : SmtLib.BoolInt.Value → Value
  | .bool b => .smt (.Boolean b)
  | .int n => .smt (.Numeral n)

/-- The primitive heads after lowering. A declaration cannot shadow one of
these constants and the signature cannot treat one as a binder. -/
private def heads : List String :=
  ["true", "false", "not", "and", "or", "=>", "=", "+", "*", "-", "-|2", "<", "<=", ">", ">="]

def headsOk (sig : Scope) (q : Query) : Bool :=
  heads.all fun x => Cvc5.ordinaryHead sig x && decide (x ∉ q.consts.map Prod.fst)

private theorem operations {sig q} (h : headsOk sig q) (M : SmtModel) (J : String → Value) :
    Operations (Cvc5.semantics (model M) sig ((model M).interp q.consts J)) (some ∘ encode) := by
  let A := Cvc5.semantics (model M) sig ((model M).interp q.consts J)
  have atom (x : String) (hx : x ∈ heads) : A.atom x = signatureValue x := by
    have hn := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h x hx)).2
    simp [A, Cvc5.semantics, Model.constValue, Model.interp, hn, model]
  have app (x : String) (hx : x ∈ heads) (args : List (Option (model M).Val)) :
      A.apply x args = (model M).applyAllO (signatureValue x) args := by
    have ho := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h x hx)).1
    change (if Cvc5.ordinaryHead sig x then (model M).applyAllO (A.atom x) args else none) = _
    rw [ho, atom x hx]
    rfl
  change Operations A _
  constructor
  · exact atom "true" (by decide)
  · exact atom "false" (by decide)
  · intro n; rfl
  all_goals
    intros
    refine (app _ ?_ _).trans ?_
    · decide
    try rfl
  · rename_i x y
    have he : native_veq (.Boolean x) (.Boolean y) = decide (x = y) := by simp [native_veq]
    exact congrArg (fun b => some (Value.smt (.Boolean b))) he
  · rename_i x y
    have he : native_veq (.Numeral x) (.Numeral y) = decide (x = y) := by simp [native_veq]
    exact congrArg (fun b => some (Value.smt (.Boolean b))) he

private noncomputable def embedding {sig q} (h : headsOk sig q) (M : SmtModel) :
    Embedding (model M) sig q where
  encode := encode
  truth := by simp [encode, Model.true, model]
  sorted v := by
    cases v with
    | bool => exact ⟨.Bool, rfl, rfl, rfl⟩
    | int => exact ⟨.Int, rfl, rfl, rfl⟩
  ops := operations h M

theorem refutedTerms_of_reference {sig : Scope} {q : Query} {ds : Declarations} (p : Kairos.Input)
    (hd : ds.valid) (hc : q.consts = ds.constants)
    (ha : List.Forall₂ (fun t e => Agrees sig ds [] t (__eo_to_smt e)) q.formulas p.toLogos.assertions)
    (hr : p.assertions.isSome = true) (hin : p.inReference = true)
    (hk : p.verdict = some true) (ht : p.translation = true)
    (M : SmtModel) (hM : model_wf M) :
    Model.RefutedTerms (model M) sig q.consts q.formulas := by
  have hu := Kairos.Soundness.correct___kairos_input p hin hk ht
  simp only [hr, ↓reduceIte] at hu
  exact refutedTerms_of_agreement hd hc ha hu M hM

/-- Certify a reference input, including every assertion, even an unused one. -/
def certify (sig : Scope) (problem : String) (p : Kairos.Input) :
    Except String (PLift (SmtLib.UnsatisfiableText SmtLib.BoolInt.smt problem)) := do
  match hread : Cvc5.Reference.readText problem with
  | none => throw "unsupported or malformed Boolean/integer reference script"
  | some script =>
    match hlower : Cvc5.lowerScript sig script with
    | none => throw "could not lower the reference assertions to CPC"
    | some q => do
      let some ⟨ds, hd, hc⟩ := allocate 1 q.consts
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
