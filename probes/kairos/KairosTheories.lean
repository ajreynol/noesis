import KairosBridge
import Instances
import Asserted
import Kairos.Parser

/-!
# Kairos's refutations, in the theories that Logos defines

Kairos accepts a proof from a reference problem. Here its reference must have the assertions
that Noesis reads from the problem's text. Then no Logos model satisfies the text. In a problem
with definitions, the reference may instead have an assertion for each definition, as Kairos's
own parser gives.
-/

namespace Noesis.KairosTheories

open Smtm SmtEval LogosTheories

/-- Logos's parser reads `(- 1)` for a real as the opposite of a constant, and `(and p)` as
`(and p true)`. -/
instance : Dialect := cpc { negativeConstants := false, dropsUnits := false, castsInside := true }

/-- Logos's parser numbers the symbols from 1, in the order they are declared. -/
def naming (n : Nat) (_ : String) : native_String := native_uconst_id (n + 1)

theorem refuted {ts : List SmtTerm} (q : Kairos.Input)
    (he : q.toLogos.assertions.map __eo_to_smt = ts)
    (hr : q.assertions.isSome = true) (hin : q.inReference = true)
    (hk : q.verdict = some true) (ht : q.translation = true) (W : SmtModel) (hW : model_wf W) :
    ¬∀ t ∈ ts, __smtx_model_eval W t = .Boolean true := by
  intro hall
  have hu := Kairos.Soundness.correct___kairos_input q hin hk ht
  simp only [hr, ↓reduceIte] at hu
  have hEval := (RuleProofs.smt_satisfiability_false_iff _).mp hu W hW
  obtain ⟨e, hmem, hf⟩ := Kairos.Soundness.false_conjunct _ _ hEval
  have hmem := (Kairos.Checker.mem_logos_assumption_arglist _ _).mp hmem
  rw [hall _ (he ▸ List.mem_map_of_mem hmem)] at hf
  contradiction

/-- Check that Kairos refutes its assertions, which are the terms `ts`. -/
def refute {ts : List SmtTerm} (q : Kairos.Input)
    (he : q.toLogos.assertions.map __eo_to_smt = ts) :
    Except String (PLift (∀ W, model_wf W → ¬∀ t ∈ ts, __smtx_model_eval W t = .Boolean true)) :=
  if hr : q.assertions.isSome then
    if hin : q.inReference then
      if hk : q.verdict = some true then
        if ht : q.translation then return ⟨refuted q he hr hin hk ht⟩
        else throw "Kairos rejected the translation"
      else throw "Kairos did not verify the refutation"
    else throw "a proof assumption is absent from the reference"
  else throw "Kairos input has no reference"

/-- As `certify`, for a problem whose definitions Kairos reads as assertions. -/
def certifyDefinitions (problem : String) (instances : List SmtLib.Syntax.Instance)
    (q : Kairos.Input) : Except String (PLift (UnsatisfiableText problem)) :=
  match ha : readAssertedProblem naming problem instances with
  | none => throw "Noesis cannot read the definitions in this problem as assertions"
  | some a =>
    if a.size > maxSize then throw "this problem is too large to compare without sharing" else
    if he : q.toLogos.assertions.map __eo_to_smt = a.assertions then
      match hp : readProblem a.naming problem instances with
      | none => throw "Noesis cannot read this problem"
      | some p =>
        if hf : a.fits p then do
          let h ← refute q he
          return ⟨unsatisfiableAsserted hp ha hf h.down⟩
        else throw "this problem has definitions, and uses a function that is not applied"
    else throw "Noesis and Kairos read this problem differently"

/-- The parser is not trusted: the assertions it gives Kairos must be the terms that Noesis
reads. The instances come from those assertions, and are not trusted either. -/
def certify (problem : String) (q : Kairos.Input) :
    Except String (PLift (UnsatisfiableText problem)) :=
  let compare {instances p} (hp : readProblem naming problem instances = some p) :
      Except String (PLift (UnsatisfiableText problem)) :=
    if p.size > maxSize then throw "this problem is too large to compare without sharing" else
    if he : q.toLogos.assertions.map __eo_to_smt = p.assertions then do
      let h ← refute q he
      return ⟨unsatisfiableText hp h.down⟩
    else certifyDefinitions problem instances q
  match hp : readProblem naming problem with
  | some _ => compare hp
  | none =>
    match hp : readProblem naming problem
        (Search.findInstances problem q.toLogos.assertions) with
    | some _ => compare hp
    | none => throw "Noesis cannot read this problem"

private def verify (problem proof : String) :
    Except String (PLift (UnsatisfiableText problem)) := do
  let some q ← Kairos.Parser.parseProof proof (some problem)
    | throw "Kairos could not construct a complete input"
  certify problem q

def check (problem proof : String) : Except String Unit :=
  (verify problem proof).map fun _ => ()

theorem check_correct {problem proof : String} (h : check problem proof = .ok ()) :
    UnsatisfiableText problem := by
  unfold check at h
  cases hv : verify problem proof with
  | ok cert => exact cert.down
  | error msg => rw [hv] at h; contradiction

end Noesis.KairosTheories
