import KairosBridge
import Instances
import Kairos.Parser

/-!
# Kairos's refutations, in the theories that Logos defines

Kairos accepts a proof from a reference problem. Here its reference must have the assertions
that Noesis reads from the problem's text. Then no Logos model satisfies the text.
-/

namespace Noesis.KairosTheories

open Smtm SmtEval LogosTheories

/-- Logos's parser reads `(- 1)` for a real as the opposite of a constant, and `(and p)` as
`(and p true)`. -/
instance : Dialect := cpc { negativeConstants := false, dropsUnits := false, castsInside := true }

/-- Logos's parser numbers the symbols from 1, in the order they are declared. -/
def naming (n : Nat) (_ : String) : native_String := native_uconst_id (n + 1)

theorem correct_of_equal {text : String} {instances : List SmtLib.Syntax.Instance} {p : Problem}
    (q : Kairos.Input) (hp : readProblem naming text instances = some p)
    (he : q.toLogos.assertions.map __eo_to_smt = p.assertions)
    (hr : q.assertions.isSome = true) (hin : q.inReference = true)
    (hk : q.verdict = some true) (ht : q.translation = true) : UnsatisfiableText text := by
  have hu := Kairos.Soundness.correct___kairos_input q hin hk ht
  simp only [hr, ↓reduceIte] at hu
  refine unsatisfiableText hp fun W hW hall => ?_
  have hEval := (RuleProofs.smt_satisfiability_false_iff _).mp hu W hW
  obtain ⟨e, hmem, hf⟩ := Kairos.Soundness.false_conjunct _ _ hEval
  have hmem := (Kairos.Checker.mem_logos_assumption_arglist _ _).mp hmem
  rw [hall _ (he ▸ List.mem_map_of_mem hmem)] at hf
  contradiction

/-- The parser is not trusted: the assertions it gives Kairos must be the terms that Noesis
reads. The instances come from those assertions, and are not trusted either. -/
def certify (problem : String) (q : Kairos.Input) :
    Except String (PLift (UnsatisfiableText problem)) :=
  let compare {instances p} (hp : readProblem naming problem instances = some p) :
      Except String (PLift (UnsatisfiableText problem)) :=
    if p.size > maxSize then throw "this problem is too large to compare without sharing" else
    if he : q.toLogos.assertions.map __eo_to_smt = p.assertions then
      if hr : q.assertions.isSome then
        if hin : q.inReference then
          if hk : q.verdict = some true then
            if ht : q.translation then return ⟨correct_of_equal q hp he hr hin hk ht⟩
            else throw "Kairos rejected the translation"
          else throw "Kairos did not verify the refutation"
        else throw "a proof assumption is absent from the reference"
      else throw "Kairos input has no reference"
    else throw "Noesis and Kairos read this problem differently"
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
