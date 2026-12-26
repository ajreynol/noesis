import Instances
import TelosSolver

/-!
# Telos answers about SMT-LIB text, for all theories the reader covers

`TelosSolver.lean` covers Booleans and integers with a meaning that does not use Logos.
This file covers the theories of `probes/logos/Theories.lean`, whose meaning is Logos's.

Telos's input assertions must be exactly the terms that `readProblem` reads. No CPC
signature is involved: the terms are compared after Telos's translation to SMT terms,
which its own theorem is about.
-/

namespace Noesis.TelosTheories

open Smtm SmtEval LogosTheories
open Telos (Node TrueIn)
open Telos.Frontend (Script inputAssertions)
open Telos.Preprocess (inputNode)
open Telos.Solver (Answer)

/-- Telos reads `(and p)` as `p`. -/
@[reducible] def style : Style := { dropsUnits := true, castsInside := false }

/-- Telos reads `(< x y z)` as `(and (< x y) (< y z))` and `(- x y z)` as `(- (- x y) z)`, and
then casts the arguments of each. If some are integers and some are reals, then this is not what
`builders` gives, so we do not read it. -/
def unmixed (g : Builder) : Builder := fun Ts ts =>
  if 2 < ts.length ∧ .Int ∈ Ts ∧ .Real ∈ Ts then none else g Ts ts

theorem unmixed_builds {M : SmtModel} {f : Meaning} {g : Builder} (h : Builds M f g) :
    Builds M f (unmixed g) where
  eval hW ht hg := by
    unfold unmixed at hg
    split at hg
    · contradiction
    · exact h.eval hW ht hg
  sort {ts ts' t} hs hg := by
    have hl : ts.length = ts'.length := by simpa [sortsOf] using congrArg List.length hs
    unfold unmixed at hg ⊢
    rw [← hl]
    split at hg
    · contradiction
    · rename_i hc
      rw [ite_eq_right hc]
      exact h.sort hs hg

def builder (x : String) : Option Builder :=
  letI := style
  (builders.lookup x).map fun g => if x ∈ ["=", "<", "<=", ">", ">=", "-"] then unmixed g else g

theorem builder_agrees {x : String} {g : Builder} (h : builder x = some g) (M : SmtModel) :
    ∃ f, operators.lookup x = some f ∧ Builds M f g := by
  let := style
  obtain ⟨g', hg, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨f, hf, hb⟩ := LogosTheories.builder_agrees M hg
  refine ⟨f, hf, ?_⟩
  split
  · exact unmixed_builds hb
  · exact hb

instance : Dialect := { cpc style with
  builder := builder
  assertedBuilder := builder
  builder_agrees := builder_agrees
  assertedBuilder_agrees := builder_agrees }

/-- What a definite answer says about the text. -/
def Correct (text : String) : Answer → Prop
  | .unsat => UnsatisfiableText text
  | .sat => SatisfiableText text
  | .unknown => True

/-- The SMT term that Telos's theorem gives a node. -/
def termOf (n : Node) : SmtTerm := __eo_to_smt n.toEo

theorem correct_of_equal {naming text instances p sc ns u viaSat answer}
    (hp : readProblem naming text instances = some p) (hn : inputAssertions sc = .ok ns)
    (he : ns.map termOf = p.assertions)
    (hs : Telos.Frontend.solve sc u viaSat = .ok answer) : Correct text answer := by
  have holds : ∀ {M : SmtModel}, model_wf M → (TrueIn M (inputNode ns).toEo ↔
      ∀ t ∈ p.assertions, __smtx_model_eval M t = .Boolean true) := by
    intro M hM
    rw [TelosSolver.input_iff hn hM, ← he]
    simp [LogosBridge.Holds, termOf]
  cases answer with
  | unknown => trivial
  | unsat =>
    have hu := TelosSolver.input_satisfiability hn (Telos.solve_unsat_correct hs)
    refine unsatisfiableText hp fun W hW hall => ?_
    have hv := (holds hW).mpr hall
    unfold TrueIn at hv
    cases hu with
    | intro_false hf =>
      rw [hf W hW] at hv
      contradiction
  | sat =>
    have ht := TelosSolver.input_satisfiability hn (Telos.solve_sat_correct hs)
    cases ht with
    | intro_true ht =>
      obtain ⟨M, hM, hv⟩ := ht
      exact satisfiableText hp hM ((holds hM).mp hv)

/-- Telos numbers a symbol by its spelling. It keeps the bars of `|a b|`, which Noesis
removes. -/
def naming (_ : Nat) (name : String) : native_String :=
  native_uconst_id (Telos.constId (Telos.Frontend.unquote ("|" ++ name ++ "|")))

/-- Telos's script is not trusted: its assertions must be the terms that Noesis reads. The
instances come from Telos's terms, and are not trusted either. -/
def certify (text : String) (sc : Script) (u : Telos.Preprocess.UserOptions := {})
    (viaSat : Bool := false) : Except String { a : Answer // Correct text a } := do
  match hn : inputAssertions sc with
  | .error msg => throw msg
  | .ok ns =>
    let compare {instances p} (hp : readProblem naming text instances = some p) :
        Except String { a : Answer // Correct text a } :=
      if p.size > maxSize then throw "this problem is too large to compare without sharing" else
      if he : ns.map termOf = p.assertions then
        match hs : Telos.Frontend.solve sc u viaSat with
        | .error msg => throw msg
        | .ok a => return ⟨a, correct_of_equal hp hn he hs⟩
      else throw "Noesis and Telos read this problem differently"
    match hp : readProblem naming text with
    | some _ => compare hp
    | none =>
      match hp : readProblem naming text (Search.findInstances text (ns.map (·.toEo))) with
      | some _ => compare hp
      | none => throw "Noesis cannot read this problem"

private def verify (text : String) (u : Telos.Preprocess.UserOptions) (viaSat : Bool) :
    Except String { a : Answer // Correct text a } := do
  certify text (← Telos.Frontend.readScript text) u viaSat

def solve (text : String) (u : Telos.Preprocess.UserOptions := {}) (viaSat : Bool := false) :
    Except String Answer :=
  (verify text u viaSat).map Subtype.val

theorem solve_correct {text u viaSat a} (h : solve text u viaSat = .ok a) : Correct text a := by
  unfold solve at h
  cases hv : verify text u viaSat with
  | ok result => rw [hv] at h; cases h; exact result.property
  | error msg => rw [hv] at h; contradiction

theorem solve_unsat_correct {text u viaSat} (h : solve text u viaSat = .ok .unsat) :
    UnsatisfiableText text := solve_correct h

theorem solve_sat_correct {text u viaSat} (h : solve text u viaSat = .ok .sat) :
    SatisfiableText text := solve_correct h

end Noesis.TelosTheories
