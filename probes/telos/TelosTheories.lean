import Instances
import TelosFull.Main

/-!
# Telos answers about SMT-LIB text

This file covers the theories of `probes/logos/Theories.lean`, whose meaning is Logos's.

Telos's input assertions must be exactly the terms that `readProblem` reads. No CPC
signature is involved: the terms are compared after Telos's translation to SMT terms,
which its own theorem is about. `TelosAnswers.lean` has `solve`, which compares only where
the proof about Telos's parser does not cover the text.
-/

namespace Noesis.TelosTheories

open Smtm SmtEval LogosTheories
open Telos (Node TrueIn and_bool_iff and_true_iff)
open Telos.Frontend (Script inputAssertions inputAssertions_bool inputNode_bool good_true and_good)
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
  outerBuilder := builder
  assertedBuilder := builder
  builder_agrees := builder_agrees
  outerBuilder_agrees := builder_agrees
  assertedBuilder_agrees := builder_agrees }

/-- It does not matter for Telos whether an operator is below a quantifier. -/
theorem scope_builder (sc : Scope) : sc.builder = builder := ite_self _

/-- What a definite answer says about the text. -/
def Correct (text : String) : Answer → Prop
  | .unsat => UnsatisfiableText text
  | .sat => SatisfiableText text
  | .unknown => True

/-- The SMT term that Telos's theorem gives a node. -/
def termOf (n : Node) : SmtTerm := __eo_to_smt n.toEo

/-- Telos pads its input conjunction with two copies of true, even for
zero or one assertion. Its typing and conjunction lemmas cover both cases. -/
theorem input_iff {sc : Script} {ns : List Node} {M : SmtModel}
    (hn : inputAssertions sc = .ok ns) (hw : model_wf M) :
    TrueIn M (inputNode ns).toEo ↔ ∀ n ∈ ns, TrueIn M n.toEo := by
  have hb := inputNode_bool (inputAssertions_bool hn)
  have hsize : 2 ≤ (ns ++ [Node.mkTrue, Node.mkTrue]).toArray.size := by simp
  constructor
  · intro hv n hm
    exact (and_good hw hsize ⟨hb, hv⟩ n (by simp [hm])).2
  · intro hall
    have hgood : ∀ n ∈ ns ++ [Node.mkTrue, Node.mkTrue], TrueIn M n.toEo := by
      intro n hm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | rfl | rfl
      · exact hall n hm
      · exact (good_true M).2
      · exact (good_true M).2
    apply (and_true_iff _ hsize M hw ((and_bool_iff _ hsize).mp hb)).mpr
    intro i hi
    exact hgood _ (by simp)

/-- Telos's theorem is about the assertions that Noesis compares. -/
theorem input_satisfiability {sc : Script} {ns : List Node} {b : Bool}
    (hn : inputAssertions sc = .ok ns) (h : sc.satisfiability b) :
    smt_satisfiability (__eo_to_smt (inputNode ns).toEo) b := by
  obtain ⟨ns', ht, he⟩ := h
  rw [hn] at ht
  cases ht
  exact he

theorem correct_of_equal {naming text instances p sc ns u viaSat answer}
    (hp : readProblem naming text instances = some p) (hn : inputAssertions sc = .ok ns)
    (he : ns.map termOf = p.assertions)
    (hs : Telos.Frontend.solve sc u viaSat = .ok answer) : Correct text answer := by
  have holds : ∀ {M : SmtModel}, model_wf M → (TrueIn M (inputNode ns).toEo ↔
      ∀ t ∈ p.assertions, __smtx_model_eval M t = .Boolean true) := by
    intro M hM
    rw [input_iff hn hM, ← he]
    simp [TrueIn, termOf]
  cases answer with
  | unknown => trivial
  | unsat =>
    have hu := input_satisfiability hn (Telos.solve_unsat_correct hs)
    refine unsatisfiableText hp fun W hW hall => ?_
    have hv := (holds hW).mpr hall
    unfold TrueIn at hv
    cases hu with
    | intro_false hf =>
      rw [hf W hW] at hv
      contradiction
  | sat =>
    have ht := input_satisfiability hn (Telos.solve_sat_correct hs)
    cases ht with
    | intro_true ht =>
      obtain ⟨M, hM, hv⟩ := ht
      exact satisfiableText hp hM ((holds hM).mp hv)

/-- Telos numbers a symbol by its spelling. It keeps the bars of `|a b|`, which Noesis
removes. -/
def naming (_ : Nat) (name : String) : native_String :=
  native_uconst_id (Telos.constId (Telos.Frontend.unquote ("|" ++ name ++ "|")))

/-- Solve a script by comparison. The script is not trusted: its assertions must be the terms
that Noesis reads. The instances come from Telos's terms, and are not trusted either. -/
def certify (text : String) (sc : Script) (u : Telos.Preprocess.UserOptions := {})
    (viaSat : Bool := false) : Except String { a : Answer // Correct text a } := do
  -- Telos refuses a `check-sat-assuming`. This gives its message, and not that the terms differ.
  sc.checkQueries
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

end Noesis.TelosTheories
