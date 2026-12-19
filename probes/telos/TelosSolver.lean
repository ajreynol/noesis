import LogosBridge
import TelosFull.Main

/-!
# Telos answers about SMT-LIB text

Telos checks its parsed assertions. Compare exactly those assertions, before
preprocessing, with an independent reading of the problem. The parser can
return any script. Both definite answers require a successful comparison.
-/

namespace Noesis.TelosSolver

open Smtm SmtEval LogosBridge
open Telos (Node TrueIn and_bool_iff and_true_iff)
open Telos.Frontend (Script inputAssertions inputAssertions_bool inputNode_bool good_true and_good)
open Telos.Preprocess (inputNode)
open Telos.Solver (Answer)

/-- Telos pads its input conjunction with two copies of true, even for
zero or one assertion. Its typing and conjunction lemmas cover both cases. -/
private theorem input_iff {sc : Script} {ns : List Node} {M : SmtModel}
    (hn : inputAssertions sc = .ok ns) (hw : model_wf M) :
    TrueIn M (inputNode ns).toEo ↔ Holds M (ns.map Node.toEo) := by
  have hb := inputNode_bool (inputAssertions_bool hn)
  have hsize : 2 ≤ (ns ++ [Node.mkTrue, Node.mkTrue]).toArray.size := by simp
  constructor
  · intro hv e he
    obtain ⟨n, hm, rfl⟩ := List.mem_map.mp he
    exact (and_good hw hsize ⟨hb, hv⟩ n (by simp [hm])).2
  · intro hall
    have hgood : ∀ n ∈ ns ++ [Node.mkTrue, Node.mkTrue], TrueIn M n.toEo := by
      intro n hm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | rfl | rfl
      · exact hall _ (List.mem_map_of_mem hm)
      · exact (good_true M).2
      · exact (good_true M).2
    apply (and_true_iff _ hsize M hw ((and_bool_iff _ hsize).mp hb)).mpr
    intro i hi
    exact hgood _ (by simp)

/-- Use the same list for Telos's theorem and Noesis's comparison. -/
private theorem input_satisfiability {sc : Script} {ns : List Node} {b : Bool}
    (hn : inputAssertions sc = .ok ns) (h : sc.satisfiability b) :
    smt_satisfiability (__eo_to_smt (inputNode ns).toEo) b := by
  obtain ⟨ns', ht, he⟩ := h
  rw [hn] at ht
  cases ht
  exact he

/-- A definite answer has a meaning in the source language. -/
def Correct (text : String) : Answer → Prop
  | .unsat => SmtLib.UnsatisfiableText SmtLib.BoolInt.smt text
  | .sat => SmtLib.SatisfiableText SmtLib.BoolInt.smt text
  | .unknown => True

theorem correct_of_agreement {sig q ds text p sc ns u viaSat answer}
    (hr : Cvc5.Reference.readText text = some p) (hl : Cvc5.lowerScript sig p = some q)
    (hh : headsOk sig q) (hd : Declarations.valid ds) (hc : q.consts = ds.constants)
    (hn : inputAssertions sc = .ok ns)
    (ha : List.Forall₂ (fun t e => Agrees sig ds [] t (__eo_to_smt e))
      q.formulas (ns.map Node.toEo))
    (hs : Telos.Frontend.solve sc u viaSat = .ok answer) : Correct text answer := by
  cases answer with
  | unknown => trivial
  | unsat =>
    have he := input_satisfiability hn (Telos.solve_unsat_correct hs)
    obtain ⟨M, hM⟩ := exists_total_typed_model
    refine Cvc5.Reference.unsatisfiableText_of_refuted (embedding hh M) hr hl
      (refutedTerms_of_agreement hd hc ha ?_ M hM)
    intro W hw hall
    have hv := (input_iff hn hw).mpr hall
    unfold TrueIn at hv
    cases he with
    | intro_false hf =>
      rw [hf W hw] at hv
      contradiction
  | sat =>
    have he := input_satisfiability hn (Telos.solve_sat_correct hs)
    cases he with
    | intro_true ht =>
      obtain ⟨M, hM, hv⟩ := ht
      exact satisfiableText_of_agreement hr hl hh hd hc ha hM ((input_iff hn hM).mp hv)

/-- Noesis removes the bars from all names. Telos keeps them when a
symbol contains spaces or otherwise needs quoting. -/
private def constantId (name : String) : Nat :=
  Telos.constId (Telos.Frontend.unquote ("|" ++ name ++ "|"))

/-- The script is untrusted, including its declaration table. Recompute
constant IDs from source names and compare their uses in every assertion. -/
def certify (sig : Eunoia.Scope) (text : String) (sc : Script)
    (u : Telos.Preprocess.UserOptions := {}) (viaSat : Bool := false) :
    Except String { a : Answer // Correct text a } := do
  match hr : Cvc5.Reference.readText text with
  | none => throw "unsupported or malformed Boolean/integer problem"
  | some p =>
    match hl : Cvc5.lowerScript sig p with
    | none => throw "could not lower the problem assertions to CPC"
    | some q => do
      let some decls := allocate (fun _ => constantId) 1 q.consts
        | throw "unsupported declaration"
      let ⟨ds, hd, hc⟩ := decls
      if hh : headsOk sig q then
        match hn : inputAssertions sc with
        | .error msg => throw msg
        | .ok ns => do
          let some ⟨ha⟩ := checkFormulas sig ds q.formulas (ns.map Node.toEo)
            | throw "unsupported assertion or disagreement with the Telos input"
          match hs : Telos.Frontend.solve sc u viaSat with
          | .error msg => throw msg
          | .ok a => return ⟨a, correct_of_agreement hr hl hh hd hc hn ha hs⟩
      else throw "declared symbols conflict with Boolean/integer operators"

private def verify (sig : Eunoia.Scope) (text : String) (u : Telos.Preprocess.UserOptions)
    (viaSat : Bool) : Except String { a : Answer // Correct text a } := do
  let sc ← Telos.Frontend.readScript text
  certify sig text sc u viaSat

def solve (sig : Eunoia.Scope) (text : String)
    (u : Telos.Preprocess.UserOptions := {}) (viaSat : Bool := false) : Except String Answer :=
  (verify sig text u viaSat).map Subtype.val

theorem solve_correct {sig text u viaSat a} (h : solve sig text u viaSat = .ok a) :
    Correct text a := by
  unfold solve at h
  cases hv : verify sig text u viaSat with
  | ok result => rw [hv] at h; cases h; exact result.property
  | error msg => rw [hv] at h; contradiction

theorem solve_unsat_correct {sig text u viaSat} (h : solve sig text u viaSat = .ok .unsat) :
    SmtLib.UnsatisfiableText SmtLib.BoolInt.smt text :=
  solve_correct h

theorem solve_sat_correct {sig text u viaSat} (h : solve sig text u viaSat = .ok .sat) :
    SmtLib.SatisfiableText SmtLib.BoolInt.smt text :=
  solve_correct h

private theorem inputAssertions_read {sc : Script} {ns : List Node}
    (h : inputAssertions sc = .ok ns) :
    ∀ a ∈ sc.assertions, ∃ n, a.node = .ok n := by
  intro a ha
  cases he : a.node with
  | ok n => exact ⟨n, rfl⟩
  | error e =>
    obtain ⟨xs, ys, hx⟩ := List.append_of_mem ha
    unfold inputAssertions at h
    simp only [hx, List.mapM_append, List.mapM_cons, he, bind_assoc] at h
    simp only [bind, Except.bind] at h
    split at h <;> contradiction

/-- Telos can record a capture error on an assertion and continue reading
the script. Every answer, including unknown, requires all assertions to parse. -/
theorem solve_assertions_ok {sig text u viaSat a} (h : solve sig text u viaSat = .ok a) :
    ∃ sc, Telos.Frontend.readScript text = .ok sc ∧
      ∀ assertion ∈ sc.assertions, ∃ n, assertion.node = .ok n := by
  unfold solve verify at h
  cases hr : Telos.Frontend.readScript text with
  | error msg => rw [hr] at h; contradiction
  | ok sc =>
    refine ⟨sc, rfl, ?_⟩
    cases hn : inputAssertions sc with
    | ok ns => exact inputAssertions_read hn
    | error msg =>
      rw [hr] at h
      change (certify sig text sc u viaSat).map Subtype.val = .ok a at h
      unfold certify at h
      repeat' first | contradiction | split at h
      grind only

end Noesis.TelosSolver
