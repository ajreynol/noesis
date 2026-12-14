import Lean
import Noesis

/-!
Run from the repository root with `lake build Noesis` followed by
`lake env lean probes/trust/Measure.lean`.

For each group, follow the named Lean declarations through their types and
definition bodies. Stop at imports outside Noesis and at theorem proof bodies.
Count distinct source lines covered by Lean's recorded declaration ranges,
including comments and blank lines inside those ranges. A declaration without
a recorded range contributes to the declaration count only. Groups overlap.
The axiom report follows proof bodies using Lean's `#print axioms` machinery.
-/

open Lean

namespace Noesis.TrustProbe

private structure Footprint where
  declarations : Nat := 0
  withoutRange : Nat := 0
  lines : Std.HashSet Nat := {}

/-- Count each declaration and source line at most once per group. -/
private def measure (roots : Array Name) : CoreM (NameMap Footprint) := do
  let env ← getEnv
  for root in roots do
    unless (env.find? root).isSome do
      throwError "unknown declaration: {root}"
  let mut pending := roots
  let mut visited : NameSet := {}
  let mut modules : NameMap Footprint := {}
  while let some name := pending.back? do
    pending := pending.pop
    if visited.contains name then
      continue
    visited := visited.insert name
    let some idx := env.getModuleIdxFor? name | continue
    let moduleName := env.allImportedModuleNames[idx.toNat]!
    unless (`Noesis).isPrefixOf moduleName do
      continue
    let info ← getConstInfo name
    let dependencies := if info.isTheorem then info.type.getUsedConstantsAsSet
      else info.getUsedConstantsAsSet
    for dependency in dependencies do
      pending := pending.push dependency

    let previous := (modules.find? moduleName).getD {}
    let mut footprint := { previous with declarations := previous.declarations + 1 }
    match ← findDeclarationRangesCore? name with
    | none => footprint := { footprint with withoutRange := footprint.withoutRange + 1 }
    | some ranges =>
      let range := ranges.range
      let endLine := range.endPos.line + (if range.endPos.column == 0 then 0 else 1)
      let mut lines := footprint.lines
      for line in [range.pos.line:endLine] do
        lines := lines.insert line
      footprint := { footprint with lines }
    modules := modules.insert moduleName footprint
  return modules

private def report (label : String) (roots : Array Name) : CoreM Unit := do
  let modules := (← measure roots).toList
  let lines := modules.foldl (fun total (_, footprint) => total + footprint.lines.size) 0
  let declarations := modules.foldl (fun total (_, footprint) => total + footprint.declarations) 0
  let withoutRange := modules.foldl (fun total (_, footprint) => total + footprint.withoutRange) 0
  IO.println s!"{label}: {lines} source lines, {declarations} declarations ({withoutRange} without a source range)"
  let byModule := (modules.mergeSort fun a b => a.2.lines.size >= b.2.lines.size).filterMap
    fun (name, footprint) =>
      if footprint.lines.isEmpty then none else some s!"{name} {footprint.lines.size}"
  IO.println s!"  {String.intercalate ", " byModule}"

set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM do
  let grammar := #[``Lexer.Reads]
  let smt := #[``SmtLib.Unsatisfiable]
  let smtSignature := #[``SmtLib.Structure.ofSignature]
  let signature := #[``Eunoia.elabSignature]
  let model := #[``Model.RefutedTerms]
  let proof := #[``Proof.RefutedText]
  let specification := grammar ++ smt ++ smtSignature ++ signature ++ proof
  let ethos := #[``Eunoia.Scope.builtin]
  IO.println "Specifications (overlapping source footprints)"
  report "Lexical grammar" grammar
  report "SMT-LIB unsatisfiability (A), over any structure" smt
  report "SMT-LIB structure of a signature (A)" smtSignature
  report "SMT-LIB unsatisfiability over a signature (A)" (smt ++ smtSignature)
  report "Eunoia typing and evaluation (C)" #[``Eunoia.Scope.typeOf, ``Eunoia.Scope.eval]
  report "Eunoia term elaboration (C)" #[``Eunoia.readTerm]
  report "Eunoia signature elaboration (C)" signature
  report "Refuted terms in a model of a signature" model
  report "Proof refutation over an elaborated signature (B)" proof
  report "Combined generic specification" specification
  report "Ethos initial scope" ethos
  report "Combined specification with Ethos" (specification ++ ethos)

  IO.println "\nReader and model dependencies (overlapping source footprints)"
  report "Executable lexer and bracket matcher" #[``Lexer.readChars]
  report "SMT-LIB reader into signature terms" #[``Problem.readProblem]
  report "SMT-LIB/signature model-link interface" #[``Problem.Link]
  report "Standalone proof text reader" #[``Proof.readText]
  report "Typed cvc5 reader and CPC lowering" #[``Cvc5.readText, ``Cvc5.lowerScript]

  IO.println "\nLean axioms used by reader and refutation theorems"
  for theoremName in #[``Lexer.readChars_iff, ``Problem.readProblem_agrees,
      ``Proof.readText_iff, ``Proof.refutedText_iff,
      ``Problem.unsatisfiable_of_refuted_assumptions, ``Cvc5.lowerReadExpr_sound] do
    let axioms := (← collectAxioms theoremName).toList.map toString
    let summary := if axioms.isEmpty then "none" else String.intercalate ", " axioms
    IO.println s!"{theoremName}: {summary}"

end Noesis.TrustProbe
