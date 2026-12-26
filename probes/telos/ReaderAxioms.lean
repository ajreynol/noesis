import TelosScript

/-! Which axioms the theorems about Telos's reader use. -/

open Noesis

run_cmd Lean.Elab.Command.liftCoreM do
  for thm in #[``TelosLexer.readSexps_ok, ``TelosTerms.yields_term, ``TelosInputs.reads_inputs,
      ``TelosScript.prepare_ok, ``TelosScript.readScript_terms] do
    let axioms ← Lean.collectAxioms thm
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on unexpected axiom {ax}"
    IO.println s!"{thm} axioms: {axioms}"
