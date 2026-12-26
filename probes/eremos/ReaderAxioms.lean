import EremosCommands

/-! Which axioms the theorems about Eremos's reader use. -/

open Noesis

run_cmd Lean.Elab.Command.liftCoreM do
  for thm in #[``EremosNodes.mk_ok, ``EremosNodes.problem_terms, ``EremosSorts.readSort_ok,
      ``EremosNodes.reads_same, ``EremosNodes.assertion_same,
      ``EremosCommands.readProblem?_terms] do
    let axioms ← Lean.collectAxioms thm
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on unexpected axiom {ax}"
    IO.println s!"{thm} axioms: {axioms}"
