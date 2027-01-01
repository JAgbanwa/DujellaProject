import Lean
import D18

/-! Inspect the environment after importing all mathematical modules.
Check dependencies transitively, including those of private helper theorems. -/

namespace D18Audit
open Lean Elab Command

private def permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def auditModules (mods : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut total := 0
  let mut collected : CollectAxioms.State := {}
  for mod in mods do
    let some idx := env.getModuleIdx? mod
      | throwError "Module missing from the import graph: {mod}"
    let mut count := 0
    for ci in env.header.moduleData[idx.toNat]!.constants do
      if let .thmInfo _ := ci then
        count := count + 1
        if ci.isUnsafe || ci.isPartial then
          throwError "Unexpected theorem status: {ci.name}"
      -- The compiler registers unsafe runtime specializations as axioms.
      -- These cannot justify proofs. Inspect every safe declaration and
      -- follow *all* its dependencies, including private declarations.
      unless ci.isUnsafe || ci.isPartial do
        if let .axiomInfo _ := ci then
          throwError "Unexpected axiom declaration: {ci.name}"
        let (_, updated) := ((CollectAxioms.collect ci.name).run env).run collected
        for ax in updated.axioms do
          unless permitted.contains ax do
            throwError "Unapproved axiom {ax} in the dependencies of {ci.name}"
        collected := updated
    total := total + count
    logInfo m!"PASS {mod} ({count} theorem entries)"
  logInfo m!"PASS {mods.size} modules, {total} theorem entries. Axioms: {collected.axioms}"

run_cmd auditModules #[
  `D18.Basic, `D18.Domain, `D18.Pell, `D18.Squares, `D18.Search,
  `D18.Obstructions, `D18.Divisors, `D18.Conic, `D18.Degenerate,
  `D18.Reduction, `D18.Orbit, `D18.ConicSearch, `D18.Recovery,
  `D18.Table, `D18.Cover, `D18.Regular, `D18.Candidates, `D18.Fallback,
  `D18.CollisionCheck, `D18.Bounds, `D18.Classification,
  `D18.UniformPower, `D18.AuxLinear, `D18.Graph, `D18.Select,
  `D18.Regime, `D18.ReductionPower, `D18.GraphRows, `D18.PowerArgument, `D18
]


/-- Check the actual dependency graph of the specialised classifier.
A standalone lemma elsewhere in the project cannot pass this test. -/
private def checkPowerPath : CommandElabM Unit := do
  let env ← getEnv
  let root := `D18.Uniform.complete_from_construction
  let (_, deps) := ((CollectAxioms.collect root).run env).run {}
  let expected := #[
    `D18.complete_with_estimates, `D18.Uniform.power_of_construction,
    `D18.Uniform.regime_of_failure, `D18.Uniform.center_exists, `D18.Uniform.scales,
    `D18.Uniform.Regime.solve, `D18.AuxLinear.small_kernel,
    `D18.Uniform.Regime.vanish, `D18.Translate.center_vanish,
    `D18.Uniform.exclude_product, `D18.Uniform.select_auto,
    `D18.LocalMultiplicity.selected_factor, `D18.LocalMultiplicity.graph_lift,
    `D18.Uniform.Restriction.on_graph, `D18.Uniform.Jet.row_vanishing,
    `D18.Uniform.last_resultant, `D18.LocalMultiplicity.graph_exclusion]
  for decl in expected do
    unless deps.visited.contains decl do
      throwError "Missing dependency of {root} in the power argument: {decl}"
  logInfo m!"PASS {root} uses all {expected.size} required declarations in the power argument"

run_cmd checkPowerPath


end D18Audit

#print axioms D18.eight_unbounded
#print axioms D18.conicSearch_iff
#print axioms D18.outside_residual_iff
#print axioms D18.global_iff
#print axioms D18.complete_with_estimates

#print D18.PowerBound
#print D18.Uniform.exponent
#print D18.Uniform.threshold
#check D18.Uniform.regime_of_failure
#check D18.Uniform.power_of_construction
#check D18.Uniform.complete_from_construction
#print axioms D18.Uniform.zero_exception
#print axioms D18.Uniform.regime_of_failure
#print axioms D18.AuxLinear.auxiliary_from_majorant
#print axioms D18.Uniform.Regime.solve
#print axioms D18.Uniform.Regime.vanish
#print axioms D18.Width.monomial_bound
#print axioms D18.Uniform.select_auto
#print axioms D18.LocalMultiplicity.selected_graph
#print axioms D18.Uniform.Jet.row_vanishing
#print axioms D18.Uniform.exclude_product
#print axioms D18.Uniform.power_of_construction
#print axioms D18.Uniform.complete_from_construction
