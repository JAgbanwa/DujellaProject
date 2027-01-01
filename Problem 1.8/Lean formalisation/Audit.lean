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
  `D18.CollisionCheck, `D18.Bounds, `D18.Classification, `D18
]

end D18Audit

#print axioms D18.eight_unbounded
#print axioms D18.conicSearch_iff
#print axioms D18.outside_residual_iff
#print axioms D18.global_iff
#print axioms D18.complete_with_estimates
