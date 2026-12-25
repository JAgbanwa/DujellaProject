import Lean

/-! Inspect the declarations in one compiled proof, in its own Lean environment. -/
namespace ProofAudit
open Lean Elab Command

def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def checkAxioms (target : Name) (axioms : Array Name) : CommandElabM Unit := do
  for ax in axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax} in {target}"

/-- Check every local theorem and definition in the selected module. Check
    individually that the main result really depends on the specified steps. -/
def verify (source target : Name) (steps extra : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? source
    | throwError "Missing proof module {source}"
  for name in #[target] ++ steps ++ extra do
    let some (.thmInfo _) := env.toKernelEnv.find? name
      | throwError "Missing theorem {name}"
    unless env.getModuleIdxFor? name == some idx do
      throwError "Expected {name} in {source}"
  let (_, main) := ((CollectAxioms.collect target).run env).run {}
  checkAxioms target main.axioms
  for name in steps do
    unless main.visited.contains name do
      throwError "{target} no longer uses {name}"
  let mut state := main
  let mut count := 0
  for ci in env.header.moduleData[idx.toNat]!.constants do
    if let .thmInfo _ := ci then
      if ci.isUnsafe || ci.isPartial then
        throwError "Unexpected non-kernel theorem {ci.name}"
      count := count + 1
    -- Compiler-generated unsafe runtime specializations cannot prove theorems.
    -- The traversal from each safe declaration still checks all its dependencies.
    unless ci.isUnsafe || ci.isPartial do
      if let .axiomInfo _ := ci then
        throwError "Axiom declared in {source}: {ci.name}"
      let (_, next) := ((CollectAxioms.collect ci.name).run env).run state
      if next.axioms.size != state.axioms.size then
        checkAxioms ci.name next.axioms
      state := next
  logInfo m!"PASS {source} ({count} theorem entries). {target} uses {main.axioms}."

end ProofAudit
