#!/usr/bin/env bash
# Run from any working directory. Rebuild only this package when requested.
set -euo pipefail
cd "$(dirname "$0")"
direct=0
fresh=0
cache=1
for arg in "$@"; do
  case "$arg" in
    --direct) direct=1; cache=0 ;;
    --fresh) fresh=1 ;;
    --skip-cache) cache=0 ;;
    --help) printf '%s\n' 'Usage: bash verify.sh [--fresh] [--skip-cache | --direct]'; exit 0 ;;
    *) printf 'Unknown option %s\n' "$arg" >&2; exit 2 ;;
  esac
done
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export LEAN_ABORT_ON_PANIC=1
test -f lake-manifest.json
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.19.0'
version="$(lean --version)"
printf '%s\n' "$version"
case "$version" in
  *'version 4.19.0,'*) ;;
  *) printf '%s\n' 'Use Lean 4.19.0 as pinned in lean-toolchain.' >&2; exit 1 ;;
esac
lake --version
if [ "$cache" -eq 1 ]; then
  # Only fetch the Mathlib imports used by this source.
  modules=()
  while IFS= read -r name; do modules+=("$name"); done < <(
    awk '/^import Mathlib\./ {print $2}' Problem18.lean
  )
  lake exe cache get "${modules[@]}"
fi
if [ "$fresh" -eq 1 ] && [ "$direct" -eq 0 ]; then
  lake clean dujella18
fi
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|sorryAx|axiom|native_decide)([^[:alnum:]_]|$)|set_option[[:space:]]+(linter|warningAsError)' Problem18.lean; then
  printf '%s\n' 'Unexpected proof placeholder, axiom, or option in source.' >&2
  exit 1
fi
printf '%s\n' 'PASS source scan'
if [ "$direct" -eq 1 ]; then
  : "${LEAN_PATH:?Set LEAN_PATH to the built Mathlib and dependency directories for --direct}"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -DwarningAsError=true -o Problem18.olean Problem18.lean
  printf '%s\n' 'PASS compilation with warnings as errors'
  audit=(lean)
else
  lake build Problem18
  audit=(lake env lean)
fi
"${audit[@]}" -DwarningAsError=true --stdin <<'LEAN_AUDIT'
import Lean
import Problem18

/-! Inspect the environment after importing the mathematical module.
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

run_cmd auditModules #[`Problem18]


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

/-- Verify the direct contradiction independently of the earlier
construction interface, then check its use in the final theorems. -/
private def checkUniform : CommandElabM Unit := do
  let env ← getEnv
  let root := `D18.Uniform.regime_empty
  let (_, deps) := ((CollectAxioms.collect root).run env).run {}
  for name in #[`D18.Uniform.Regime.auxiliary, `Dn.Box.select,
    `D18.AuxLinear.small_kernel, `Dn.Anchor.arch, `Dn.Anchor.matrix_bound,
    `Dn.Box.vanishing, `Dn.Box.sparse_order, `D18.Uniform.Regime.hInv,
    `D18.Power.center_conjugation, `D18.Uniform.Regime.numBudget,
    `D18.Uniform.Regime.numCheap, `D18.Uniform.Regime.numRoots] do
    unless deps.visited.contains name do
      throwError "Missing direct proof dependency {name}"
  for name in #[`D18.Uniform.Construction, `D18.Uniform.exclude_construction,
    `D18.Uniform.power_of_construction, `D18.Uniform.power_bound] do
    if deps.visited.contains name then
      throwError "Unexpected dependency {name} in the direct contradiction"
  logInfo "PASS independent exclusion of the large-height regime"
  for name in #[`D18.Uniform.construction, `D18.Uniform.construction_exists,
    `D18.Uniform.power_bound, `D18.Uniform.power_bound_complex,
    `D18.Uniform.power_bound_iff, `D18.Uniform.complete_after_power] do
    let (_, top) := ((CollectAxioms.collect name).run env).run {}
    unless top.visited.contains root do
      throwError "{name} does not use {root}"
    logInfo m!"PASS {name} uses {root}"

run_cmd checkUniform


end D18Audit

#print D18.PowerBound
#print D18.Uniform.exponent
#print D18.Uniform.threshold
#check D18.Uniform.regime_empty
#check D18.Uniform.construction
#check D18.Uniform.construction_exists
#check D18.Uniform.power_bound
#check D18.Uniform.power_bound_complex
#check D18.Uniform.power_bound_iff
#check D18.Uniform.complete_after_power
#print axioms D18.Uniform.regime_empty
#print axioms D18.Uniform.construction
#print axioms D18.Uniform.power_bound
#print axioms D18.Uniform.power_bound_complex
#print axioms D18.Uniform.power_bound_iff
#print axioms D18.Uniform.complete_after_power

example {n : D18.R} (hn : n ≠ 0) :
    D18.PowerBound n (D18.Uniform.threshold n D18.Uniform.exponent) D18.Uniform.exponent :=
  D18.Uniform.power_bound hn

example {n : D18.R} (p : D18.Uniform.Regime n) :
    Nonempty (D18.Uniform.Construction p) :=
  D18.Uniform.construction_exists p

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

#check D18.Subcubic.test_iff
#check D18.Gap.cubic_gap
#check D18.Gap.descent_le_two
#check D18.Small.extension
#check D18.Four.power_of_form
#check D18.Extensions.extensionBound_of_divisors
#check D18.complete_with_estimates

#print axioms D18.conicSearch_iff
#print axioms D18.search_iff
#print axioms D18.outside_residual_iff
#print axioms D18.Gap.cubic_gap
#print axioms D18.Power.center_multiplicative_independence
#print axioms D18.Four.upper
#print axioms D18.Extensions.DivisorPair.unit_equation
#print axioms D18.Small.residual_five
#print axioms D18.Subcubic.test_iff
#print axioms D18.complete_with_estimates
-- Fast executable smoke tests. The mathematical checks above are independent.
#guard D18.Subcubic.scan 2 1 3 == false
#guard D18.Subcubic.scan 2 1 4 == true
#guard D18.Subcubic.test 1 1 == true
#guard D18.search 2 3 == false
#guard D18.search 2 4 == true
LEAN_AUDIT
printf '%s\n' 'Build completes successfully'
