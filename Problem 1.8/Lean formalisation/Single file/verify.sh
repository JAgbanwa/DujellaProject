#!/usr/bin/env bash
# Run from any working directory. Rebuild only this package when requested.
set -euo pipefail
cd "$(dirname "$0")"
fresh=0
cache=1
for arg in "$@"; do
  case "$arg" in
    --fresh) fresh=1 ;;
    --skip-cache) cache=0 ;;
    --help) printf '%s\n' 'Usage: bash verify.sh [--fresh] [--skip-cache]'; exit 0 ;;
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
  lake exe cache get Mathlib.Tactic.Ring Mathlib.Tactic.Linarith \
    Mathlib.Tactic.NormNum Mathlib.Tactic.LinearCombination \
    Mathlib.Tactic.FieldSimp Mathlib.Tactic.FinCases Mathlib.Data.Int.ModEq Mathlib.Data.Nat.Sqrt
fi
if [ "$fresh" -eq 1 ]; then
  lake clean dujella18
fi
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|sorryAx|axiom|native_decide)([^[:alnum:]_]|$)|set_option[[:space:]]+(linter|warningAsError)' Problem18.lean; then
  printf '%s\n' 'Unexpected proof placeholder, axiom, or option in source.' >&2
  exit 1
fi
printf '%s\n' 'PASS source scan'
lake build Problem18
lake env lean -DwarningAsError=true --stdin <<'LEAN_AUDIT'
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

end D18Audit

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
