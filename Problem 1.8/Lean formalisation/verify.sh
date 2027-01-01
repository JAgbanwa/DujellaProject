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
    Mathlib.Tactic.FieldSimp Mathlib.Tactic.FinCases Mathlib.Data.Int.ModEq Mathlib.Data.Nat.Sqrt \
    Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Data.Nat.Choose.Sum \
    Mathlib.Algebra.Polynomial.Roots Mathlib.Algebra.Order.Ring.Abs \
    Mathlib.LinearAlgebra.LinearIndependent.Defs Mathlib.LinearAlgebra.Matrix.Adjugate \
    Mathlib.Data.Complex.Basic Mathlib.Analysis.Complex.Basic Mathlib.Algebra.Polynomial.Div \
    Mathlib.Algebra.Polynomial.Derivative Mathlib.Algebra.Polynomial.BigOperators \
    Mathlib.LinearAlgebra.Matrix.ToLinearEquiv Mathlib.LinearAlgebra.Matrix.Block \
    Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.Order.BigOperators.Ring.Finset \
    Mathlib.Tactic.Positivity Mathlib.Data.Fintype.Pigeonhole
fi
if [ "$fresh" -eq 1 ]; then
  lake clean dujella18
fi
# Build the larger finite checks separately to keep the peak memory down.
lake build D18.Cover
lake build D18.CollisionCheck
lake build
# Re-run the audit from source even when Lake has reused a previous build.
lake env lean -DwarningAsError=true Audit.lean
printf '%s\n' 'Build completes successfully'
