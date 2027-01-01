# Problem 1.8 · Lean formalisation

## Complete single-file proof

The [single-file guide](Single%20file/README.md) gives the build instructions
for [Problem18.lean](Single%20file/Problem18.lean). Its theorems
`D18.decideQuad_iff` and `D18.decideQuad_false` prove a terminating yes-or-no
algorithm for every $n\in\mathbb Z[\sqrt{-2}]$. The search bound on
residual inputs is too large for practical evaluation. The result is a
decision algorithm without an explicit table of answers for those inputs.

**Effective extension bound.** For every nonzero $n$ and every norm cutoff
$C$ on the first three members, `D18.Extensions.effective_extension` bounds
the norm of every fourth member of a sorted quadruple. The proof derives
a logarithmic separation estimate directly. `D18.Extensions.effective_units`
gives a common denominator and two-sided bounds for the associated unit
terms and their inverses. At zero, a fixed triple has arbitrarily large
extensions. See the [extension proof guide](Single%20file/README.md#effective-extension-bound).

**Uniform power bound.** [Read the written proof](UniformPower.pdf),
[inspect the LaTeX](UniformPower.tex), or [compare the proof with Lean](UniformPower.md).
The [single-file project](Single%20file/README.md) proves
`D18.Uniform.power_bound` for all $n\ne0$ with $M=10^{1000}$ and
$T(n)=(18+2N(n))^M$. See the [single-file audit](Single%20file/verification.txt).
The earlier modular [PowerArgument.lean](D18/PowerArgument.lean)
retains its conditional theorem and [separate audit](verification.txt).

**Effective varying-triple descent.** The [self-contained Lean project](Single%20file/README.md)
proves effective varying-triple descent for every natural exponent.
`D18.Descent.termination` proves that the original feasibility search stops.
`D18.Descent.effective_descent` gives a computable cutoff and
`D18.Uniform.third_bound` combines it with the uniform power theorem.
Its [one Lean source file](Single%20file/Problem18.lean) and
[verification transcript](Single%20file/verification.txt) are separate from
the modular build below. Both include the power argument.

## Earlier modular project

**Build completes successfully** with Lean 4.19.0 and mathlib v4.19.0.
The [verification transcript](verification.txt) records the Linux build
and the axiom audit. The build treats Lean warnings in this project as errors.

**Proof status in this modular project.** The modular files include the
classification outside the residual set and the exceptional-conic decision.
The modular `D18.complete_with_estimates` takes three height estimates.
The [single-file project](Single%20file/README.md) supplies all three and
proves `D18.complete`. Its extension proof is independent of the general
unit-equation theorem cited in the [research draft](../Problem_1_8_Height_Algorithm.pdf).
The commands below are for the earlier modular build only.

[Quick start](#quick-start) · [Manual verification](#manual-verification) ·
[Check the statements](#check-the-statements) · [Scope](#scope-of-the-proofs) ·
[Troubleshooting](#troubleshooting)

## Quick start

These instructions use Bash on Linux or macOS. On Windows, use a Linux
distribution in WSL 2 and work inside its home directory. Some older paths
elsewhere in this repository have trailing spaces. A sparse checkout avoids
those paths. Keep the quotes around paths containing spaces.

### 1. Prepare the tools

You need Git, Bash, the Lean toolchain manager **elan**, and an internet
connection for the initial toolchain, dependencies and precompiled mathlib
cache. No Python installation is needed for the Lean checks. Reserve several
gigabytes of free disk space. Two Lean worker threads are used by default.

Open Terminal. On Ubuntu or Debian, install the standard build tools if needed.

```bash
sudo apt-get update
sudo apt-get install -y git curl ca-certificates build-essential unzip zstd
```

On macOS, install the command-line tools if Git is missing. Wait for the
installer to finish before proceeding.

```bash
xcode-select --install
```

If you already use elan, run `elan --version` and skip the installation
below. Otherwise use the [elan project](https://github.com/leanprover/elan)
installer. The commands below save the script first so you can inspect it
before running it.

```bash
curl -fL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o elan-init.sh
less elan-init.sh
sh elan-init.sh -y --default-toolchain none
source "$HOME/.elan/env"
elan --version
git --version
```

Press `q` to leave `less`. If you open a new shell and elan is missing,
run `source "$HOME/.elan/env"` again.

### 2. Obtain just Problem 1.8

For a fresh checkout, start in a directory where the new directory
`DujellaProject-18` does not already exist. These commands do not change
any existing clone.

```bash
git clone --branch main --filter=blob:none --sparse https://github.com/JAgbanwa/DujellaProject.git DujellaProject-18
cd DujellaProject-18
git sparse-checkout set 'Problem 1.8'
git rev-parse HEAD
cd 'Problem 1.8/Lean formalisation'
```

If you already have this revision checked out, start at its repository
root and run only `cd 'Problem 1.8/Lean formalisation'`. All subsequent
commands assume that directory. Check it before proceeding.

```bash
pwd
ls -a
cat lean-toolchain
```

You should see `D18.lean`, the `D18` directory, `Audit.lean`, `Examples.lean`,
`lakefile.toml`, `lake-manifest.json`, `lean-toolchain` and `verify.sh`.
The toolchain file must read `leanprover/lean4:v4.19.0`.

### 3. Install the pinned toolchain and verify

```bash
elan toolchain install leanprover/lean4:v4.19.0
lean --version
lake --version
bash verify.sh --fresh
```

The first two version checks should identify Lean 4.19.0. The script
prepares the mathlib cache, clears just this package's previous build
products, builds the larger finite checks separately, runs the default
Lake build, and rechecks the audit from source. The initial download may
take several minutes. Retain the checked-in dependency lock. Running
`lake update` can change the dependencies you are trying to reproduce.

Successful output contains these lines, with possible differences in
the order of axioms and Lake progress counters.

```text
PASS 30 modules, 1393 theorem entries. Axioms: [propext, Quot.sound, Classical.choice]
Build completed successfully.
Build completes successfully
```

The last line is printed by the script only after all commands return zero.
The count includes private and automatically generated theorem entries.
The [saved transcript](verification.txt) records a fresh compilation of
each module with `lean -DwarningAsError=true` against preinstalled Mathlib
and dependency objects, followed by the same audit. This run used the
direct compiler. The Lake commands above are for a fresh checkout.

### 4. Repeat or save the log

For a repeat verification with the dependencies and compiled mathlib
cache already installed, you can skip the download. To record a new
log without overwriting the checked-in one, run the following in Bash.

```bash
set -o pipefail
bash verify.sh --fresh --skip-cache 2>&1 | tee "$HOME/dujella18-verification.log"
echo "Exit status $?"
```

An exit status of zero is required. With `pipefail`, a failed build is
reported even if `tee` wrote the log successfully. For an incremental
recheck, use `bash verify.sh --skip-cache`.

## Manual verification

These are the individual steps performed by the script. Run them in the
Lean subfolder. Use this sequence if you want to examine a failure one
step at a time. Stop if any command fails.

```bash
export LEAN_NUM_THREADS=2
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
lake clean dujella18
lake build D18.Cover
lake build D18.CollisionCheck
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The `lake clean dujella18` command removes only local build products for
the package. You can omit it for an incremental build. The pinned mathlib
commit is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. To inspect the resolved
revision, run `git -C .lake/packages/mathlib rev-parse HEAD`.

[Audit.lean](Audit.lean) checks that the 30 expected mathematical modules
are present. It traverses dependencies of their safe declarations, rejects
unexpected axioms, and reports the axioms used by the main theorems.
Compiler-generated unsafe runtime specialisations are excluded as starting
points. The permitted axioms are `propext`, `Classical.choice` and
`Quot.sound`. The finite certificates use kernel reduction. There are no
admitted proof steps or extra mathematical axioms in these modules.

The audit also checks the actual dependencies of
`D18.Uniform.complete_from_construction`. It must reach 17 named
declarations, including the integer kernel argument, center vanishing,
factor selection, graph lifting, tangent rows and the final resultant.
This check concerns the conditional modular theorem. The single-file
audit separately checks the independent contradiction used to supply
`Construction` for every possible input.

## Check the statements

Axiom reports alone do not describe a theorem's hypotheses. To print
the exact Lean types after building, use the following command.

```bash
lake env lean --stdin <<'LEAN'
import D18
open D18
#print Quad
#print ResidualInput
#check outside_residual_iff
#check global_iff
#check exists_quad_iff_generate
#check eight_unbounded
#check conicSearch_iff
#check HasConic.unbounded
#check search_iff
#check classify_unknown_iff
#print PowerBound
#print Uniform.exponent
#print Uniform.threshold
#check Uniform.regime_of_failure
#check Uniform.power_of_construction
#check Uniform.complete_from_construction
#print DescentBound
#print ExtensionBound
#check complete_with_estimates
#print axioms D18.complete_with_estimates
LEAN
```

Read the `build` argument of `Uniform.power_of_construction` and the
`bounds` argument of `complete_with_estimates` carefully. It packages
three propositions in the modular project. The single file proves all three in the required ranges.
Lean checks the deduction from those propositions. Axiom inspection
does not remove the hypotheses in a theorem's type.

## Run the examples

```bash
lake env lean -DwarningAsError=true Examples.lean
```

Compare the results with [examples.txt](examples.txt).
The coordinate pair `⟨A,B⟩` represents $A+B\sqrt{-2}$. The Lean bound
is a **norm** cutoff $N$, so the modulus radius is $\sqrt N$. To compare
with a radius $r$ in the Python script, pass $N=r^2$ to Lean.

| Expression | Result | Meaning |
| --- | --- | --- |
| `search 2 3` | `false` | No witness at parameter 2 with all four norms at most 3. |
| `search 2 4` | `true` | A witness exists within norm 4. |
| `classify ⟨1,1⟩ 4` | `some false` | A local obstruction proves global nonexistence. |
| `classify 2 4` | `some true` | A quadruple exists. |
| `classify (-1) 4` | `none` | The bounded search was inconclusive for global existence. |
| `squareB (⟨3,1⟩ * ⟨0,-2⟩ + ⟨5,6⟩)` | `true` | One pair in the explicit residual example passes the square test. |
| `conicSearch ⟨44,12⟩` | `false` | The exceptional family is excluded at this parameter. |
| `(generate 2 3 11).contains 1` | `true` | The fixed three-root generator returns parameter 1. |

The examples illustrate the algorithms. The kernel-checked theorems
`small_disk_empty`, `next_disk_nonempty`, `first_example` and
`residual_example` in [D18.lean](D18.lean) are separate proofs.

## Scope of the proofs

Write $n=A+B\sqrt{-2}$. The local conditions require $B$ even and exclude
$(A,B)\equiv(0,2)\pmod 4$. Outside the set below, Lean proves that these
conditions are necessary and sufficient.

| Residual inputs | Real coefficient | Coefficient of $\sqrt{-2}$ |
| --- | --- | --- |
| I | $5\pmod{24}$ | $6\pmod{12}$ |
| II | $2\pmod{24}$ | $6\pmod{12}$ |
| III | $44\pmod{48}$ | $12\pmod{24}$ |

The residual set also includes $-1,-3,6,1+2\sqrt{-2},1-2\sqrt{-2}$.
Membership in this set does not imply nonexistence. For example,
`D18.residual_example` gives a witness for $5+6\sqrt{-2}$.

| File or group | What Lean verifies |
| --- | --- |
| [Basic](D18/Basic.lean), [Domain](D18/Domain.lean) | Ring arithmetic, the norm, cancellation, and the six square conditions. |
| [Obstructions](D18/Obstructions.lean) | Local necessity, differences of squares, modular lifts, and the conic exclusion for the entire residual set. |
| [Table](D18/Table.lean), [Cover](D18/Cover.lean) | Coverage of the eligible residue classes modulo 48 and lifting to arbitrary inputs. |
| [Regular](D18/Regular.lean), [Candidates](D18/Candidates.lean), [CollisionCheck](D18/CollisionCheck.lean), [Fallback](D18/Fallback.lean) | Construction from two regular triples, all possible collisions, and verified replacement witnesses. |
| [Squares](D18/Squares.lean), [Pell](D18/Pell.lean) | Arbitrarily large witnesses for square parameters and for the nonsquare 8. |
| [Conic](D18/Conic.lean), [Reduction](D18/Reduction.lean), [Degenerate](D18/Degenerate.lean), [Orbit](D18/Orbit.lean), [ConicSearch](D18/ConicSearch.lean) | A finite decision for the conic family, including integrality, nondegeneracy and unboundedness. |
| [Search](D18/Search.lean), [Divisors](D18/Divisors.lean) | Exact square recognition, bounded graph search, and the three-root divisor parametrization. |
| [Recovery](D18/Recovery.lean) | Algebraic recovery of the fourth entry and the gap identities. |
| [Bounds](D18/Bounds.lean), [Classification](D18/Classification.lean) | Ordering, assembly of the bounds, unconditional classification off the residual set and the precise conditional conclusion on it. |

The [uniform power guide](UniformPower.md) lists the eight additional
modules from `D18.UniformPower` through `D18.PowerArgument`. It also
shows which hypotheses remain in the Lean translation of the paper.

The integral orbit proof uses a direct invariant for each step. For a
fixed nonzero pivot $a$ and $n=4m$, the three divisibilities needed for
integrality persist under both inverse matrices. The energy
$N(x)+N(y)+N(x+y)$ decreases to a bounded representative in one direction.
Increasing energy eventually avoids all zero or repeated entries. This
gives a finite test for the exceptional family without computing a period.

The modular parametrization `global_iff` allows three unbounded roots on
residual inputs. The [single-file proof](Single%20file/README.md) uses a
finite disk instead. Its [verification transcript](Single%20file/verification.txt)
includes the unrestricted decision theorem and axiom checks.

## Troubleshooting

- If Lean or Lake is missing, reopen Terminal or source `$HOME/.elan/env`.
  Run `elan show` from the directory containing `lean-toolchain`.
- If a path fails, check `pwd` and keep the exact case, spaces and British
  spelling of `Lean formalisation`. This is a separate project from Problem 1.7(d).
- For a missing mathlib module or a ProofWidgets release error, retry the
  full cache command from the manual instructions with a working network,
  then run `bash verify.sh --fresh --skip-cache`. Keep the dependency lock.
- If a process is killed for memory pressure, close other memory-intensive
  jobs and use `LEAN_NUM_THREADS=1 bash verify.sh --fresh --skip-cache`
  once the cache is ready.
- If the build reports an unexpected axiom, a failed proof, or a missing
  module, keep the full log and the output of `git rev-parse HEAD`,
  `lean --version` and `lake --version`. Treat the verification as failed
  until the error is resolved.
