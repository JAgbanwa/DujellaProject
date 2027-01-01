# Problem 1.8 in one Lean file

[Problem18.lean](Problem18.lean) contains the definitions, algorithms and
proofs. It imports only mathlib modules. The sibling files in the parent
directory belong to the earlier modular project. Build these projects
separately because they use some of the same declaration names.

**Build completes successfully** with Lean 4.19.0 and mathlib v4.19.0.
The [verification transcript](verification.txt) includes the hypotheses of
the principal theorems and a transitive axiom check.

**The unrestricted classification remains conditional.** The single source
includes the [uniform power argument](../UniformPower.md) from the
[written proof](../UniformPower.pdf) with $M=10^{1000}$ and
$T(n)=(18+2N(n))^M$. It uses the original `D18.PowerBound` definition.
The other two general estimates in the [research draft](../../Problem_1_8_Height_Algorithm.pdf)
also remain open in Lean.

## Uniform power bound

`D18.Uniform.regime_of_failure` constructs two Pell coordinates and their
balancing indices from a violation at the explicit cutoff. The later
lemmas prove the bounded integer kernel step, Taylor vanishing under its
input estimates, factor selection, finite graph lifting, the tangent
recurrence and the resultant contradiction. The counterexample for the
excluded input $n=0$ is proved by `D18.Uniform.zero_exception`.

The `build` argument to `D18.Uniform.power_of_construction` still requires
the actual coefficient table, the analytic estimates, the first determinant
and the geometric argument showing that the retained determinant survives
on the selected component. The [proof guide](../UniformPower.md) gives
a section-by-section account. No unconditional proof of `PowerBound`
for all nonzero inputs is claimed by this file.

The [saved transcript](verification.txt) was generated with
`bash verify.sh --direct` using an existing Mathlib installation in
`LEAN_PATH`. This compiles the entire source with warnings treated as
errors and runs the same transitive axiom audit as the standard mode.
Use the standard commands below for a new checkout.

## What the decision theorem says

Put $R=\mathbb Z[\sqrt{-2}]$ and $N(x+y\sqrt{-2})=x^2+2y^2$. A
$D(n)$-quadruple consists of four distinct nonzero ring elements such that
each of the six pair products plus $n$ is a square. Zero is a permitted square.
Order the four norms as $A\le B\le C\le D$ and put $F=N(n)$.

For every $n\in R$ and every integer $k\ge 1$,
`D18.Subcubic.test_iff` proves that `D18.Subcubic.test n k` returns true
exactly when a quadruple exists with

$$D^k C \le (C^3)^k.$$

This is the range $D\le C^{3-1/k}$. For example, $k=1$ gives $D\le C^2$
and $k=2$ gives $D^2\le C^5$. Even allowing all positive $k$ does not
cover $D\ge C^3$ for $C>1$.

The proof constructs witnesses for square parameters. It uses the conic
orbit to obtain a sufficiently large witness with $D\le C^2$ whenever
a conic witness exists. For every other input the cubic gap gives
$C\le (10^9 F^4)^k$ in the stated range. The last step searches a disk
of norm at most $(10^9 F^4)^{3k}$. This establishes termination. The
number of candidates can be prohibitive even for small inputs.

## What is proved about the three general estimates

All names in the table have prefix `D18.`.

| Topic | Checked result | Missing step |
| --- | --- | --- |
| Uniform power bound | `Uniform.regime_of_failure`, `Uniform.Regime.solve`, `Uniform.Regime.vanish`, `Uniform.select_auto`, `Uniform.exclude_product` and the conditional `Uniform.power_of_construction`. | Construct `Uniform.Construction p` for every `p : Uniform.Regime n`. |
| Effective descent | `Gap.cubic_gap`, `Gap.subcubic` and `Gap.descent_le_two` prove a quantitative gap and effective descent in the range above. | Effective descent for arbitrary fixed exponents, including the draft's $10^{1000}$. |
| Effective extension | `Small.extension` gives a bound for every fixed disk outside a computable finite list of parameters. `Small.three` and `Small.five` check specific small disks. `Extensions.DivisorPair.unit_equation` verifies the algebra of the unit equation with explicit denominators. | A computable height bound for its solutions in the remaining extension fields. `Extensions.extensionBound_of_divisors` takes such a bound as a hypothesis. |

For a nonsquare parameter and $C>64000000 F^4$, `Gap.cubic_gap` proves
that either the sorted quadruple belongs to the exceptional conic or

$$A^2 C^3\le 10^9 F^4 D.$$

This is a **lower** bound on $D$. To see what the upper estimate needs,
choose $s^2=ac+n$, $t^2=bc+n$, $x^2=ad+n$, $y^2=bd+n$ and $z^2=cd+n$.
Put $W=sx-ty+(b-a)z$. For $n\ne0$,
$H=\max(C,F)$ and $G=\max(1,N(W))$, `Four.upper` proves

$$D\le 16384000000000000\,H^9 G^2.$$

Every sign choice works. No general bound on $G$ solely in terms of $C$
is supplied. The file also retains `conicSearch_iff`, `search_iff`,
`outside_residual_iff` and the explicitly conditional
`complete_with_estimates`. The axiom audit checks proofs of the statements
as written. It cannot discharge their hypotheses.

## Reproduce the verification

### 1. Prepare the machine

Use Bash on Linux or macOS, or WSL 2 on Windows. The first run downloads
a pinned Lean toolchain, dependencies and the mathlib cache. Allow several
gigabytes of free disk space. The finite computations are checked by the
kernel and can take several minutes without printing a progress message.

On Ubuntu or Debian, install prerequisites if needed.

```bash
sudo apt-get update
sudo apt-get install -y git curl ca-certificates build-essential unzip zstd
```

On macOS install the command-line tools if they are missing.

```bash
xcode-select --install
```

If `elan --version` already works, continue to step 2. Otherwise download
the installer from the [elan project](https://github.com/leanprover/elan).
Inspect the file with `less` and press `q` to exit before running it.

```bash
curl -fL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o elan-init.sh
less elan-init.sh
sh elan-init.sh -y --default-toolchain none
source "$HOME/.elan/env"
elan --version
git --version
```

### 2. Open the correct project

To start in a new checkout, choose a directory in which
`Dujella-single-18` does not exist. Sparse checkout avoids unrelated
paths in the repository that have trailing spaces.

```bash
git clone --branch main --filter=blob:none --sparse https://github.com/JAgbanwa/DujellaProject.git Dujella-single-18
cd Dujella-single-18
git sparse-checkout set 'Problem 1.8/Lean formalisation/Single file'
git rev-parse HEAD
cd 'Problem 1.8/Lean formalisation/Single file'
```

If you already have the repository at this revision, change to the same
subdirectory from its root. If using a downloaded project archive, change
to the directory containing `Problem18.lean` and `verify.sh`.

```bash
pwd
ls -a
cat lean-toolchain
lean --version
lake --version
```

The pin should be `leanprover/lean4:v4.19.0`. Keep `lake-manifest.json`
and `lakefile.toml` alongside the source. Invoking Lean here lets elan
select the pinned compiler.

### 3. Rebuild and audit

```bash
bash verify.sh --fresh
```

This obtains the cache for the imported modules, cleans this package's
build products and checks the source. It runs `lake build Problem18`
with `warningAsError = true` in the Lake configuration. The final step
runs a separate audit from standard input with `-DwarningAsError=true`.
The audit prints theorem types including hypotheses. It checks every
theorem entry, rejects new safe axiom declarations and traces the dependencies
of all safe, total declarations in the module, including private helpers.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

A successful command exits with status zero and ends with
`Build completes successfully`. Review the `PASS Problem18` line and the
axiom report above it. Kernel-generated theorem entries are included in
the count. The count is not a count of independent mathematical results.

With the package sources and cache already installed, repeat offline with

```bash
bash verify.sh --fresh --skip-cache
```

To re-run just the build and audit using existing build products, omit
`--fresh`. To keep a log while preserving failures in the pipeline, use

```bash
set -o pipefail
bash verify.sh --skip-cache 2>&1 | tee local-verification.txt
```

The audit also checks the actual dependencies of
`D18.Uniform.complete_from_construction`. It must reach 17 named
declarations, including the integer kernel argument, center vanishing,
factor selection, graph lifting, tangent rows and the final resultant.
This check concerns the conditional theorem. The geometric inputs in
`Construction` remain to be proved.

### 4. Inspect the propositions directly

After building, run these commands from the same directory. The printed
types distinguish the exact subcubic decision from the conditional global
statement. The two tiny examples exercise the executable disk search.

```bash
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Problem18
#print D18.Subcubic.ExistsInRange
#check D18.Subcubic.test_iff
#print axioms D18.Subcubic.test_iff
#print D18.PowerBound
#print D18.Uniform.exponent
#print D18.Uniform.threshold
#print D18.Uniform.Construction
#check D18.Uniform.regime_of_failure
#check D18.Uniform.power_of_construction
#check D18.Uniform.complete_from_construction
#print D18.DescentBound
#print D18.ExtensionBound
#check D18.complete_with_estimates
#eval D18.search 2 3
#eval D18.search 2 4
LEAN
```

Expect `false` and `true` for the two searches. For a direct check of the
source itself, with no reuse of a compiled Problem18 module, run

```bash
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true Problem18.lean
```

### Troubleshooting

- If Lean is missing, reopen the shell or run `source "$HOME/.elan/env"`.
  Check `elan show` from this directory.
- If mathlib is missing, run the verification script without `--skip-cache`
  with a working network. Keep the pinned manifest.
- If the system runs out of memory, close other large applications and try
  `LEAN_NUM_THREADS=1 bash verify.sh --fresh --skip-cache` once the cache is ready.
- If the build or the audit fails, retain the first error, the full log,
  the commit identifier and the compiler version. An incomplete transcript
  is not evidence of a successful check.
