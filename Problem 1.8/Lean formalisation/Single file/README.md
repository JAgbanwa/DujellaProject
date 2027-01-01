# Problem 1.8 in one Lean file

[Problem18.lean](Problem18.lean) contains the definitions, algorithms and
proofs. It imports only Std and mathlib modules. The sibling files in the parent
directory belong to the earlier modular project. Build these projects
separately because they use some of the same declaration names.

**Build completes successfully** with Lean 4.19.0 and mathlib v4.19.0.
The [verification transcript](verification.txt) includes the hypotheses of
the principal theorems and a transitive axiom check.

## Uniform power bound

**The uniform power bound is proved for every nonzero parameter.**
Write $N(x+y\sqrt{-2})=x^2+2y^2$. For a $D(n)$-quadruple sorted by
nondecreasing norm, put $M=10^{1000}$. The theorem
`D18.Uniform.power_bound` proves

$$
n\ne 0,\quad N(c)>(18+2N(n))^M
\quad\Longrightarrow\quad N(d)\le N(c)^M.
$$

The result uses the original `D18.PowerBound` definition. The separate
`D18.Uniform.power_bound_complex` gives the sharper cutoff
$|c|>(3+|n|)^M$ and conclusion $|d|\le |c|^M$ in the complex embedding.
The theorem `D18.Uniform.power_bound_iff` says that some finite threshold
and exponent exist exactly when $n\ne0$. At zero,
`D18.Uniform.zero_exception` rules out every choice.

### How the proof closes the construction obligation

The [written proof](../UniformPower.pdf) motivates the two Pell coordinates.
This file uses a different auxiliary family to exclude the entire
counterexample regime. It adapts the integer-polynomial argument from the
first proof of Problem 1.7(d) to two complex centers. It uses no abc
hypothesis. Start with `D18.Uniform.regime_empty` in the uniform power section.

1. `D18.Uniform.regime_of_failure` produces a `Regime n` from any failure of the norm inequality. The two centers have balancing indices $i,j$ and a common positive scale $k$.
2. `D18.Uniform.Regime.auxiliary` and `Dn.Box.select` construct a nonzero family of integer polynomials indexed by $0\le r,s\le 10^8$. Both integer coordinates of each coefficient equation are imposed. The equations give order at least $100k$ at $(1,1)$ for the weighted sums.
3. `Dn.Anchor.arch` handles both signs of each radical. The product identity for $az-x\sqrt{ac}$ and $az+x\sqrt{ac}$ controls both factors after scaling. `Dn.Box.vanishing` combines integrality with smallness at all four choices of signs. It obtains order at least $4k$ at the two complex centers.
4. `D18.Uniform.Regime.hInv` proves that polynomial relations persist on inverting the second center. The determinant and factor arguments in `Dn.Box.sparse_order` rule out that very same order for the nonzero family. `numCheap`, `numBudget` and `numRoots` verify the required inequalities.
5. The contradiction proves `D18.Uniform.regime_empty` independently of `Construction`. Since there is no input $p$ of type `Regime n`, Lean can eliminate the contradiction to give `construction p : Construction p`, including all three fields. This supplies `construction_exists` to the original `power_of_construction` theorem. The file does not separately implement the paper's coefficient table and transfer maps on hypothetical counterexamples.

The [proof guide](../UniformPower.md) distinguishes this direct proof from
the earlier modular reduction.

The [saved transcript](verification.txt) was generated with
`bash verify.sh --direct` using an existing Mathlib installation in
`LEAN_PATH`. This compiles the entire source with warnings treated as
errors and runs the same transitive axiom audit as the standard mode.
Use the standard commands below for a new checkout.

## Effective varying-triple descent

**The search terminates for every nonsquare parameter and every natural exponent.**
Fix $n\in\mathbb Z[\sqrt{-2}]$ and $M\in\mathbb N$. The computable
function `D18.Descent.bound n M` returns $H(n,M)$. For every sorted
$D(n)$-quadruple with $n$ nonsquare and no conic witness for that
particular ordering, `D18.Descent.pointwise` proves

$$
N(d)\le N(c)^M \quad\Longrightarrow\quad N(c)\le H(n,M).
$$

The pointwise condition allows a different quadruple at the same parameter
to be exceptional. The theorem `D18.Descent.effective_descent` gives the
original project statement with no external estimate or stopping assumption.

```lean
example (n : D18.R) (M : ℕ) :
    D18.DescentBound n M (D18.Descent.bound n M) :=
  D18.Descent.effective_descent n M
```

The definition of `DescentBound` places the nonsquare and no-conic
conditions inside the proposition. The executable function returns zero
for square inputs, which lie outside the theorem's domain.

### How the cutoff is computed

1. `D18.Algorithm.P` enumerates expressions in ten coordinates using natural-number pairing. `P_surjective` proves that every expression occurs. Repetitions are harmless.
2. At positive level $j$, `D18.DescentLevel.Feasible` asks for ten complex coordinates satisfying the ordered size bounds, the six square equations, the sign exclusions and the first $j$ polynomial tests. The third member must satisfy $N(c)>j^2$. No cubic gap is imposed in these tests.
3. `D18.QE.decideFeasible_iff` proves that a Boolean computation decides this exact proposition. It encodes the coordinates as twenty real variables and eliminates them using sign tables, derivatives and polynomial remainders. The remaining closed expressions are evaluated over the integers.
4. `D18.Descent.termination` proves that *every* surjective enumeration has an infeasible positive level. The proof uses classical reasoning. The search executes the Boolean tests in increasing order and uses the existence proof to justify termination.
5. `D18.Descent.level_spec` proves rejection at the returned level and feasibility at every earlier positive level. The cutoff is the square of that first rejected level. `D18.DescentLevel.pointwise_of_infeasible` proves its validity by embedding a hypothetical larger counterexample into the rejected system.

### How to follow the termination proof

All names in this table have prefix `D18.`.

| Step | Where to look |
| --- | --- |
| Select one subsequence for all expression tests | `DescentLevel.tests_diagonal`, `Gr.Bridge.diagonal` |
| Derive the cubic gap from the original tests and obtain a model of growth rates | `Gr.Bridge.gap_or_conic`, `Gr.Bridge.plain_model`, `Gr.Bridge.of_feasible` |
| Exclude a fixed first pair and a regular first triple | `NewPair.exclude`, `Gr.Bridge.Quad.bp`, `RegularDescent.no_regular` |
| Reduce both Pell systems with bounded indices and handle both signs | `Gr.Pair.reduce`, `Gr.Pair.split`, `Gr.Reduced.row`, `Gr.Odd.row` |
| Compare the two reduced systems | `Gr.Tri.common`, `Gr.Tri.compareEven`, `Gr.Tri.compareOdd`, `Gr.Tri.even_even`, `Gr.Tri.even_odd` |
| Exclude separated and comparable middle members | `Gr.separated_end`, `Gr.comparable_end`, `Gr.ratio_odd` |
| Finish the contradiction | `Gr.Bridge.Quad.impossible`, `Descent.termination` |

The formal proof compares growth by taking logarithms of sequences modulo
bounded differences along an ultrafilter. The resulting ordered quantities
retain differences in growth even when a ratio of logarithms tends to one.
This part of the proof does not enter the executable feasibility test.

### Application at the uniform exponent

For $M=10^{1000}$, `D18.Uniform.third_bound` removes the power assumption
from the pointwise theorem and gives

$$
N(c)\le\max\{(18+2N(n))^M,H(n,M)\}.
$$

The right side is `D18.Uniform.thirdBound n`. The bound is effective in
the sense of provable termination. The sign tables can be extremely large.
Verification checks the proof for all exponents and runs small examples of
the decision procedure. It does not evaluate the cutoff at $10^{1000}$.

**The unrestricted classification remains conditional.**
`D18.Uniform.complete_after_descent` still takes a bound on the fourth
members extending the bounded triples on residual inputs. The general
effective $S$-unit extension estimate is a separate problem.

## The separate subcubic decision theorem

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
| Uniform power bound | `Uniform.regime_empty`, `Uniform.construction_exists`, `Uniform.power_bound`, `Uniform.power_bound_complex` and `Uniform.power_bound_iff`. | None. The exception at zero is proved. |
| Effective descent | `Descent.termination`, `Descent.level_spec`, `Descent.pointwise` and `Descent.effective_descent` for every $M$. | None. The cutoff is computable, though the search can be very expensive. |
| Effective extension | `Small.extension` gives a bound for every fixed disk outside a computable finite list of parameters. `Small.three` and `Small.five` check specific small disks. `Extensions.DivisorPair.unit_equation` verifies the algebra of the unit equation with explicit denominators. | A computable height bound for its solutions in the remaining extension fields. `Extensions.extensionBound_of_divisors` takes such a bound as a hypothesis. |

For a nonsquare parameter and $C>64000000 F^4$, `Gap.cubic_gap` proves
that either the sorted quadruple belongs to the exceptional conic or

$$A^2 C^3\le 10^9 F^4 D.$$

A separate upper estimate uses a signed combination of roots. To state it,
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

The audit follows the dependencies of the earlier conditional reduction.
It then checks that `regime_empty` uses the nonzero auxiliary family,
the four-sign argument, the sparse order estimate and the numerical bounds.
It rejects a dependency of that contradiction on the original construction
interface or on the target power theorem.

The descent audit follows 22 dependencies, including the original level
test, quantifier elimination, the diagonal selection and the case split
for both Pell systems. It rejects a dependency of the descent theorem on
the uniform power theorem, the extension estimate or the stronger test
with a cubic gap added. It then verifies the combination of the two bounds.
The audit instantiates the result with equation (1) of the descent paper.
In that test the exception means that some $r,s,t\in R$ satisfy
$r^2=ab+n$, $s^2=ac+n$, $t^2=bc+n$, $d=b+c+2t$, and $ad+n=(r+s)^2$.
It also runs small executable tests of real feasibility and of the
first-rejection search.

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
#check D18.Uniform.regime_empty
#print D18.Uniform.construction
#check D18.Uniform.construction_exists
#check D18.Uniform.power_bound
#check D18.Uniform.power_bound_complex
#check D18.Uniform.power_bound_iff
#print axioms D18.Uniform.power_bound
#check D18.Uniform.complete_after_power
#check D18.Uniform.regime_of_failure
#check D18.Uniform.power_of_construction
#check D18.Uniform.complete_from_construction
#print D18.DescentBound
#print D18.DescentLevel.Feasible
#check D18.QE.decideFeasible_iff
#check D18.Descent.termination
#print D18.Descent.level
#check D18.Descent.level_spec
#print D18.Descent.bound
#check D18.Descent.pointwise
#check D18.Descent.effective_descent
#print axioms D18.Descent.termination
#print axioms D18.Descent.effective_descent
#check D18.Uniform.third_bound
#check D18.Uniform.complete_after_descent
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
