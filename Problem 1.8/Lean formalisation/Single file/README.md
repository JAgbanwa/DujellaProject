# Problem 1.8 in one Lean file

[Problem18.lean](Problem18.lean) contains the definitions, algorithms and
proofs. It imports only Std and mathlib modules. The sibling files in the parent
directory belong to the earlier modular project. Build these projects
separately because they use some of the same declaration names.

**Build completes successfully** with Lean 4.19.0 and mathlib v4.19.0.
The [verification transcript](verification.txt) includes the hypotheses of
the principal theorems and a transitive axiom check.

[Verify the proof](#reproduce-the-verification) · [Extension bound](#effective-extension-bound) · [Verification transcript](verification.txt)

## Decision theorem for every parameter

Write $R=\mathbb Z[\sqrt{-2}]$ and $N(x+y\sqrt{-2})=x^2+2y^2$. A
$D(n)$-quadruple consists of four distinct nonzero members of $R$ such that
each of the six pair products plus $n$ is a square in $R$. Zero is a permitted
square. The last two theorems of [Problem18.lean](Problem18.lean) prove the
correctness of a terminating algorithm for both possible answers.

```lean
example (n : D18.R) : D18.decideQuad n = true ↔ D18.HasQuad n :=
  D18.decideQuad_iff n

example (n : D18.R) : D18.decideQuad n = false ↔ ¬D18.HasQuad n :=
  D18.decideQuad_false n
```

For $n=A+B\sqrt{-2}$, the algorithm first checks whether $B$ is even and
$(A,B)\not\equiv(0,2)\pmod 4$. Failure gives a negative answer. If this
check passes and $n$ lies outside the following set, the answer is positive.

| $A$ | $B$ |
| --- | --- |
| $5\pmod{24}$ | $6\pmod{12}$ |
| $2\pmod{24}$ | $6\pmod{12}$ |
| $44\pmod{48}$ | $12\pmod{24}$ |
| $-1,-3,6$ | $0$ |
| $1$ | $2,-2$ |

On this set, called `ResidualInput`, the algorithm runs the finite disk
search `D18.search n (D18.finalBound n)`. The uniform power estimate and
the varying-triple descent bound the third member after sorting. The
extension theorem then bounds the fourth member. Thus failure to find
a witness at this cutoff proves nonexistence. The earlier function
`classify` can return `none` for an arbitrary search radius. The final
Boolean function has no unknown case.

**Practical scope.** The proof gives an algorithmic classification. The
general cutoff is enormous. The verification runs small tests and checks
the theorem for every input. It does not evaluate that cutoff on the
residual rows or give a list of the individual answers there. The bound
on every extension of a bounded triple is compatible with unbounded
families in which the first three members vary.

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

## Effective extension bound

The original predicate `D18.ExtensionBound n C E` quantifies over **all**
sorted $D(n)$-quadruples with $N(c)\le C$ and requires $N(d)\le E$. Lean
proves it for a computable function of $n$ and $C$ alone.

```lean
example {n : D18.R} (hn : n ≠ 0) (C : ℕ) :
    D18.ExtensionBound n C (D18.Extensions.bound n C) :=
  D18.Extensions.effective_extension hn C
```

This includes square nonzero parameters, conic witnesses and vanishing
shifted products. At $n=0$, the fixed triple $(1,4,9)$ extends by $k^2$
for every integer $k\ge4$. Hence even $C=81$ admits no finite fourth-member
bound. See `D18.Extensions.zero_exception` and `D18.Extensions.extension_iff`.

### How the proof obtains a cutoff

In this section $D=|d|$ is the complex modulus, so $N(d)=D^2$. The
definitions below have prefix `D18.`. Write $K$ for `Pell.K n C`,
$D_0$ for `Pell.start n C` and $G(K)$ for `Baker.PellFrame.G K`.
The bound `Extensions.bound n C` is

$$
E(n,C)=\left(\max\left\{D_0,\ 4^{4^{10^{10}+G(K)}}\right\}\right)^2.
$$

1. **Find units.** For a nonsquare $P$, `Pell.large` produces solutions of
   $u^2-Pv^2=1$ with $N(u)$ arbitrarily large, by approximation and a
   collision of congruence classes. `Pell.unit_stop` justifies searching
   increasing disks until $N(u)>4$. The maximum of `Pell.unitSize` over
   $N(P)\le C^2$ supplies a uniform bound. Square products of members are
   handled by `Power.square_edge_bound`.
2. **Reduce each pair.** For example, take $x^2=ad+n$, $z^2=cd+n$ and
   $U^2=ac$. The product $(az+xU)(az-xU)=an(a-c)$ is fixed.
   `Pell.reduce` scales a factor by a norm-one unit to obtain a seed with
   bounded integral coordinates. The original factor is recovered from
   the seed by a power of the unit.
3. **Force a nonzero logarithmic difference.** Take $X_p^2=d+n/p$ for
   $p=a,b,c$, choosing signs near a common square root of $d$. For
   $D>D_0$, the three sums $X_a+X_b$, $X_b+X_c$, $X_a+X_c$ are close.
   The conjugation argument in `Pell.geometry` proves that their moduli
   cannot all coincide. Using two sums of different moduli,
   `Pell.apply_large` obtains bounded algebraic data and indices
   $0\le i,j\le 10\log D$ satisfying

   $$
   0<|\Lambda|=|i\ell_1-j\ell_2-\ell_3|\le D^{-1/2}.
   $$

   Here $\ell_1=\log |x|^4$, $\ell_2=\log |y|^4$ and
   $\ell_3=\log(B|t|^4/(A|z|^4))$, where $x,y$ now denote the two
   units, $z,t$ the seeds, and $A,B$ positive integers.
4. **Separate the logarithms.** `Baker.PellFrame.construct` gives bounded
   integer multiplication tables for the three exponentials after
   clearing a common denominator. For the resulting data at scale $L$,
   `Baker.Problem.separation` proves $\exp(-L^{600})<|\Lambda|$.
   The proof is internal to this file.
5. **Compare the bounds.** If $D>4^{4^{10^{10}+G(K)}}$,
   `Baker.choose_scale` uses $L=\lceil\log(10\log D)\rceil$. This scale
   meets all the size requirements and gives
   $D^{-1/2}\le\exp(-L^{600})$, a contradiction. Squaring the resulting
   cutoff gives $E(n,C)$.

### Why logarithmic separation holds

The assumptions of `Baker.Problem` include $L\ge10^{10}$, $i,j\le e^L$,
$|\ell_k|\le L$ and the multiplication data in `Baker.Frame`. The table
acts on a list of at most $L$ complex numbers with at least one nonzero
entry. The list need not be linearly independent. The common denominator
and the absolute values of the matrix entries are at most $e^L$.

* On the grid $0\le r,s,t<L^{30}$, set $\mu=r\ell_1+s\ell_2+t\ell_3$,
  $u=r+it$ and $v=s-jt$. Using `AuxLinear.small_kernel`,
  `Baker.Problem.initial` constructs a nonzero integer array $c_{rst}$ of
  controlled size. Its sums of $c_{rst}u^a v^b\exp(m\mu)$ vanish for
  $a+b\le L^{37}$ and $0\le m<L^9$.
* Since $u\ell_1+v\ell_2=\mu+t\Lambda$, a very small $|\Lambda|$ would
  make the corresponding derivatives small. `Baker.extrapolate` uses
  iterated integration. `Baker.Problem.upper` bounds the sums in the
  doubled range, allowing a loss of $L^{36}$ in order.
* `Baker.Acts.lower` and `Baker.Problem.lower` give a conflicting lower
  bound on any nonzero value by constructing an integer polynomial
  relation. Thus the new values vanish exactly. Repeating this argument
  in `Baker.Problem.propagate` reaches $L^{90}$ consecutive integers.
* `Baker.terminal` separates distinct frequencies. Within a group with
  the same $\mu$, the identity $t=(u\ell_1+v\ell_2-\mu)/\Lambda$ recovers
  $t$ since $\Lambda\ne0$. Then $r$ and $s$ are affine functions of
  $u,v$ as well. Interpolation forces every coefficient to vanish,
  contradicting the choice of the array.

### The associated S-unit equation

For any choices of signs, write $X=X_a$, $Y=X_b$ and $Z=X_c$. The theorem
`Extensions.effective_units` certifies both terms

$$
U=\frac{X-Y}{X-Z},\qquad 1-U=\frac{Y-Z}{X-Z}.
$$

With $M_U=4C(E(n,C)+N(n))$, each of $U,1-U$ and their inverses is nonzero
and has modulus between $1/M_U$ and $M_U$. The proof also gives a common
nonzero denominator. Define $\delta(p,q,r)=pqr^2n(q-p)$ and

$$
H=\delta(a,b,c)\delta(a,c,b)\delta(b,c,a).
$$

Multiplying any of the four quantities by $H$ puts it in the ring
generated by $R$ and the three square roots of $a,b,c$. This expresses
the unit condition away from the factors of $H$, independently of $d$.
See `Extensions.Units.clear`, `Extensions.Units.Certified` and
`Extensions.Units.embeddings` for the statement under complex embeddings
fixing the chosen embedding of $R$.

The proof bounds genuine extensions first and derives the bounds for
their unit terms. This supplies the estimate needed for Problem 1.8
without assuming abc or a general theorem on unit equations. The
declarations `Extensions.DivisorBound` and `Extensions.NormBound`
describe broader sufficient conditions for a different reduction. The
proof makes no assertion about arbitrary solutions of those auxiliary
equations or arbitrary number fields.

### Combining all three estimates

`D18.finalBound n` is `Extensions.bound n (Uniform.thirdBound n)`.
The residual inputs are nonsquare and admit no exceptional conic
witness, so the third-member estimate applies. `D18.complete` supplies
the last hypothesis of `Uniform.complete_after_descent` and proves
that `classify n (finalBound n) = some true` is equivalent to existence.
The total test `D18.decideQuad` uses the large bound only in its last branch.

## The separate subcubic decision theorem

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

## Other useful estimates

All names in this section have prefix `D18.`. The smaller searches in
`Small.extension`, `Small.three` and `Small.five` remain available.

For a nonsquare parameter and $C>64000000 F^4$, `Gap.cubic_gap` proves
that either the sorted quadruple belongs to the exceptional conic or

$$A^2 C^3\le 10^9 F^4 D.$$

A separate upper estimate uses a signed combination of roots. To state it,
choose $s^2=ac+n$, $t^2=bc+n$, $x^2=ad+n$, $y^2=bd+n$ and $z^2=cd+n$.
Put $W=sx-ty+(b-a)z$. For $n\ne0$,
$H=\max(C,F)$ and $G=\max(1,N(W))$, `Four.upper` proves

$$D\le 16384000000000000\,H^9 G^2.$$

Every sign choice works. The unrestricted decision uses the separate
extension proof above. The older theorem `complete_with_estimates` remains
available for use with alternative estimates.

## Reproduce the verification

The [saved transcript](verification.txt) was generated on Linux with
`LEAN_NUM_THREADS=5 bash verify.sh --direct` using the pinned Lean and an
existing mathlib installation in `LEAN_PATH`. This compiles the entire
source with warnings treated as errors and runs the same transitive
axiom audit as the standard mode. Use the commands below for a new
checkout.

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

The extension audit follows 19 dependencies, including the unit search,
the geometric argument that ensures a nonzero logarithmic difference,
the construction of the auxiliary polynomial, extrapolation and the
final separation theorem. It checks independence from the broader
divisor and norm hypotheses, the power estimate and descent. It checks
the denominator and size proofs for both unit terms. Finally it checks
that both decision theorems use all three estimates and the original
finite search. A separate Lean example expands existence into validity
and six square conditions.

Look for all three lines in the transcript.

```text
PASS D18.Extensions.effective_extension uses all 19 checked extension declarations
PASS D18.decideQuad_iff combines the three bounds and the finite decision procedure
PASS D18.decideQuad_false combines the three bounds and the finite decision procedure
```

### 4. Inspect the propositions directly

After building, run these commands from the same directory. The printed
types show the statements and their hypotheses. Start at the end of
the output for the full decision theorem. The small examples exercise
the fast branches of the final test and the finite disk search.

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
#check D18.complete_with_estimates
#print D18.ExtensionBound
#print D18.Extensions.bound
#print D18.Baker.cutoff
#check D18.Pell.apply_large
#check D18.Baker.Problem.separation
#check D18.Extensions.effective_extension
#check D18.Extensions.extension_iff
#print D18.Extensions.Units.Certified
#check D18.Extensions.effective_units
#check D18.Extensions.Units.embeddings
#print axioms D18.Extensions.effective_extension
#print axioms D18.Extensions.effective_units
#print D18.Valid
#print D18.Square
#print D18.Quad
#print D18.HasQuad
#print D18.finalBound
#print D18.decideQuad
#check D18.complete
#check D18.decideQuad_iff
#check D18.decideQuad_false
#print axioms D18.decideQuad_iff
#print axioms D18.decideQuad_false
#eval D18.decideQuad 0
#eval D18.decideQuad 1
#eval D18.decideQuad ⟨0,1⟩
#eval D18.search 2 3
#eval D18.search 2 4
#eval D18.search ⟨5,6⟩ 323
example : D18.decideQuad ⟨5,6⟩ = true :=
  (D18.decideQuad_iff _).mpr ⟨_, _, _, _, D18.residual_example⟩
LEAN
```

Expect `true`, `true`, `false` for the first three examples and `false`,
`true` for the two searches at parameter 2. The last search returns `true`
for the residual input $5+6\sqrt{-2}$ at norm cutoff 323. The final example
uses an explicit witness to prove that the full algorithm answers yes on
that input. Avoid evaluating `finalBound` or running `#eval D18.decideQuad`
on a residual input as a build test. Verification does not need the enormous
general cutoff to be evaluated.

For a direct check of the source itself, with no reuse of a compiled
Problem18 module, run

```bash
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true Problem18.lean
```

### 5. Check the ring equations in integer coordinates

This optional check writes out the condition for a pair independently.
For $p,q\in R$, it compares the coordinates of $pq+n$ with
$(x^2-2y^2,2xy)$ for integers $x,y$. The last theorem expands validity
and all six pair conditions, then checks the result against the final
decision theorem. Run it from the same directory after building.

```bash
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Problem18
namespace CoordinateCheck
open D18
def shiftedSquare (n p q : R) : Prop :=
  ∃ x y : ℤ,
    x^2 - 2*y^2 = p.re*q.re - 2*p.im*q.im + n.re ∧
    2*x*y = p.re*q.im + p.im*q.re + n.im

theorem checkSquare (n p q : R) : Square (p*q+n) ↔ shiftedSquare n p q := by
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    have hr := congrArg R.re h
    have hi := congrArg R.im h
    simp only [R.mul_re, R.mul_im, R.add_re, R.add_im] at hr hi
    exact ⟨x,y,by linear_combination hr, by linear_combination hi⟩
  · rintro ⟨x,y,hr,hi⟩
    refine ⟨⟨x,y⟩,?_⟩
    apply R.ext <;> simp only [R.mul_re, R.mul_im, R.add_re, R.add_im]
    · linear_combination hr
    · linear_combination hi

theorem direct (s t : ℤ) :
    decideQuad ⟨s,t⟩ = true ↔ ∃ a b c d : R,
      (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
      shiftedSquare ⟨s,t⟩ a b ∧ shiftedSquare ⟨s,t⟩ a c ∧ shiftedSquare ⟨s,t⟩ a d ∧
      shiftedSquare ⟨s,t⟩ b c ∧ shiftedSquare ⟨s,t⟩ b d ∧ shiftedSquare ⟨s,t⟩ c d := by
  simp only [decideQuad_iff, HasQuad, Quad, Valid, checkSquare]
#print axioms direct
end CoordinateCheck
LEAN
```

The output for `CoordinateCheck.direct` should list only `propext`,
`Classical.choice` and `Quot.sound`.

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
