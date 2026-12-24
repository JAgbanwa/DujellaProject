# Problem 1.7(d) in Lean 4

**Partial formalization. Both final reductions still have unproved hypotheses.**
This project follows the two routes in the supplied 51-page manuscript
`Finiteness_1_7d.pdf`. The two entry files are `FirstProof.lean` and
`SecondProof.lean`. They import the modules under `Dn/`. The second route
does not import the first or invoke Theorem 8.

## What Lean proves unconditionally

For every nonsquare integer $n$ and every fixed real $B$, only finitely many
positive $D(n)$-quadruples satisfy $d \le Bc^3$. Equivalently, on any sequence
with $c \to \infty$ the ratio $d/c^3$ tends to infinity. Both statements
are proved in `Dn/Growth.lean`. The first has the following Lean type.

```lean
theorem Dn.finite_real_cubic {n : ℤ} (hn : ¬ Dn.Square n) (B : ℝ) :
    {q : Dn.Quad | Dn.Valid n q ∧ (q.d : ℝ) ≤ B * (q.c : ℝ)^3}.Finite
```

This includes every real exponent $M \le 3$ in Theorem 7. It leaves the
range $M>3$ open in the formalization. The effective inequality in
`Dn.cubic_gap` is $a^2c^3 \le 3000|n|^4d$ for $c>2000|n|^5$.
The proof of the cubic range also uses a separate descent, so its
conclusion goes beyond this inequality for bounded $a$.

## Exact target and missing proofs

`Dn.Valid` means $0<a<b<c<d$ with all six shifted products integer squares.
Zero is allowed as a square. Thus each unordered quadruple is counted once.
The target is the implication from `¬ Dn.Square n` alone to
`Dn.BoundedCount n`. The latter means that a single natural number bounds
the count for all cutoffs $N$. The equivalence to finiteness of the set of
all quadruples and eventual constancy of the count are proved in
`Dn/Counting.lean`.

These are the actual types of the final theorems, with namespace prefixes.

```lean
Dn.First.reduction {n : ℤ} (hn : ¬ Dn.Square n)
    (hf : Dn.CubicFibers n) (hs : Dn.SliceInputs n)
    (hc : Dn.First.Construction n) : Dn.BoundedCount n

Dn.Second.reduction {n : ℤ} (hn : ¬ Dn.Square n)
    (hf : Dn.CubicFibers n) (hs : Dn.SliceInputs n)
    (h : Dn.Second.Remaining n) : Dn.BoundedCount n
```

| Scope | Open hypothesis | Proof still required |
| --- | --- | --- |
| Both routes | `Dn.CubicFibers n` | For each fixed $0<a<b<c$, finiteness of integer $d$ for which $(ad+n)(bd+n)(cd+n)$ is a square. The manuscript invokes Siegel's integral-point theorem. |
| Theorem 7 | `Dn.SliceInputs n` | For each integer $M\ge4$ with $d\le c^M$, prove finiteness for regular triples, bound $a$ on the nonregular part, and prove finiteness for each fixed $a$ on that part. |
| Theorem 8 | `Dn.First.Construction n` | Starting from a hypothetical escaping sequence, produce the simultaneous approximation, factor and restriction data in `Assembly` at the selected scales. This includes the remaining analytic and geometric estimates below. |
| Sections 10–18 | `Dn.Second.Remaining n` | Prove its three fields on actual limiting directions. These exclude zero coordinates, the finite terminal alternative and the persistent alternative. |

The open hypotheses are ordinary propositions supplied as arguments.
No inhabitant of any of them for arbitrary nonsquare $n$ is claimed.
In particular, checking the axiom dependencies of a conditional proof
cannot verify its hypotheses. Both route-specific hypotheses are strong
enough to exclude an escaping sequence and would themselves hold vacuously
in the absence of such a sequence.

## Theorem 7 and common reductions

- `Dn/Basic.lean` and `Dn/Counting.lean` define the arithmetic problem, the
  counts, the polynomial slices and escape. `polyUpper_iff` proves the exact
  sequence formulation of Theorem 8. `finish` combines the three inputs.
- `Dn/Gap.lean`, `Dn/Descent.lean` and `Dn/Cubic.lean` prove the effective
  gap and cubic range. They include Pell transformations, the congruence
  expansions, several branch exclusions and the estimates bounding $b$.
- `Dn/Regular.lean` proves coefficient identities, truncation limits and
  separation for the regular case. The passage from arbitrary polynomially
  bounded quadruples to the required limiting hypotheses is unfinished.
- `Dn/Slices.lean` proves that the three higher-exponent obligations imply
  all the real-exponent slices and gives the escape consequence of Theorem 7.

## First proof and multiplicity

The following parts are machine checked. Each implication retains its
stated hypotheses, including all height and order bounds.

1. `Dn/Scales.lean` gives a finite-inequality version of the choice of
   auxiliary degree. Given an escaping sequence and fixed natural $q,L$
   with $L>0$, all sufficiently late terms admit the two actual Pell indices
   $i,j$ and an integer $K>L$ with $LK<\min(i,j)$,
   $i+j\le480L\lfloor K/10\rfloor$,
   $D_0^L\le c^{\lfloor K/10\rfloor}$ and $0<D_1\le c^9$.
   Here $D_0=|n|^{q(i+j)}(abc)^q$ and
   $D_1=4ac(ac+n)bc(bc+n)$. This uses the squared Pell centers to bracket
   $d$. It does not impose a growth comparison between $\log c$ and $i$.
2. `Dn/Pell.lean` proves the polynomial recurrence, denominator identity,
   exponential coefficient bounds and diagonalization. `Dn/Auxiliary.lean`
   proves the dimension inequality and existence of a bounded nonzero
   solution for a supplied integral coefficient table. The linear-algebra
   result used here is Siegel's lemma, distinct from the integral-point
   theorem required by `CubicFibers`.
3. `Dn/Radicals.lean` compares the coefficients of the squared normalized
   radical. The positive-order coefficients become even integers after
   the change of variable by $D_1$. `Expansion.cleared` turns a raw
   convolution into the integral identities. `Dn/Taylor.lean`,
   `Dn/Multiplicity.lean` and `Dn/Change.lean` prove the common power of
   $c$, the vanishing of the Taylor coefficients and preservation of order
   under change of variables.
4. `Dn/Sylvester.lean` and `Dn/Resultant.lean` give the determinant
   calculation, including the $r(r-1)$ bound, translation, nonvanishing
   and the coefficient norm estimate. `Dn/RootBound.lean` uses coefficient
   contraction to obtain $(|x|-1)^r$ for the lower bound.
   `Dn/SmallCurve.lean` selects a simple, smooth factor **given**
   a factor family with the required total budget.
5. `Dn/Graph.lean` and `Dn/Lift.lean` construct finite graph lifts and prove
   the chain rule, the cleared derivative recurrence and the Wronskian
   degree and height estimates. `Dn/Elimination.lean` combines the final
   resultant and height comparison.
6. `Dn/Roots.lean` and `Dn/Conjugation.lean` prove independent quadratic
   conjugations at the actual centers. `Dn/Weights.lean`, `Dn/Dominant.lean`
   and `Dn/Support.lean` use a direct algebraic argument. Divisibility of a
   difference of weights forces the support onto a line. At the original
   point or its partially inverted conjugate, one monomial then dominates
   all others, contradicting vanishing. This avoids the Laurent binomial
   specialization in the manuscript.
7. `Dn/Restriction.lean` constructs the restriction homomorphism with
   kernel $(F)$ and extracts two independent rows from a separating family.
   `Dn/Independence.lean`, `Dn/Field.lean` and `Dn/Places.lean` prove the
   differential argument. The proof normalizes a minimal dependence,
   differentiates it, compares omitted-column minors and uses two orders
   to contradict exponent separation. The nonvanishing of the restricted
   determinant is a conclusion.
8. `Dn.First.multiplicity_bound` composes these estimates into an explicit
   height lower bound for every admissible split on a selected smooth
   component. Its full signature appears in `verification.txt`.

**What is still missing in Theorem 8.** The proof needs the concrete
auxiliary table and its height estimates, removal of the common factor,
the analytic coefficient bound, the raw radical expansion and its chart
identity, and the first two-variable Wronskian with its factor budget.
On the selected curve, it needs the surviving columns, the derivation and
a separating family of places with uniform degree bounds as specified in
`Dn.Curve.Geometry`. The final strict comparison for `Dn.expense` is also
part of the unproved assembly. In particular, proving the lower bound for
every admissible split does not establish existence of such a split.

## Second proof

`SecondProof.lean` proves subsequence extraction with both escape limits
preserved. The normalization is by $\log c$, which makes the last
coordinate one. Rescaling all coordinates by the same positive factor
preserves the subtraction comparisons and ties.

`Dn/Directions.lean` and `Dn/Terminal.lean` prove the dynamics of
subtraction, the twisted identities, the parity and rational-square
relations at a terminal tie, and rational independence along an infinite
path. The file also provides inverse steps, inequalities for weights,
projection identities, a volume surplus and convergence of normalized
columns. The statement `Dn.Second.classify` requires `PositiveBoundary`.
It gives the terminal equation or a recurrent infinite path with
independent coordinates. `Dn/InitialTie.lean` proves that an initial tie
with positive coordinates implies eventual regularity. Its exclusion
of three equal initial coordinates still takes Lemma 11 as an argument.

**Correction to Corollary 19, page 38.** The range calculation in
isolation does not imply that a nonzero selected coordinate is a
repeated extreme. Choosing the first coordinate in $(-1,-3,3)$ gives
$(-1,-4,2)$. Both vectors have mixed signs and range six. The chosen
coordinate was strictly interior. This is a local counterexample to the
inference, not a counterexample to the corollary. See `interior_step`.

The certified replacement uses two successive steps. If the range
has stabilized and the selected coordinate is nonzero, the next choice
must use the same axis. Otherwise the range decreases. Since the selected
value is unchanged, induction forces that axis forever. This contradicts
recurrence. Choosing only zero coordinates forever would fix the vector
and also contradict recurrence. The proof is in `choice_forced`,
`Path.indep` and `Path.ratIndep`.

The arguments of Sections 10–13 and 15–18 are only partially represented.
The three unproved fields of `Remaining` correspond to the required
consequences of Theorems 18, 20 and 21. In particular, proving the
dichotomy does not eliminate its two alternatives.

## Reproducing the checks

The project pins Lean 4.19.0 and mathlib v4.19.0. With Lean managed by
elan and Python 3.9 or later, from the project directory run

```sh
lake update
lake exe cache get
lake env python3 verify.py
```

The first two commands provision dependencies and can be skipped in an
already prepared environment. The local verification used the pinned
compiler and a cached mathlib checkout through a local Lake environment.
The standard project targets are also declared in `lakefile.toml`.
No machine-specific paths or compiled objects are required in the archive.

`verify.py` builds the 38 local modules in dependency order, writing fresh
compiled objects to a temporary directory. It treats Lean warnings as
errors. Set `CHECK_WORKERS=1` for a sequential build. The complete compiler
output is in `verification.txt`.

`Audit.lean` uses Lean's transitive axiom collector on every kernel-safe
declaration imported from the other 37 project modules. It includes
private lemmas, definitions and generated proof terms. Unsafe runtime
code emitted by the compiler cannot be used in a kernel proof and is
excluded. The audit rejects dependencies beyond `propext`,
`Classical.choice` and `Quot.sound`. It also prints the precise
signatures of selected results. The counts include compiler-generated
theorem constants and should not be read as a count of distinct
mathematical results.

## Single-file editions

The two files under `standalone/` are separate alternatives for use
in an existing mathlib v4.19.0 project. Each includes its own copy of
the common arithmetic lemmas. They do not import any local project
modules. Compile them independently, since importing both flattened
editions into one file would duplicate names. For use together, import
the modular entry files at the root of the archive.

```sh
lake env lean -DwarningAsError=true standalone/FirstProof.lean
lake env lean -DwarningAsError=true standalone/SecondProof.lean
```

The optional script `python3 bundle.py` reproduces these editions from
the modular sources. The modular project is the source of the full
dependency audit.
