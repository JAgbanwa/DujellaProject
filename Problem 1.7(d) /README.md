# Problem 1.7(d) in Lean 4

**Both Lean proofs establish unconditional finiteness for every nonsquare integer $n$.**
There are only finitely many sets of four distinct positive integers for which each
pairwise product plus $n$ is an integer square. Equivalently, $D_{4,n}(N)$ is bounded
independently of $N$ and eventually constant.

The sole mathematical hypothesis in both final theorems is `∀ t : ℤ, t^2 ≠ n`.
The [verification log](Lean%20formalization%20/verification.txt) records both
theorem statements and their axiom dependencies. Lean reports only `propext`,
`Classical.choice` and `Quot.sound`. Neither proof assumes an unproved intermediate result.

The standalone proofs are [FirstProof.lean](Lean%20formalization%20/FirstProof.lean)
and [SecondProof.lean](Lean%20formalization%20/SecondProof.lean). Compile them
separately in a mathlib v4.19.0 project. The [manuscript](Finiteness_1_7d.pdf)
and the formal proofs differ in some intermediate arguments, as detailed below.

## Statements to inspect

Both entry files expose an expanded theorem. Its statement uses only
integer arithmetic, products, existential quantifiers and set finiteness.
In the following code, replace `First` by `Second` for the other file.

```lean
theorem Dn.First.finiteness_explicit {n : ℤ} (hn : ∀ t : ℤ, t^2 ≠ n) :
    {p : ℤ × ℤ × ℤ × ℤ |
      let (a,b,c,d) := p
      0 < a ∧ a < b ∧ b < c ∧ c < d ∧
      (∃ r : ℤ, r^2 = a*b+n) ∧ (∃ r : ℤ, r^2 = a*c+n) ∧
      (∃ r : ℤ, r^2 = a*d+n) ∧ (∃ r : ℤ, r^2 = b*c+n) ∧
      (∃ r : ℤ, r^2 = b*d+n) ∧ (∃ r : ℤ, r^2 = c*d+n)}.Finite
```

| Result | First route | Second route |
|---|---|---|
| Uniform bound on the count | `Dn.First.problem_1_7d` | `Dn.Second.problem_1_7d` |
| Finite set of ordered records | `Dn.First.finite` | `Dn.Second.finite` |
| Eventual exact count | `Dn.First.stabilizes` | `Dn.Second.stabilizes` |
| Expanded statement above | `Dn.First.finiteness_explicit` | `Dn.Second.finiteness_explicit` |
| Unordered four-element sets | `Dn.First.unordered` | `Dn.Second.unordered` |

`Consequences.lean` proves the last row in the modular project. For a
four-element set of positive integers, the increasing enumeration by
`Fin 4` supplies the three strict inequalities. Applying the pairwise
condition to distinct indices supplies all six witnesses. Its conclusion
is the finiteness of the following set.

```lean
{s : Finset ℤ | s.card = 4 ∧ (∀ x ∈ s, 0 < x) ∧
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ t : ℤ, t^2 = x*y+n}
```

The only hypothesis of each final result is that $n$ is nonsquare.
Negative integers are allowed. The six square witnesses may be zero.
The result gives no practical numerical cutoff or enumeration.

## Relationship to the manuscript

These are two formal derivations of the finiteness statement. They share
substantial mathematics. Some arguments differ from the manuscript.
The formal checks certify the Lean proofs and leave the prose of the
manuscript outside their scope.

### Common arithmetic and Theorem 7

* `Basic.lean`, `Counting.lean` and `Explicit.lean` specify the integer
  problem, counting equivalence and expanded target.
* The `Fiber` modules prove finiteness over a fixed triple through
  simultaneous approximation. The proof uses all three separate square
  conditions. The stronger auxiliary statement about all integral
  points on a cubic is unnecessary.
* `RegFinite.lean`, `Higher.lean`, `FixedAll.lean`, `PairJoin.lean` and
  `AffineEnd.lean` handle regular triples, descent, the fixed-pair case
  in a polynomial window and the final affine obstruction.
* `Dn.finite_slices` proves finiteness for every natural exponent.
  `Dn.theorem_seven` extends this to every real exponent $M$ in
  $d\le c^M$. The strict range $M>3$ is included.
  The original three parts of `SliceInputs` are also proved together as
  `Dn.slice_inputs` in `Consequences.lean`. The inputs are `finite_regular`,
  `bound_smallest`, and the union of `finite_pow_eleven` with `fixed_slices`.
  These do not use either route's final conclusion.
* `ThirdFinish.lean` proves $c\le(C_n b)^{360}$ and finiteness with
  two fixed distinct entries. This also supplies a positive lower bound
  for the second logarithmic level in the direction proof.

### First route

`Dn.theorem_eight` in `Dn/TheoremEight.lean` excludes every sequence
with $c\to\infty$ and $\log d/\log c\to\infty$ for each $n\ne0$.
Its equivalent polynomial upper bound, Theorem 7 and finiteness over
bounded third coordinates give the result.

The auxiliary functions use squared eigencomponents directly. For
$x^2=ad+n$, $y^2=bd+n$, $z^2=cd+n$, $U^2=ac$ and $V^2=bc$, the
scalar of column $(p,q)$ is
$(az-xU)^{2p}(bz-yV)^{2q}$. The monomial exponents are $2ip,2jq$.
The two centers are $(s+U)^2/n$ and $(t+V)^2/n$, with
$s^2=ac+n$ and $t^2=bc+n$. The positive square roots give the point
used for multiplicity. The estimates hold for all four conjugate choices.

1. `Anchor`, `DirectBox` and `DirectScales` give the integral system,
   a nonzero short solution, and a choice of scales that pays for the
   full exponentially growing denominator.
2. `ConjugateIntPower`, `ConjugateJet`, `DirectInt`, `DirectArch`,
   `DirectValue` and `DirectEnd` prove the jet congruences, bound
   all conjugates and use the trace of the square to force vanishing.
3. The `Euler`, `Mahler` and `FactorSelect` modules construct a nonzero
   determinant, control its order and height, and extract a smooth
   irreducible factor. `Strip` removes any common copies of this factor
   before discarding the columns that vanish on the curve.
4. `FunctionField`, `ConstantPowers`, `CurveDim`, `PowerDegree` and
   `GapDegree` give the differential-field and dimension argument.
   The separation estimate follows from simultaneous approximation
   and a degree count on the curve. No hypothetical valuations enter
   the final proof. `Direct`, `DirectMultiplicity` and `Exclusion`
   combine this with the determinant and resultant estimates.

The two sides of the multiplicity contradiction can be inspected in
`Dn.Box.vanishing` and `Dn.Box.sparse_order`. Write $A=2(i+j)Q$. For
each Taylor coefficient $J_{r,h}$ of total degree $r+h<4k$ at the two
centers, the proof considers the four sign choices of

$$
F(U,V)=\frac{n^{2(A+k)}}{c^{40k}} J_{r,h}(U,V).
$$

The equations imposing order $100k$ at $(1,1)$ give integrality in the
form $F(U,V)=e_0+e_1U+e_2V+e_3UV$ for the same four integers $e_i$
at all signs. The height bound includes the factor $|n|^{2(A+k)}$ and
gives $|F|<1/10$ at each sign. The sum of the four squares is a
nonnegative multiple of four smaller than four. Hence each coefficient
vanishes. This argument also works when the two radicals generate the
same field. The multiplicity bound rules out this order for a nonzero
family at the chosen scales.

`OriginalChart.lean` retains a conditional calculation for an alternative
choice of chart. Neither final statement uses its construction hypothesis.

### Second route

`SecondProof.lean` follows the limiting-direction split using $\log c$
as the normalizing height. This rescales every coordinate by the same
positive factor. `Directions`, `Terminal` and `InitialTie` give the
subtraction argument, the twist information and rational independence
along a persistent path. The file proves all three implications collected
in `Dn.Second.Cases` and applies them to the subsequence of an assumed
escaping sequence.

* In the persistent case, `IndependentCenters` separates the finitely
  many monomial weights in each fixed degree box. One monomial dominates.
  The bounded-degree relation in `DirectionCurve` gives a contradiction
  without restricting the family to a curve.
* The zero-coordinate and finite-tie branches use a common stronger
  estimate that also works without the restrictions on the direction.
  A first array gives bounded-degree smooth relations of arbitrarily
  small relative height. A second array is chosen after that degree
  is known. `DirectionLower`, `DirectionRestriction` and `DirectionFinite`
  force every such relation to have height exceeding a fixed positive
  power of $c$ in the sense of `Dn.Second.relation_lower_bound`.

The second proof derives `PolyUpper n` using `polyUpper_iff`. It does
not call `Dn.theorem_eight`, `Dn.polynomial_upper` or the first route's
final exclusion. In fact, `finite_obstruction` alone already rules out
every escaping sequence. The second proof reuses the auxiliary
polynomial, factor and restriction lemmas. In particular, it replaces
the separate strip, terminal and three-variable constructions in
Sections 15, 17 and 18. It is not a line-by-line formalization of every
intermediate lemma in Sections 10–18.

## Reproduction

For a quick check, look at the complete output of `#check` and
`#print axioms` for the two expanded statements in `verification.txt`.
To check the two files in this repository, run the following commands from the
directory containing the standalone proofs in a Lean 4.19.0 and mathlib v4.19.0 environment.

```sh
lake env lean -DwarningAsError=true FirstProof.lean
lake env lean -DwarningAsError=true SecondProof.lean
```

### Modular project

Download [DnLean.zip](Lean%20formalization%20/DnLean.zip) and extract it. Run the
following checks from the extracted `DnLean` directory.

The compiler and mathlib are pinned to Lean 4.19.0 and mathlib v4.19.0.
With those dependencies available locally, run from the project directory.

```sh
lake env python3 verify.py
```

The driver requires Python 3.9 or later and uses the standard library.
It builds all local proof modules in a fresh temporary directory, treats warnings as errors, checks
the transitive axiom dependencies, and runs a separate kernel replay.
Set `CHECK_WORKERS=1` for a sequential build. The project does not include
compiled objects. The pinned dependencies must already be present for
a fully offline run.

`Audit.lean` uses the transitive axiom collector on all kernel-safe
project declarations, including private lemmas and generated proof terms.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
`Replay.lean` sends the safe, nonpartial declarations back to the Lean
kernel in an environment initially containing only external imports.
It replays one module at a time, retaining the kernel environment and
resetting the elaborator's private-name index at module boundaries.
Repeated equation lemmas must have equal types, level parameters and
proof terms. Compiler-generated unsafe or partial runtime helpers are
excluded from the replay environment. It also checks
the required and excluded dependencies of the expanded statements.
The replay uses the same Lean kernel. It is an additional check of
the proof terms, with mathlib and Lean as the trusted dependencies.

For single-file use in an existing mathlib v4.19.0 environment, compile
the two files separately. They repeat shared declarations. To import the
two results together, use the modular entry files at the project root.

```sh
lake env lean -DwarningAsError=true standalone/FirstProof.lean
lake env lean -DwarningAsError=true standalone/SecondProof.lean
```

`python3 bundle.py` reproduces these editions from the modules.
The compiler and audit output is recorded in `verification.txt`.
`SHA256SUMS` lists the checksums of the files in the project. Verify them
with `sha256sum -c SHA256SUMS` from the directory containing this guide.
