# Uniform power bound over ℤ[√−2]

[Written proof](UniformPower.pdf) · [LaTeX source](UniformPower.tex) · [Modular theorem](D18/PowerArgument.lean) · [Single-file version](Single%20file/Problem18.lean)

## Statement and status

Let $N(x+y\sqrt{-2})=x^2+2y^2$. For $n\ne 0$, let $a,b,c,d$ be a
$D(n)$-quadruple ordered by increasing norm. The written proof uses

$$M=10^{1000},\qquad T(n)=(18+2N(n))^M.$$

It gives $N(d)\le N(c)^M$ whenever $N(c)>T(n)$. This uses the same
squared norm and strict cutoff as `D18.PowerBound`. The conversion follows
from $(3+|n|)^2\le 18+2N(n)$. The proof uses no abc hypothesis.

**The Lean verification is partial.** The missing assertion is the existence
of the auxiliary construction for every possible counterexample. Both builds
use the same ring and the same predicate as the classifier. In particular,
the exact unconditional target remains

```lean
∀ n : D18.R, n ≠ 0 →
  D18.PowerBound n (D18.Uniform.threshold n D18.Uniform.exponent)
    D18.Uniform.exponent
```

The current theorem `D18.Uniform.power_of_construction` has the additional
argument

```lean
build : ∀ p : D18.Uniform.Regime n, Nonempty (D18.Uniform.Construction p)
```

This argument is a mathematical obligation. No instance of it is asserted
by the audit. A proof of `exclude_construction` shows how those data yield
a contradiction. The implication alone does not exclude a counterexample.

For $n=0$, `D18.Uniform.zero_exception` proves that *every* choice of
threshold and exponent fails. Its examples are quadruples of distinct squares.

## How to follow the Lean argument

Each name below is relative to the `D18` namespace. The sections refer to
the eleven-page written proof. The same declarations can be found by name
in the single file.

| Sections | Checked steps | Where to read |
| --- | --- | --- |
| 1–3 | `Uniform.regime_of_failure` takes a violation of the norm inequality and constructs both Pell coordinates, choices of signs, integer balancing indices, and scales $H,L,m,k,J$. | [Regime](D18/Regime.lean) |
| 1, 4–5 | Square-class bounds, independent powers of the centers, clearing square-root series, divisibility of translated Taylor coefficients, and vanishing under a size estimate. | [UniformPower](D18/UniformPower.lean) |
| 3 | The indexing of even powers, the dimensions, the integral pigeonhole argument and the coefficient bound for a nonzero kernel vector. | [AuxLinear](D18/AuxLinear.lean) |
| 3–5 | `Uniform.Regime.solve` and `Uniform.Regime.vanish` specialise the linear algebra and Taylor lemmas to the constants arising from the same quadruple. | [ReductionPower](D18/ReductionPower.lean) |
| 6–7 | Given the product and coefficient bounds, `Uniform.select_auto` computes the order argument on the product, selects a small prime factor and proves smoothness at the center. | [Select](D18/Select.lean), [UniformPower](D18/UniformPower.lean) |
| 7 | A smooth equation yields a unique polynomial graph modulo any prescribed positive power of $X-u_0$, with degree less than the precision. | [Graph](D18/Graph.lean) |
| 8 | `Width.monomial_bound` derives the exponent inequality from the generic fibers and the Bézout cardinality bound supplied to it. | [UniformPower](D18/UniformPower.lean) |
| 9–10 | The chain rule and the tangent recurrence propagate order along a finite graph. The adjugate and Sylvester determinant bounds then give the final contradiction. | [GraphRows](D18/GraphRows.lean), [Graph](D18/Graph.lean) |
| 10 | `Uniform.Restriction.on_graph` discards multiples of the selected factor on the graph. `Uniform.exclude_product` combines selection, smoothness and the final determinant. | [PowerArgument](D18/PowerArgument.lean) |

## What remains to formalise

The outstanding work can be read directly in the fields of the following
structures.

1. `Construction` needs the actual coefficient table from the free algebra of Sections 2–3 and its entry bound. The proof of a small kernel vector applies to any table satisfying that bound.
2. `Regime.Expansion` needs the Taylor terms after removal of common factors, their denominator conditions, and the analytic estimate on the two disks. `Transfer.change` and `Transfer.differentiate` require the change to Laurent coordinates and the first determinant with the stated order.
3. `ProductData` requires the factorisation and degree and height estimates, including the sum of factor heights. `Transfer.restriction` requires the actual retained columns, the divisibility of the discarded terms, nondivisibility of the tangent determinant and its two size bounds. The generic-fiber construction, Bézout bound and Wronskian independence in the paper have not all been formalised.

The new theorem `Uniform.complete_from_construction` passes the resulting
power estimate into the original classifier. Its other hypotheses are
effective descent at $M$ and an extension bound on triples through
$\max(T(n),H)$. The uniform power estimate alone does not settle Problem 1.8.

## Check the exact dependencies

Follow the [modular build instructions](README.md#quick-start) first.
Then run this in the directory containing `D18.lean`.

```bash
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import D18
#print D18.PowerBound
#print D18.Uniform.Construction
#print D18.Uniform.Transfer
#print D18.Uniform.Restriction
#check D18.Uniform.regime_of_failure
#check D18.Uniform.power_of_construction
#check D18.Uniform.complete_from_construction
#print axioms D18.Uniform.power_of_construction
LEAN
```

For the [single-file project](Single%20file/README.md), run the same check
from its own directory after building, changing the import to
`import Problem18`. The theorem type displays the hypotheses. The axiom
report lists the foundational axioms used to prove that type.
