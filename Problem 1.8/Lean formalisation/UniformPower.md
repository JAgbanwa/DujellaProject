# Uniform power bound over ℤ[√−2]

[Written proof](UniformPower.pdf) · [LaTeX source](UniformPower.tex) · [Modular theorem](D18/PowerArgument.lean) · [Single-file version](Single%20file/Problem18.lean)

## Statement and status

Let $N(x+y\sqrt{-2})=x^2+2y^2$. For $n\ne 0$, let $a,b,c,d$ be a
$D(n)$-quadruple ordered by increasing norm. The written proof uses

$$M=10^{1000},\qquad T(n)=(18+2N(n))^M.$$

It gives $N(d)\le N(c)^M$ whenever $N(c)>T(n)$. This uses the same
squared norm and strict cutoff as `D18.PowerBound`. The conversion follows
from $(3+|n|)^2\le 18+2N(n)$. The proof uses no abc hypothesis.

**The [single-file project](Single%20file/README.md) proves the estimate
unconditionally.** The [build transcript](Single%20file/verification.txt)
includes the exact type and axiom dependencies. The theorem is

```lean
D18.Uniform.power_bound {n : D18.R} (hn : n ≠ 0) :
  D18.PowerBound n (D18.Uniform.threshold n D18.Uniform.exponent)
    D18.Uniform.exponent
```

The earlier modular theorem `D18.Uniform.power_of_construction` has the argument

```lean
build : ∀ p : D18.Uniform.Regime n, Nonempty (D18.Uniform.Construction p)
```

In the single file, `D18.Uniform.construction_exists` supplies this argument.
The independent proof of `D18.Uniform.regime_empty` excludes every possible
input to the record. The original interface is unchanged.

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

## How the single file finishes the argument

The [single source](Single%20file/Problem18.lean) adds a direct proof
based on the integer auxiliary polynomials of Problem 1.7(d). The following
steps are specific to the single-file build.

| Declaration | What it proves |
| --- | --- |
| `D18.Uniform.Regime.auxiliary` | A nonzero integer family with simultaneous order $100k$ at $(1,1)$ for both coordinate systems, using indices in $[0,10^8]^2$. |
| `Dn.Anchor.arch` | Bounds for both signs of each radical with one common choice of the square root of $cd+n$. |
| `Dn.Box.vanishing` | A weighted translate of that family has order at least $4k$ at the balancing centers. The proof uses integrality and estimates at all four choices of signs. |
| `D18.Uniform.Regime.hInv` | An integer polynomial relation persists under inversion of the second center. |
| `Dn.Box.sparse_order` | The translated family cannot have order $4k$. The proof selects a smooth factor, restricts to its graph and uses a nonvanishing determinant and a resultant estimate. |
| `D18.Uniform.regime_empty` | Applies the two incompatible order results to the same family. All numerical hypotheses are proved from the data of the regime. |

The paper's free-algebra table and its particular transfer maps are not
constructed field by field. The independent contradiction gives the whole
record by elimination of the impossible input. This proves the requested
statement without making a new arithmetic assumption. The single file
also proves the complex-modulus form in `D18.Uniform.power_bound_complex`.

`D18.Uniform.complete_after_power` still requires effective descent at $M$
and an effective extension bound on triples through $\max(T(n),H)$.
The uniform power estimate alone does not settle Problem 1.8.

## Check the exact dependencies

Follow the [single-file instructions](Single%20file/README.md) first.
Then run this in the directory containing `Problem18.lean`.

```bash
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Problem18
#print D18.PowerBound
#print D18.Uniform.Construction
#print D18.Uniform.construction
#check D18.Uniform.regime_empty
#check D18.Uniform.construction_exists
#check D18.Uniform.power_bound
#check D18.Uniform.power_bound_complex
#check D18.Uniform.power_bound_iff
#check D18.Uniform.complete_after_power
#print axioms D18.Uniform.regime_empty
#print axioms D18.Uniform.power_bound
LEAN
```

The theorem types display the hypotheses. The axiom report lists the
foundational axioms used to prove each statement. For the separate modular
project, follow its [build instructions](README.md#quick-start) and inspect
`D18.Uniform.power_of_construction` after importing `D18`.
