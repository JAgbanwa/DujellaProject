# Problem 1.8 · Diophantine quadruples over ℤ[√−2]

Which elements $z$ of $R=\mathbb Z[\sqrt{-2}]$ admit four distinct nonzero
elements such that the product of each pair plus $z$ is a square in $R$?
Zero counts as a square.

[Read the 27-page research draft](Problem_1_8_Height_Algorithm.pdf) ·
[Browse the LaTeX source](Sources/height.tex) ·
[Download the original source archive](Problem_1_8_Height_Sources.zip)

## Results and scope

The manuscript proposes a terminating test for each input $z$. Its distinction
between a bound for one witness and a bound for every witness is essential.
The nonsquare parameter $8$ has quadruples with arbitrarily large entries.
For $w=\sqrt{-2}$ one example is

$$
\{1,\ -183-100w,\ -36+160w,\ 209-60w\}.
$$

The draft gives a separate orbit test for the exceptional conic, a proposed
power bound and descent for the remaining quadruples, and a final reduction
to effective S-unit bounds. The argument does not assume the abc conjecture.
The general termination argument is a research proposal awaiting review.
The global search radius has not been evaluated. The exclusion of the
exceptional conic for the 159 representatives in the data does not rule
out other witnesses for those inputs.

## Reproducing the numerical checks

The [Sources directory](Sources/) contains the extracted files from the
original archive. From the repository root, with Python 3 and SymPy installed,
run the following commands.

```sh
cd 'Problem 1.8/Sources'
python3 conic.py
python3 verify.py
python3 graph.py
```

See the [reference output](Sources/checks.txt) and the
[guide to the scripts](Sources/README.md). Python takes a modulus radius.
A pair of integers denotes the real coefficient and the coefficient of $w$.

## Lean formalisation

[Uniform power bound](Lean%20formalisation/UniformPower.pdf) ·
[Section-by-section Lean status](Lean%20formalisation/UniformPower.md) ·
[Single-file project](Lean%20formalisation/Single%20file/README.md)

The [single-file Lean proof](Lean%20formalisation/Single%20file/Problem18.lean)
proves the uniform power bound for every nonzero parameter with $M=10^{1000}$.
Its [verification log](Lean%20formalisation/Single%20file/verification.txt)
includes the theorem types and axiom audit. The unrestricted classifier
still requires effective varying-triple descent and extension bounds.

[Proofs and detailed verification instructions](Lean%20formalisation/README.md) ·
[Build and axiom audit](Lean%20formalisation/verification.txt)

Lean verifies the classification outside the three residual progressions
and five isolated inputs. It also checks the exact divisor parametrization,
the decision procedure for the exceptional conic, unboundedness at 8 and
the finite search. The final reduction for residual parameters has explicit
height hypotheses. A successful build does not prove those estimates.
See [the classification statements](Lean%20formalisation/D18/Classification.lean)
and [the assumptions on heights](Lean%20formalisation/D18/Bounds.lean).
