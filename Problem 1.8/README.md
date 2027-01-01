# Problem 1.8 · Diophantine quadruples over ℤ[√−2]

Which elements $z$ of $R=\mathbb Z[\sqrt{-2}]$ admit four distinct nonzero
elements such that the product of each pair plus $z$ is a square in $R$?
Zero counts as a square.

[Read the consolidated manuscript](Problem18.pdf) ·
[LaTeX source](Problem18.tex) ·
[Single-file Lean proof](Lean%20formalisation/Single%20file/Problem18.lean) ·
[Build instructions](Lean%20formalisation/Single%20file/README.md)

## Result

*An effective criterion for $D(n)$-quadruples in $\mathbb Z[\sqrt{-2}]$*
gives a terminating yes-or-no test for every input. The paper uses $n$ for $z$.
Theorems `D18.decideQuad_iff` and `D18.decideQuad_false` prove correctness
in both directions.

The test first uses congruence obstructions and explicit constructions.
For the remaining inputs it bounds the third member using the uniform power
estimate and effective varying-triple descent. The extension estimate
bounds the fourth. A finite search then decides existence. The bounds are
very large. The manuscript does not tabulate the answers on the infinite
residual classes or evaluate the full cutoff.

## Reproducing the proof

The manuscript links to declarations at the
[verified revision](https://github.com/JAgbanwa/DujellaProject/tree/e8dd988a2f1d12096efde14cf50d106de74380b7/Problem%201.8/Lean%20formalisation/Single%20file).
Appendix A gives the theorem index and verification instructions.
The final comments of [Problem18.tex](Problem18.tex) contain two extractable
checks for the finite-set formulation and Lean kernel replay.
The [verification transcript](Lean%20formalisation/Single%20file/verification.txt)
contains the principal theorem types and axiom checks.

From the repository root, with Git, Bash and elan installed, run

```sh
cd 'Problem 1.8/Lean formalisation/Single file'
bash verify.sh --fresh
```

To build the manuscript, run `pdflatex Problem18.tex` in the
`Problem 1.8` directory until cross-references stabilise. The source
contains the bibliography and needs no external figures.

## Earlier drafts and numerical checks

The [height draft](Problem_1_8_Height_Algorithm.pdf),
[its source](Sources/height.tex),
[source archive](Problem_1_8_Height_Sources.zip) and
[uniform power note](Lean%20formalisation/UniformPower.pdf)
document earlier stages of the argument. Use the consolidated manuscript
and single-file Lean project for the final proof.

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
