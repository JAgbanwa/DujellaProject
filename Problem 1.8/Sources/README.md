# Problem 1.8 — a proposed effective criterion

The manuscript in height.tex treats the ring of integers of Q(sqrt(-2)).
Write w = sqrt(-2). The programs display x + y w as (x,y). Zero is allowed
as a square. All four entries must be distinct and nonzero.

## What the proof claims

1. A fixed nonsquare can admit infinitely many quadruples. The parameter
   8 gives an example. Page 2 describes a finite test for the exceptional conic.
2. Part I bounds the largest modulus by a fixed power of the third entry
   in the ordering A <= B <= C <= D, where the base of the power is C.
   The assertion applies above the threshold in Proposition 1.
3. Part II proposes a terminating sequence of real feasibility tests bounding
   C when D <= C^M, outside the conic family. Pages 10 and 27 specify the tests.
4. An effective S-unit equation theorem bounds the extension of each of the
   resulting finitely many triples. Page 26 gives the search radius and finite
   graph criterion. The argument does not assume abc.

This is a research draft for mathematical review. No formal verification of
the new proof is claimed. The code checks selected algebra, handles the conic
test and evaluates the graph for supplied radii. It does not implement the
full quantifier elimination or the number-field S-unit computations. The
global bound has not been evaluated. In particular the 159 parameters in
residual.csv have not been settled by these tests.

## Reproduce the finite checks

Use Python 3 with SymPy and assertions enabled. Run in the extracted folder.

    python conic.py
    python verify.py
    python graph.py

The reference output is in checks.txt. SymPy supplies split-prime and integer
factorization for the general conic test. The square checks and graph score
use exact integer operations. The run of conic.py verifies all six products for
the first 100 iterates at 8, three example orbit searches, and the exclusion of
family (1) at the 159 representatives (315 with conjugates). The other checks
are algebraic identities, finite ranges of Pell indices and a graph comparison
with direct enumeration.

## Individual tests

    python conic.py 8 0
    python conic.py 44 12
    python graph.py 8 0 10

For nonzero parameters the first program returns a witness from the conic
or proves absence from that family only. The graph program takes a modulus
radius as its third argument and counts unordered quadruples in that disk.
The disk grows quadratically with radius. Its graph construction tests all
unordered pairs of vertices.

The residual CSV is the earlier search output with columns A, B and norm
for z = A + B w. Its role here is only to define a finite test set.
No assumption that these are all exceptions enters the proof.

## Typesetting

Use pdfLaTeX with the standard geometry, AMS, mathpazo, microtype, booktabs
and xcolor packages, then Python with pypdf and reportlab.

    pdflatex -halt-on-error height.tex
    python finish.py

The second command adds running titles, page numbers and PDF bookmarks.
The paper credits the supplied manuscript by J. Agbanwa as the source for
the positive-integer method. The square-root scale on page 19 of that
manuscript is also the scale used here.
