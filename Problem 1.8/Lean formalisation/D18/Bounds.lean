import D18.ConicSearch
import D18.Squares

/-! # The logical interface to the height argument

The three estimates in this file are predicates. They are hypotheses of
the conditional theorem, never axioms. Norm bounds here are squared radii.
-/
namespace D18

def HasQuad (n : R) : Prop := ∃ a b c d, Quad n a b c d

def Sorted (a b c d : R) : Prop :=
  norm a ≤ norm b ∧ norm b ≤ norm c ∧ norm c ≤ norm d

private theorem cmp12 {n a b c d : R} (h : Quad n a b c d) :
    Quad n b a c d := by
  simpa only [Quad, Valid, mul_comm, ne_comm, and_comm, and_left_comm, and_assoc] using h

private theorem cmp23 {n a b c d : R} (h : Quad n a b c d) :
    Quad n a c b d := by
  simpa only [Quad, Valid, mul_comm, ne_comm, and_comm, and_left_comm, and_assoc] using h

private theorem cmp34 {n a b c d : R} (h : Quad n a b c d) :
    Quad n a b d c := by
  simpa only [Quad, Valid, mul_comm, ne_comm, and_comm, and_left_comm, and_assoc] using h

private theorem finishSort {n a b c d : R} (h : Quad n a b c d)
    (ac : norm a ≤ norm c) (bc : norm b ≤ norm c) (cd : norm c ≤ norm d) :
    ∃ a b c d, Quad n a b c d ∧ Sorted a b c d := by
  rcases le_total (norm a) (norm b) with ab|ba
  · exact ⟨a,b,c,d,h,ab,bc,cd⟩
  · exact ⟨b,a,c,d,cmp12 h,ba,ac,cd⟩

private theorem insertThird {n a b c d : R} (h : Quad n a b c d)
    (ab : norm a ≤ norm b) (bd : norm b ≤ norm d) (cd : norm c ≤ norm d) :
    ∃ a b c d, Quad n a b c d ∧ Sorted a b c d := by
  rcases le_total (norm b) (norm c) with bc|cb
  · exact finishSort h (ab.trans bc) bc cd
  · exact finishSort (cmp23 h) ab cb bd

private theorem lastFixed {n a b c d : R} (h : Quad n a b c d)
    (ad : norm a ≤ norm d) (bd : norm b ≤ norm d) (cd : norm c ≤ norm d) :
    ∃ a b c d, Quad n a b c d ∧ Sorted a b c d := by
  rcases le_total (norm a) (norm b) with ab|ba
  · exact insertThird h ab bd cd
  · exact insertThird (cmp12 h) ba ad cd

private theorem firstThree {n a b c d : R} (h : Quad n a b c d)
    (ac : norm a ≤ norm c) (bc : norm b ≤ norm c) :
    ∃ a b c d, Quad n a b c d ∧ Sorted a b c d := by
  rcases le_total (norm c) (norm d) with cd|dc
  · exact lastFixed h (ac.trans cd) (bc.trans cd) cd
  · exact lastFixed (cmp34 h) ac bc dc

private theorem firstTwo {n a b c d : R} (h : Quad n a b c d)
    (ab : norm a ≤ norm b) :
    ∃ a b c d, Quad n a b c d ∧ Sorted a b c d := by
  rcases le_total (norm b) (norm c) with bc|cb
  · exact firstThree h (ab.trans bc) bc
  · exact firstThree (cmp23 h) ab cb

theorem HasQuad.sorted {n : R} (h : HasQuad n) :
    ∃ a b c d, Quad n a b c d ∧ Sorted a b c d := by
  obtain ⟨a,b,c,d,hq⟩ := h
  rcases le_total (norm a) (norm b) with ab|ba
  · exact firstTwo hq ab
  · exact firstTwo (cmp12 hq) ba

/-- Part I, stated for a fixed input with threshold T and exponent M. -/
def PowerBound (n : R) (T M : ℕ) : Prop :=
  ∀ a b c d, Quad n a b c d → Sorted a b c d →
    (T : ℤ) < norm c → norm d ≤ norm c ^ M

/-- Part II, in its specialization to inputs having no conic witness. -/
def DescentBound (n : R) (M H : ℕ) : Prop :=
  ¬ Square n → ¬ HasConic n →
    ∀ a b c d, Quad n a b c d → Sorted a b c d →
      norm d ≤ norm c ^ M → norm c ≤ H

/-- Upper bound for all extensions of the finite list of first triples. -/
def ExtensionBound (n : R) (C N : ℕ) : Prop :=
  ∀ a b c d, Quad n a b c d → Sorted a b c d → norm c ≤ C → norm d ≤ N

theorem assemble_bound {n : R} {T M H N : ℕ}
    (hn : ¬ Square n) (hc : ¬ HasConic n)
    (power : PowerBound n T M) (descent : DescentBound n M H)
    (extend : ExtensionBound n (max T H) N) (hex : HasQuad n) :
    BoundedQuad n N := by
  obtain ⟨a,b,c,d,hq,hs⟩ := hex.sorted
  have hc' : norm c ≤ (↑(max T H) : ℤ) := by
    rcases le_or_gt (norm c) (T : ℤ) with h|h
    · omega
    · have hsmall := descent hn hc a b c d hq hs (power a b c d hq hs h)
      omega
  have hd := extend a b c d hq hs hc'
  obtain ⟨hab,hbc,hcd⟩ := hs
  exact ⟨a,b,c,d,hab.trans (hbc.trans (hcd.trans hd)),hbc.trans (hcd.trans hd),
    hcd.trans hd,hd,hq⟩

theorem residual_search_iff {n : R} {T M H N : ℕ} (h : ResidualInput n)
    (power : PowerBound n T M) (descent : DescentBound n M H)
    (extend : ExtensionBound n (max T H) N) :
    search n N = true ↔ HasQuad n :=
  search_iff_of_bound n N
    (assemble_bound h.not_square (residual_no_conic h) power descent extend)

end D18
