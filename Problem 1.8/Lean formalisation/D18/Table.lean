import D18.Divisors

/-! The 11 by 9 table for the construction from two regular triples.
Coordinates are in the basis 1, √(-2). -/
namespace D18

def tableP : List R :=
  [⟨1,0⟩, ⟨1,1⟩, ⟨1,-1⟩, ⟨0,1⟩, ⟨-2,1⟩, ⟨2,1⟩, ⟨0,3⟩,
   ⟨2,0⟩, ⟨2,2⟩, ⟨2,-2⟩, ⟨6,0⟩]

def tableA : List R :=
  [⟨1,0⟩, ⟨0,1⟩, ⟨2,0⟩, ⟨0,2⟩, ⟨4,0⟩, ⟨1,1⟩, ⟨1,-1⟩, ⟨-2,1⟩, ⟨2,1⟩]

def table : List (R × R) := tableP.product tableA

theorem table_ne {p a : R} (h : (p,a) ∈ table) : p ≠ 0 ∧ a ≠ 0 := by
  have H : ∀ q ∈ table, q.1 ≠ 0 ∧ q.2 ≠ 0 := by decide
  exact H _ h

end D18
