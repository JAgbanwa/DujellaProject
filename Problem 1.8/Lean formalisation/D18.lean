import D18.PowerArgument
import D18.Pell
import D18.Recovery
import D18.Classification

/-! # Problem 1.8 — public interface and checked examples -/
namespace D18

/-- The example printed on page 2, using the three roots at the unit. -/
theorem first_example :
    Quad 8 1 ⟨-183,-100⟩ ⟨-36,160⟩ ⟨209,-60⟩ := by
  have hw : ConicWitness 8 1 ⟨-183,-100⟩ ⟨-36,160⟩ ⟨209,-60⟩ := by
    refine ⟨?_,⟨5,-10⟩,⟨10,8⟩,⟨214,-60⟩,?_⟩
    · unfold Valid
      decide
    · decide
  exact hw.quad

/-- One successful residual input, by explicit witness. -/
theorem residual_example : Quad ⟨5,6⟩ ⟨3,1⟩ ⟨0,-2⟩ ⟨9,-1⟩ ⟨15,-7⟩ := by
  refine ⟨?_, ⟨3,?_⟩, ⟨⟨6,1⟩,?_⟩, ⟨8,?_⟩, ⟨⟨3,-2⟩,?_⟩,
    ⟨⟨3,-4⟩,?_⟩, ⟨⟨12,-3⟩,?_⟩⟩
  · unfold Valid
    decide
  all_goals decide

theorem small_disk_empty : ¬ BoundedQuad 2 3 := by
  rw [← search_iff]
  decide

theorem next_disk_nonempty : BoundedQuad 2 4 := (search_iff _ _).mp (by decide)

end D18
