import D18.Candidates
import D18.Fallback
import D18.Regular
import D18.Table
import D18.Obstructions

/-! # Handling every algebraic collision in the fixed table

The finite check runs over roots of the collision equations. This avoids
testing every lattice point in a large disk. -/
namespace D18

instance (n : R) : Decidable (Admissible n) := by
  unfold Admissible
  infer_instance

instance (n : R) : Decidable (ResidualInput n) := by
  unfold ResidualInput
  infer_instance

private def covered (n : R) : Bool :=
  if Admissible n then if ResidualInput n then true else fallback n else true

set_option maxHeartbeats 3200000 in
private theorem check_all_collisions :
    (table.all fun pa => (collisions pa.1 pa.2).all covered) = true := by
  decide +kernel

theorem collision_resolved {n p a : R} (ht : (p,a) ∈ table)
    (hc : Collision p a n) (ha : Admissible n) (hn : ¬ ResidualInput n) :
    ∃ a b c d, Quad n a b c d := by
  have h := List.all_eq_true.mp check_all_collisions (p,a) ht
  have ok := List.all_eq_true.mp h n (mem_collisions hc)
  apply fallback_sound
  simpa only [covered, if_pos ha, if_neg hn] using ok

end D18
