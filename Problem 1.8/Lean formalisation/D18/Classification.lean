import D18.CollisionCheck
import D18.Cover
import D18.Bounds

/-!
# Unconditional classification outside the residual set

The executable partial classifier reports 'none' for an inconclusive
bounded search. The final theorem makes the additional height hypotheses
required to turn that case into a proof of nonexistence explicit.
-/

namespace D18

theorem HasQuad.admissible {n : R} (h : HasQuad n) : Admissible n := by
  obtain ⟨_,_,_,_,hq⟩ := h
  exact hq.admissible

/-- Global existence is equivalent to the two modular tests away from
the three residual progressions and the five isolated values. -/
theorem outside_residual_iff {n : R} (hr : ¬ ResidualInput n) :
    HasQuad n ↔ Admissible n := by
  refine ⟨HasQuad.admissible, ?_⟩
  intro ha
  by_cases hn : Square n
  · exact square_exists hn
  obtain ⟨p,a,r,b,ht,he,hb⟩ := table_cover ha hr
  obtain ⟨hp,hpa⟩ := table_ne ht
  rcases regular_or_collision hp hpa he hb hn with hq | hc
  · exact ⟨_,_,_,_,hq⟩
  · exact collision_resolved ht hc ha hr

/-- An exact criterion for every input. Only the residual case retains
three unbounded variables. Each individual list is effectively finite. -/
theorem global_iff (n : R) :
    HasQuad n ↔ Admissible n ∧
      (¬ ResidualInput n ∨ ∃ x y t : R, n ∈ generate x y t) := by
  refine ⟨fun h => ⟨h.admissible, Or.inr ((exists_quad_iff_generate n).mp h)⟩, ?_⟩
  rintro ⟨ha, hr | hg⟩
  · exact (outside_residual_iff hr).mpr ha
  · exact (exists_quad_iff_generate n).mpr hg

/-- Three possible results. 'none' certifies only the absence of a witness
inside the supplied norm disk. -/
def classify (n : R) (N : ℕ) : Option Bool :=
  if ¬ Admissible n then some false
  else if ¬ ResidualInput n then some true
  else if search n N then some true else none

theorem classify_yes {n : R} {N : ℕ} (h : classify n N = some true) :
    HasQuad n := by
  unfold classify at h
  split at h
  · contradiction
  · rename_i h₁
    split at h
    · rename_i h₂
      exact (outside_residual_iff h₂).mpr (of_not_not h₁)
    · split at h
      · rename_i h₃
        exact ((search_iff n N).mp h₃).exists_quad
      · contradiction

theorem classify_no {n : R} {N : ℕ} (h : classify n N = some false) :
    ¬ HasQuad n := by
  by_cases ha : Admissible n
  · unfold classify at h
    simp only [not_true_eq_false, ha, if_false] at h
    split at h
    · contradiction
    · split at h <;> contradiction
  exact fun hp => ha hp.admissible

theorem classify_unknown_iff (n : R) (N : ℕ) :
    classify n N = none ↔ Admissible n ∧ ResidualInput n ∧ ¬ BoundedQuad n N := by
  by_cases ha : Admissible n
  · by_cases hr : ResidualInput n
    · simp [classify, ha, hr, search_iff]
    · simp [classify, ha, hr]
  · simp [classify, ha]

/-- For any supplied norm cutoff, its negative result is valid for residual
inputs if the three height statements below have been established. -/
theorem complete_with_estimates (n : R) (T M H N : ℕ)
    (bounds : ResidualInput n →
      PowerBound n T M ∧ DescentBound n M H ∧ ExtensionBound n (max T H) N) :
    classify n N = some true ↔ HasQuad n := by
  refine ⟨classify_yes, fun h => ?_⟩
  have ha := h.admissible
  by_cases hr : ResidualInput n
  · obtain ⟨hp,hd,he⟩ := bounds hr
    have hs := (residual_search_iff hr hp hd he).mpr h
    simp [classify, ha, hr, hs]
  · simp [classify, ha, hr]

end D18
