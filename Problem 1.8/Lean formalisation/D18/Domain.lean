import D18.Basic

/-! Cancellation in the coordinate ring follows from the positive definite norm. -/
namespace D18

theorem norm_eq_zero_iff (z : R) : norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold norm at h
    apply R.ext
    · simp only [R.zero_re]
      nlinarith [sq_nonneg z.im]
    · simp only [R.zero_im]
      nlinarith [sq_nonneg z.re]
  · rintro rfl
    rfl

instance : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have e := (norm_eq_zero_iff (x*y)).2 h
    rw [norm_mul, mul_eq_zero, norm_eq_zero_iff, norm_eq_zero_iff] at e
    exact e

instance : IsDomain R := NoZeroDivisors.to_isDomain R

end D18
