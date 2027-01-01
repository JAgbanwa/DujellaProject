import D18.Domain

/-!
# Degenerate points on the conic

With a fixed pivot and parameter, a sufficiently large solution of the conic
cannot give a zero or repeated member in the three-root construction.
-/

namespace D18

private theorem nonnegNorm (x : R) : 0 ≤ norm x := by
  unfold norm
  linarith [sq_nonneg x.re, sq_nonneg x.im]

private theorem subNorm (x y : R) : norm (x-y) ≤ 2*(norm x + norm y) := by
  simp only [norm, R.sub_re, R.sub_im]
  linarith [sq_nonneg (x.re + y.re), sq_nonneg (x.im + y.im)]

private theorem squareNorm (x : R) : norm x ≤ norm (x*x) := by
  rw [norm_mul]
  have h := nonnegNorm x
  rcases eq_or_lt_of_le h with e | e
  · rw [← e]; decide
  · exact le_mul_of_one_le_right h (by omega)

/-- On the conic, one small squared coordinate bounds both coordinates. -/
private theorem conicNorm {x y L : R} (hq : x*x+x*y+y*y = L) :
    norm x + norm y ≤ 16*(norm L + norm (x*x)) := by
  have e : (2*y+x)*(2*y+x) = 4*L - 3*(x*x) := by rw [← hq]; ring
  have h := squareNorm (2*y+x)
  rw [e] at h
  have h1 := subNorm (4*L) (3*(x*x))
  have h2 := subNorm (2*y+x) x
  rw [norm_mul 4, norm_mul 3, show norm 4 = 16 by decide, show norm 3 = 9 by decide] at h1
  rw [add_sub_cancel_right, norm_mul 2, show norm 2 = 4 by decide] at h2
  linarith [squareNorm x, nonnegNorm (x*x)]

/-- When two squared coordinates coincide the conic takes value `x²` or `3x²`. -/
private theorem collisionNorm {x y L : R} (hq : x*x+x*y+y*y = L)
    (he : x*x = y*y) : norm (x*x) ≤ norm L := by
  have hz : (x-y)*(x+y) = 0 := by linear_combination he
  rcases mul_eq_zero.mp hz with hz | hz
  · have hy : y = x := (sub_eq_zero.mp hz).symm
    have e : L = 3*(x*x) := by rw [← hq, hy]; ring
    rw [e, norm_mul 3, show norm 3 = 9 by decide]
    linarith [nonnegNorm (x*x)]
  · have hy : y = -x := by linear_combination hz
    have e : L = x*x := by rw [← hq, hy]; ring
    rw [e]

/-- Every failure of nonzero, distinct members forces a uniform bound
on the two conic coordinates. -/
theorem degenerate_bound {n a b c d x y L : R} (ha : a ≠ 0)
    (hx : x*x = a*b+n) (hy : y*y = a*c+n) (hz : (x+y)*(x+y) = a*d+n)
    (hq : x*x+x*y+y*y = L) (h : ¬ Valid a b c d) :
    norm x + norm y ≤ 1000*(norm L + norm (a*a+n) + norm n + 1) := by
  have hq' : y*y+y*x+x*x = L := by rw [← hq]; ring
  have hqx : x*x+x*(-(x+y))+(-(x+y))*(-(x+y)) = L := by rw [← hq]; ring
  have hqy : y*y+y*(-(x+y))+(-(x+y))*(-(x+y)) = L := by rw [← hq]; ring
  have hqz : (x+y)*(x+y)+(x+y)*(-x)+(-x)*(-x) = L := by rw [← hq]; ring
  have bx := conicNorm hq
  have by' := conicNorm hq'
  have bz : norm x + norm y ≤ 48*(norm L + norm ((x+y)*(x+y))) := by
    have f := conicNorm hqz
    have e : norm (-x) = norm x := by simp [norm]
    rw [e] at f
    have g := subNorm (x+y) x
    rw [add_sub_cancel_left] at g
    linarith [nonnegNorm (x+y)]
  have l0 := nonnegNorm L
  have n0 := nonnegNorm n
  have a0 := nonnegNorm (a*a+n)
  by_contra hb
  apply h
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    rw [e, mul_zero, zero_add] at hx
    rw [hx] at bx
    omega
  · intro e
    rw [e, mul_zero, zero_add] at hy
    rw [hy] at by'
    omega
  · intro e
    rw [e, mul_zero, zero_add] at hz
    rw [hz] at bz
    omega
  · intro e
    rw [← e] at hx
    rw [hx] at bx
    omega
  · intro e
    rw [← e] at hy
    rw [hy] at by'
    omega
  · intro e
    rw [← e] at hz
    rw [hz] at bz
    omega
  · intro e
    have f := collisionNorm hq (by rw [hx, hy, e])
    omega
  · intro e
    have f := collisionNorm hqx (by rw [neg_mul_neg, hx, hz, e])
    omega
  · intro e
    have f := collisionNorm hqy (by rw [neg_mul_neg, hy, hz, e])
    omega

end D18
