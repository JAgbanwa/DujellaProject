import D18.Basic

/-!
# An unbounded family of D(8) quadruples

Multiplication by 5 + 2√6 produces solutions of the Pell equation. Each
solution gives a point on the conic used by `unitConic`. The real parts
of the resulting entries separate them and give a lower bound for the norm.
-/

namespace D18

/-- The parameter 8 is not a square in ℤ[√−2]. -/
theorem eight_not_square : ¬ Square 8 := by
  rintro ⟨⟨p, q⟩, h⟩
  have hr := congrArg R.re h
  have hi := congrArg R.im h
  simp at hr hi
  have hpq : p * q = 0 := by linarith
  rcases mul_eq_zero.mp hpq with rfl | rfl
  · nlinarith [sq_nonneg q]
  · have hs : p ≤ -3 ∨ (-2 ≤ p ∧ p ≤ 2) ∨ 3 ≤ p := by omega
    rcases hs with h | ⟨h, h'⟩ | h <;> nlinarith

/-- Pell solutions with arbitrarily large second coordinate. -/
theorem pell (k : ℕ) : ∃ u v : ℤ, 1 ≤ u ∧ (k : ℤ) ≤ v ∧ u^2 - 6*v^2 = 1 := by
  induction k with
  | zero => exact ⟨1, 0, by norm_num⟩
  | succ k ih =>
    obtain ⟨u, v, hu, hv, he⟩ := ih
    refine ⟨5*u + 12*v, 2*u + 5*v, by omega, by omega, ?_⟩
    linear_combination he

/-- The norm of the last entry of a D(8) quadruple can exceed any bound. -/
theorem eight_unbounded (H : ℤ) : ∃ a b c d : R, Quad 8 a b c d ∧ H < norm d := by
  obtain ⟨u, v, _, hv, he⟩ := pell (H.toNat + 1)
  let x : R := ⟨u, -5*v⟩
  let y : R := ⟨2*u, 4*v⟩
  let b := x*x-8
  let c := y*y-8
  let d := (x+y)*(x+y)-8
  have hq : x*x + x*y + y*y = 7 := by
    apply R.ext
    · simp [x, y]
      linear_combination 7 * he
    · simp [x, y]
      ring
  have hb : b.re = -44*v^2-7 := by
    simp [b, x]
    linear_combination he
  have hc : c.re = -8*v^2-4 := by
    simp [c, y]
    linear_combination 4 * he
  have hd : d.re = 52*v^2+1 := by
    simp [d, x, y]
    linear_combination 9 * he
  have hpos : 1 ≤ v := by omega
  have hsq : 1 ≤ v^2 := by nlinarith
  have hvalid : Valid 1 b c d := by
    unfold Valid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro e <;> have he' := congrArg R.re e <;>
      simp [hb, hc, hd] at he' <;> omega
  refine ⟨1, b, c, d, unitConic hq hvalid, ?_⟩
  unfold norm
  rw [hd]
  have h : H < v := by omega
  have h₁ : v < 52*v^2+1 := by nlinarith [sq_nonneg (v-1), sq_nonneg v]
  nlinarith [sq_nonneg d.im, sq_nonneg v]

end D18
