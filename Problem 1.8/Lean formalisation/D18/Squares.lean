import D18.Domain

/-!
# Square parameters

The family at parameter 1 has integer parameter k ≥ 2. Scaling by any
nonzero t gives a family at t². At zero we use four ordinary squares.
-/
namespace D18

private theorem scale_pair {n a b : R} (h : Square (a*b+n)) (t : R) :
    Square ((t*a)*(t*b) + t*t*n) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨t*r, ?_⟩
  linear_combination t*t*hr

/-- Scaling all four entries by a nonzero t multiplies the parameter by t². -/
theorem Quad.scale {n a b c d t : R} (h : Quad n a b c d) (ht : t ≠ 0) :
    Quad (t*t*n) (t*a) (t*b) (t*c) (t*d) := by
  obtain ⟨hv, ab, ac, ad, bc, bd, cd⟩ := h
  refine ⟨?_, scale_pair ab t, scale_pair ac t, scale_pair ad t,
    scale_pair bc t, scale_pair bd t, scale_pair cd t⟩
  have hi (x y : R) : t*x = t*y ↔ x = y := ⟨mul_left_cancel₀ ht, congrArg (t * ·)⟩
  simpa [Valid, ht, hi] using hv

private theorem valid_of_re {a b c d : R}
    (ha : 0 < a.re) (hb : a.re < b.re) (hc : b.re < c.re) (hd : c.re < d.re) :
    Valid a b c d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> have h' := congrArg R.re h <;> simp only [R.zero_re] at h' <;> omega

/-- At parameter zero, any four distinct nonzero squares work. -/
theorem quad_zero_of_squares {a b c d : R} (hv : Valid (a^2) (b^2) (c^2) (d^2)) :
    Quad 0 (a^2) (b^2) (c^2) (d^2) := by
  refine ⟨hv, ⟨a*b, ?_⟩, ⟨a*c, ?_⟩, ⟨a*d, ?_⟩, ⟨b*c, ?_⟩, ⟨b*d, ?_⟩, ⟨c*d, ?_⟩⟩
  all_goals ring

theorem quad_zero_family (k : ℤ) (hk : 4 ≤ k) :
    Quad 0 1 4 9 ((k:R)^2) := by
  have hv : Valid ((1:R)^2) ((2:R)^2) ((3:R)^2) ((k:R)^2) := by
    apply valid_of_re <;> norm_num [pow_two]
    nlinarith
  simpa using quad_zero_of_squares hv

private theorem one_bounds (k : ℤ) (hk : 2 ≤ k) :
    let z := (k:R)
    1 < (z^2-1).re ∧ (z^2-1).re < (z*(z+2)).re ∧
    (z*(z+2)).re < (4*z*(z+1)*(z^2+z-1)).re ∧ k < (4*z*(z+1)*(z^2+z-1)).re := by
  simp [pow_two]
  have h₁ : 1 ≤ k*k+k-1 := by nlinarith
  have h₂ : 0 ≤ 4*k*(k+1) := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_left h₁ h₂
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The integer family at parameter 1 with all six roots exhibited. -/
theorem quad_one_family (k : ℤ) (hk : 2 ≤ k) :
    let z := (k:R)
    Quad 1 1 (z^2-1) (z*(z+2)) (4*z*(z+1)*(z^2+z-1)) := by
  intro z
  obtain ⟨hb,hc,hd,_⟩ := one_bounds k hk
  refine ⟨valid_of_re (by decide) hb hc hd, ⟨z, ?_⟩, ⟨z+1, ?_⟩,
    ⟨2*z^2+2*z-1, ?_⟩, ⟨z^2+z-1, ?_⟩, ⟨2*z^3+2*z^2-2*z-1, ?_⟩,
    ⟨2*z^3+4*z^2-1, ?_⟩⟩
  all_goals ring

/-- The k = 4 member of the zero-parameter family. -/
theorem quad_zero : Quad 0 1 4 9 16 := by
  have h := quad_zero_family 4 (by decide)
  norm_num at h
  exact h

/-- Scaling the k = 2 member of the unit-parameter family. -/
theorem quad_nonzero_square {t : R} (ht : t ≠ 0) :
    Quad (t*t) t (t*3) (t*8) (t*120) := by
  have h := quad_one_family 2 (by decide)
  norm_num at h
  simpa using h.scale ht

theorem square_exists {n : R} (h : Square n) : ∃ a b c d, Quad n a b c d := by
  obtain ⟨t, rfl⟩ := h
  by_cases ht : t = 0
  · subst t
    rw [zero_mul]
    exact ⟨_,_,_,_,quad_zero⟩
  · exact ⟨_,_,_,_,quad_nonzero_square ht⟩

private theorem norm_ge_re (x : R) (h : 1 ≤ x.re) : x.re ≤ norm x := by
  unfold norm
  nlinarith [sq_nonneg x.im]

/-- Every square parameter admits quadruples with arbitrarily large fourth norm. -/
theorem square_unbounded {n : R} (h : Square n) (H : ℤ) :
    ∃ a b c d, Quad n a b c d ∧ H < norm d := by
  obtain ⟨t, rfl⟩ := h
  let k := max H 0 + 4
  have hk : 4 ≤ k := by unfold k; omega
  have hH : H < k := by unfold k; omega
  by_cases ht : t = 0
  · subst t
    rw [zero_mul]
    refine ⟨_,_,_,_,quad_zero_family k hk, ?_⟩
    have hd : k < ((k:R)^2).re := by simp [pow_two]; nlinarith
    exact (hH.trans hd).trans_le (norm_ge_re _ (by omega))
  · have hq := quad_one_family k (by omega)
    dsimp only at hq
    have hs := hq.scale ht
    rw [mul_one] at hs
    refine ⟨_,_,_,_, hs, ?_⟩
    rw [norm_mul]
    obtain ⟨_,_,_,hd⟩ := one_bounds k (by omega)
    have hdn := norm_ge_re _ (le_trans (show (1:ℤ) ≤ k by omega) hd.le)
    have ht₀ := mt (norm_eq_zero_iff t).mp ht
    have ht₁ : 0 ≤ norm t := by unfold norm; nlinarith [sq_nonneg t.re, sq_nonneg t.im]
    have ht₂ : 1 ≤ norm t := by omega
    exact ((hH.trans hd).trans_le hdn).trans_le
      (by simpa using mul_le_mul_of_nonneg_right ht₂ (show 0 ≤ _ from
        le_trans (show (0:ℤ) ≤ k by omega) (hd.le.trans hdn)))

end D18
