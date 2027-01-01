import D18.Domain

/-!
# An integral descent for the exceptional conic

For a pair p = (x,y) the integer energy is N(x) + N(y) + N(x+y).
Its square differs from four times the norm of the conic form by
24 times a square. The change in energy under the two inverse matrices
gives a bound at any local minimum. This argument also covers level zero.
-/

namespace D18

/-- The transformation with first row (5-2w, -4w), where w² = -2. -/
def step (p : R × R) : R × R :=
  ((⟨5,-2⟩ : R)*p.1 - (⟨0,4⟩ : R)*p.2, (⟨0,4⟩ : R)*p.1 + (⟨5,2⟩ : R)*p.2)

/-- The inverse transformation, obtained by changing the sign of w. -/
def back (p : R × R) : R × R :=
  ((⟨5,2⟩ : R)*p.1 + (⟨0,4⟩ : R)*p.2, (⟨5,-2⟩ : R)*p.2 - (⟨0,4⟩ : R)*p.1)

def conicForm (p : R × R) : R := p.1*p.1 + p.1*p.2 + p.2*p.2

def energy (p : R × R) : ℤ := norm p.1 + norm p.2 + norm (p.1+p.2)

def area (p : R × R) : ℤ := p.1.re*p.2.im - p.1.im*p.2.re

@[simp] theorem back_step (p : R × R) : back (step p) = p := by
  apply Prod.ext <;> apply R.ext <;> simp [step, back] <;> ring

@[simp] theorem step_back (p : R × R) : step (back p) = p := by
  apply Prod.ext <;> apply R.ext <;> simp [step, back] <;> ring

@[simp] theorem conicForm_step (p : R × R) : conicForm (step p) = conicForm p := by
  apply R.ext <;> simp [conicForm, step] <;> ring

@[simp] theorem conicForm_back (p : R × R) : conicForm (back p) = conicForm p := by
  simpa only [step_back] using (conicForm_step (back p)).symm

@[simp] theorem conicForm_step_iterate (k : ℕ) (p : R × R) :
    conicForm (step^[k] p) = conicForm p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', conicForm_step, ih]

@[simp] theorem conicForm_back_iterate (k : ℕ) (p : R × R) :
    conicForm (back^[k] p) = conicForm p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', conicForm_back, ih]

theorem energy_sq (p : R × R) : energy p ^ 2 = 4*norm (conicForm p) + 24*area p ^ 2 := by
  simp [energy, conicForm, norm, area]
  ring

theorem energy_step (p : R × R) : energy (step p) = 49*energy p + 240*area p := by
  simp [energy, step, norm, area]
  ring

theorem energy_back (p : R × R) : energy (back p) = 49*energy p - 240*area p := by
  simp [energy, back, norm, area]
  ring

private theorem norm_nonneg' (x : R) : 0 ≤ norm x := by
  unfold norm
  nlinarith [sq_nonneg x.re, sq_nonneg x.im]

theorem energy_nonneg (p : R × R) : 0 ≤ energy p :=
  add_nonneg (add_nonneg (norm_nonneg' p.1) (norm_nonneg' p.2)) (norm_nonneg' _)

theorem energy_pos_iff (p : R × R) : 0 < energy p ↔ p ≠ (0,0) := by
  constructor
  · rintro h rfl
    exact (lt_irrefl (0 : ℤ)) h
  · intro hn
    by_contra he
    have h1 := norm_nonneg' p.1
    have h2 := norm_nonneg' p.2
    have h3 := norm_nonneg' (p.1+p.2)
    unfold energy at he
    apply hn
    apply Prod.ext
    · exact (norm_eq_zero_iff p.1).mp (by omega)
    · exact (norm_eq_zero_iff p.2).mp (by omega)

theorem energy_growth (p : R × R) (h : 0 < energy p) :
    energy p < energy (step p) ∨ energy p < energy (back p) := by
  rw [energy_step, energy_back]
  omega

/-- A local minimum has energy at most ten times the modulus of the level. -/
theorem energy_minimum (p : R × R) (hf : energy p ≤ energy (step p))
    (hb : energy p ≤ energy (back p)) : energy p ^ 2 ≤ 100*norm (conicForm p) := by
  rw [energy_step] at hf
  rw [energy_back] at hb
  have hp : 0 ≤ energy p + 5*area p := by omega
  have hm : 0 ≤ energy p - 5*area p := by omega
  nlinarith only [energy_sq p, mul_nonneg hp hm]

/-- Once one neighbor is no lower, descent can continue in a single direction. -/
private theorem descend (f g : R × R → R × R) (hgf : ∀ q, g (f q) = q)
    (hf : ∀ q, conicForm (f q) = conicForm q)
    (hmin : ∀ q, energy q ≤ energy (f q) → energy q ≤ energy (g q) →
      energy q ^ 2 ≤ 100*norm (conicForm q))
    (p : R × R) (hp : energy p ≤ energy (g p)) :
    ∃ k : ℕ, energy (f^[k] p) ^ 2 ≤ 100*norm (conicForm p) := by
  induction h : (energy p).toNat using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hstop : energy p ≤ energy (f p)
    · exact ⟨0, hmin p hstop hp⟩
    have hlt : (energy (f p)).toNat < n := by
      have := energy_nonneg (f p)
      omega
    have hnext : energy (f p) ≤ energy (g (f p)) := by rw [hgf]; omega
    obtain ⟨k, hk⟩ := ih _ hlt (f p) hnext rfl
    rw [hf] at hk
    exact ⟨k+1, hk⟩

/-- A representative of the orbit satisfies a quadratic height bound. -/
theorem conic_reduction_sq (p : R × R) :
    ∃ k : ℕ, energy (step^[k] p) ^ 2 ≤ 100*norm (conicForm p) ∨
              energy (back^[k] p) ^ 2 ≤ 100*norm (conicForm p) := by
  by_cases hb : energy p ≤ energy (back p)
  · obtain ⟨k, hk⟩ := descend step back back_step conicForm_step energy_minimum p hb
    exact ⟨k, Or.inl hk⟩
  · have hf : energy p ≤ energy (step p) := by
      rw [energy_back] at hb
      rw [energy_step]
      have := energy_nonneg p
      omega
    obtain ⟨k, hk⟩ := descend back step step_back conicForm_back
      (fun q h₁ h₂ => energy_minimum q h₂ h₁) p hf
    exact ⟨k, Or.inr hk⟩

private theorem linear_bound (p : R × R) (L : R) (h : energy p ^ 2 ≤ 100*norm L) :
    norm p.1 + norm p.2 ≤ 5*(norm L+1) := by
  have he : energy p ≤ 5*(norm L+1) := by
    apply (sq_le_sq₀ (energy_nonneg p) (by have := norm_nonneg' L; omega)).mp
    nlinarith only [h, sq_nonneg (norm L-1)]
  unfold energy at he
  have := norm_nonneg' (p.1+p.2)
  omega

/-- An explicit finite search radius for representatives on any conic level. -/
theorem conic_reduction {x y L : R} (hq : x*x+x*y+y*y = L) :
    ∃ k : ℕ, norm (step^[k] (x,y)).1 + norm (step^[k] (x,y)).2 ≤ 5*(norm L+1) ∨
              norm (back^[k] (x,y)).1 + norm (back^[k] (x,y)).2 ≤ 5*(norm L+1) := by
  have h := conic_reduction_sq (x,y)
  change conicForm (x,y) = L at hq
  rw [hq] at h
  obtain ⟨k, hk | hk⟩ := h
  · exact ⟨k, Or.inl (linear_bound _ L hk)⟩
  · exact ⟨k, Or.inr (linear_bound _ L hk)⟩

@[simp] theorem step_zero : step (0,0) = (0,0) := by simp [step]

@[simp] theorem back_zero : back (0,0) = (0,0) := by simp [back]

private theorem zero_of_iterate_bound {f g : R × R → R × R}
    (hgf : Function.LeftInverse g f) (hg : g (0,0) = (0,0))
    {p : R × R} {k : ℕ} (h : energy (f^[k] p) ^ 2 ≤ 0) : p = (0,0) := by
  have he : f^[k] p = (0,0) := by
    by_contra hn
    exact (not_lt.mpr h) (pow_pos ((energy_pos_iff _).mpr hn) 2)
  rw [← hgf.iterate k p, he, Function.iterate_fixed hg k]

/-- At level zero the reduction forces both coordinates to vanish. -/
theorem conicForm_eq_zero_iff (p : R × R) : conicForm p = 0 ↔ p = (0,0) := by
  constructor
  · intro h
    have hm := conic_reduction_sq p
    have hn : norm 0 = 0 := rfl
    rw [h, hn, mul_zero] at hm
    obtain ⟨k, hk | hk⟩ := hm
    · exact zero_of_iterate_bound back_step back_zero hk
    · exact zero_of_iterate_bound step_back step_zero hk
  · rintro rfl
    rfl

end D18
