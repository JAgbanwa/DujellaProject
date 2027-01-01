import D18.Conic
import D18.Reduction
import D18.Degenerate

/-! # The conic orbit preserves integrality and escapes all degeneracies -/
namespace D18

theorem Seed.forward {m a : R} {p : R × R} (h : Seed m a p) : Seed m a (step p) := by
  obtain ⟨x,y⟩ := p
  have hn : step (x,y) ≠ (0,0) := by
    intro he
    exact h.2.1 (by simpa only [back_step, back_zero] using congrArg back he)
  have he : step (x,y) = ((⟨5,-2⟩ : R)*x + (⟨0,-4⟩ : R)*y,
      (⟨0,4⟩ : R)*x + (⟨5,2⟩ : R)*y) := by
    apply Prod.ext <;> apply R.ext <;> simp [step]; ring
  have hq := conicForm_step (x,y)
  rw [he] at hn hq ⊢
  exact h.transform _ _ _ _ (by decide) (by decide) (by decide) hn hq

theorem Seed.backward {m a : R} {p : R × R} (h : Seed m a p) : Seed m a (back p) := by
  obtain ⟨x,y⟩ := p
  have hn : back (x,y) ≠ (0,0) := by
    intro he
    exact h.2.1 (by simpa only [step_back, step_zero] using congrArg step he)
  have he : back (x,y) = ((⟨5,2⟩ : R)*x + (⟨0,4⟩ : R)*y,
      (⟨0,-4⟩ : R)*x + (⟨5,-2⟩ : R)*y) := by
    apply Prod.ext <;> apply R.ext <;> simp [back] <;> ring
  have hq := conicForm_back (x,y)
  rw [he] at hn hq ⊢
  exact h.transform _ _ _ _ (by decide) (by decide) (by decide) hn hq

theorem Seed.small {m a : R} {p : R × R} (h : Seed m a p) :
    ∃ x y, Seed m a (x,y) ∧ norm x + norm y ≤ 5*(norm (a*a+3*m)+1) := by
  obtain ⟨x,y⟩ := p
  have hit (k : ℕ) : Seed m a (step^[k] (x,y)) ∧ Seed m a (back^[k] (x,y)) := by
    induction k with
    | zero => exact ⟨h,h⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨ih.1.forward, ih.2.backward⟩
  obtain ⟨k, hk|hk⟩ := conic_reduction (x:=x) (y:=y) h.2.2.1
  · exact ⟨_,_,(hit k).1,hk⟩
  · exact ⟨_,_,(hit k).2,hk⟩

private theorem energy_le (x y : R) : energy (x,y) ≤ 3*(norm x + norm y) := by
  simp [energy, norm]
  linarith [sq_nonneg (x.re-y.re), sq_nonneg (x.im-y.im)]

theorem Seed.large {m a : R} {p : R × R} (h : Seed m a p) (H : ℤ) :
    ∃ x y, Seed m a (x,y) ∧ H < norm x + norm y := by
  have aux (k : ℕ) : ∃ q, Seed m a q ∧ (k : ℤ) < energy q := by
    induction k with
    | zero => exact ⟨p,h,(energy_pos_iff p).mpr h.2.1⟩
    | succ k ih =>
      obtain ⟨q,hq,hk⟩ := ih
      rcases energy_growth q ((energy_pos_iff q).mpr hq.2.1) with hi|hi
      · exact ⟨step q,hq.forward,by omega⟩
      · exact ⟨back q,hq.backward,by omega⟩
  obtain ⟨⟨x,y⟩,hq,hk⟩ := aux (3*H).toNat
  have := energy_le x y
  exact ⟨x,y,hq,by omega⟩

private theorem nzero (z : R) : 0 ≤ norm z := by
  unfold norm
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private theorem norm_root_bound {x a b n : R} (hx : x*x = a*b+n) :
    norm x ≤ 2*(norm a*norm b+norm n) := by
  have le : norm x ≤ norm (x*x) := by
    rw [norm_mul]
    have := nzero x
    nlinarith
  rw [hx] at le
  refine le.trans ?_
  rw [← norm_mul]
  simp only [norm, R.add_re, R.add_im]
  linarith [sq_nonneg ((a*b).re-n.re), sq_nonneg ((a*b).im-n.im)]

/-- A nonzero seed yields arbitrarily large genuine members. -/
theorem Seed.unbounded {m a : R} {p : R × R} (h : Seed m a p) (H : ℤ) :
    ∃ b c d, ConicWitness (4*m) a b c d ∧ (H < norm b ∨ H < norm c) := by
  obtain ⟨x,y,hs,hle⟩ := h.large (max
    (1000*(norm (a*a+3*m) + norm (a*a+4*m) + norm (4*m) + 1))
    (4*(norm a*H + norm (4*m))))
  obtain ⟨b,c,d,t,hx,hy,hz,ht⟩ := hs.entries
  have hq : x*x+x*y+y*y = a*a+3*m := hs.2.2.1
  have hv : Valid a b c d := by
    by_contra he
    exact (not_lt.mpr (degenerate_bound h.1 hx hy hz hq he)) ((max_lt_iff.mp hle).1)
  refine ⟨b,c,d,⟨hv,x,y,t,?_,hx,hy,hz,?_⟩,?_⟩
  · linear_combination 4*hq
  · linear_combination 2*ht
  · by_contra hsmall
    have hb : norm b ≤ H := le_of_not_gt (fun hl => hsmall (.inl hl))
    have hc : norm c ≤ H := le_of_not_gt (fun hl => hsmall (.inr hl))
    linarith only [norm_root_bound hx, norm_root_bound hy,
      mul_le_mul_of_nonneg_left hb (nzero a), mul_le_mul_of_nonneg_left hc (nzero a),
      (max_lt_iff.mp hle).2]

end D18
