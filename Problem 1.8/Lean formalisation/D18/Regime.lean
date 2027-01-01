import D18.UniformPower

/-! ## From a counterexample to the two Pell coordinates -/
noncomputable section
namespace D18.Uniform
open Translate

/-- The fixed natural exponent in the written argument. -/
def exponent : ℕ := 10^1000

private theorem log_four : 1 < Real.log 4 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)
  rw [Real.log_inv] at h
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num
  linarith

private theorem norm_mono {x y : R} (h : norm x ≤ norm y) : ‖inc x‖ ≤ ‖inc y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [inc_norm, inc_norm]
  exact_mod_cast h

private theorem complex_root (z : ℂ) : ∃ t : ℂ, t*t = z := by
  let x := Real.sqrt ((‖z‖+z.re)/2)
  let y := Real.sqrt ((‖z‖-z.re)/2)
  have hz : ‖z‖^2 = z.re*z.re + z.im*z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hle : |z.re| ≤ ‖z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs]
    nlinarith
  obtain ⟨hl,hu⟩ := abs_le.mp hle
  have hx : x^2 = (‖z‖+z.re)/2 := Real.sq_sqrt (by linarith)
  have hy : y^2 = (‖z‖-z.re)/2 := Real.sq_sqrt (by linarith)
  have hxy : (2*x*y)^2 = z.im^2 := by
    rw [mul_pow, mul_pow, hx, hy]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with e|e
  · exact ⟨⟨x,y⟩, by apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> linarith⟩
  · exact ⟨⟨x,-y⟩, by apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;> linarith⟩


private theorem large_root (t P : ℂ) : ∃ r : ℂ, r*r = P ∧ ‖r‖ ≤ ‖t+r‖ := by
  obtain ⟨r,hr⟩ := complex_root P
  have h := norm_sub_le (t+r) (t-r)
  rw [show t+r-(t-r) = 2*r by ring, _root_.norm_mul] at h
  norm_num at h
  rcases le_total ‖r‖ ‖t+r‖ with h'|h'
  · exact ⟨r,hr,h'⟩
  · exact ⟨-r, by simpa using hr, by rw [norm_neg, ← sub_eq_add_neg]; linarith⟩

/-- A center and its balancing index from §1, including the radical signs. -/
structure Center (n a c : R) (H m : ℝ) where
  t : R
  r : ℂ
  u : ℂ
  i : ℕ
  root : t*t = a*c+n
  radical : r*r = inc (a*c)
  coord : u = (inc t+r)^2 / inc n
  lo : H/2 ≤ Real.log ‖u‖
  hi : Real.log ‖u‖ ≤ 3*H
  balance : i * Real.log ‖u‖ ≤ m*H/2 ∧ m*H/2 < ((i:ℝ)+1) * Real.log ‖u‖
  range : m/8 ≤ i ∧ (i:ℝ) ≤ 2*m


private theorem index_exists {H m l : ℝ} (hH : 0 < H) (hm : 24 < m)
    (hl : H/2 ≤ l) (hu : l ≤ 3*H) :
    ∃ i : ℕ, (i*l ≤ m*H/2 ∧ m*H/2 < ((i:ℝ)+1)*l) ∧ m/8 ≤ i ∧ (i:ℝ) ≤ 2*m := by
  have hl' : 0 < l := by linarith
  have hm' : 0 < m := by linarith
  let i := ⌊m*H/2/l⌋₊
  have hi : (i:ℝ)*l ≤ m*H/2 := (le_div_iff₀ hl').mp (Nat.floor_le (by positivity))
  have hi' : m*H/2 < ((i:ℝ)+1)*l := (div_lt_iff₀ hl').mp (Nat.lt_floor_add_one _)
  refine ⟨i,⟨hi,hi'⟩,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hH
    linarith only [hi',mul_le_mul_of_nonneg_left hu (show 0 ≤ (i:ℝ)+1 by positivity),
      mul_lt_mul_of_pos_right hm hH]
  · apply le_of_mul_le_mul_right _ hH
    linarith only [hi,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg i),mul_pos hm' hH]


theorem center_exists {n a c : R} (hn : n ≠ 0) (ha : a ≠ 0) (hac : norm a ≤ norm c)
    (hs : Square (a*c+n)) {H m : ℝ} (hc : H = Real.log ‖inc c‖)
    (hH : 100 < H) (hL : 2*Real.log (3+‖inc n‖) < H) (hm : 24 < m) :
    Nonempty (Center n a c H m) := by
  obtain ⟨t,ht⟩ := hs
  obtain ⟨r,hr,htr⟩ := large_root (inc t) (inc (a*c))
  let u := (inc t+r)^2 / inc n
  have hn' := discrete hn
  have ha' := discrete ha
  have hac' := norm_mono hac
  have hc' : 1 ≤ ‖inc c‖ := ha'.trans hac'
  have cp : 0 < ‖inc c‖ := by linarith
  have np : 0 < ‖inc n‖ := by linarith
  have hnc : ‖inc n‖ < ‖inc c‖ := by
    have hl := Real.log_le_log np (show ‖inc n‖ ≤ 3+‖inc n‖ by linarith)
    exact (Real.log_lt_log_iff np cp).mp (by linarith)
  have hr' : ‖r‖^2 = ‖inc a‖*‖inc c‖ := by
    rw [sq, ← _root_.norm_mul, hr, map_mul, _root_.norm_mul]
  have hp := mul_le_mul_of_nonneg_right hac' cp.le
  have hp' := mul_le_mul_of_nonneg_right ha' cp.le
  have hl : ‖inc c‖/‖inc n‖ ≤ ‖u‖ := by
    unfold u
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_right
      (le_trans (by linarith : ‖inc c‖ ≤ ‖r‖^2) (pow_le_pow_left₀ (norm_nonneg _) htr 2)) np.le

  have hru : ‖r‖ ≤ ‖inc c‖ := le_of_sq_le_sq (by linarith) cp.le
  have htu : ‖inc t‖ ≤ 2*‖inc c‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq, ← _root_.norm_mul, ← map_mul, ht, map_add, map_mul]
    have h := norm_add_le (inc a * inc c) (inc n)
    rw [_root_.norm_mul] at h
    nlinarith
  have hu : ‖u‖ ≤ 9 * ‖inc c‖^2 := by
    unfold u
    rw [norm_div, norm_pow]
    refine (div_le_self (by positivity) hn').trans ?_
    have h := pow_le_pow_left₀ (norm_nonneg (inc t+r))
      (show ‖inc t+r‖ ≤ 3 * ‖inc c‖ by linarith [norm_add_le (inc t) r]) 2
    linarith
  have l := Real.log_le_log (div_pos cp np) hl
  rw [Real.log_div cp.ne' np.ne'] at l
  have h₁ : H/2 ≤ Real.log ‖u‖ := by
    have h := Real.log_le_log np (show ‖inc n‖ ≤ 3+‖inc n‖ by linarith)
    linarith
  have h₂ : Real.log ‖u‖ ≤ 3*H := by
    have hh := Real.log_le_log ((div_pos cp np).trans_le hl) hu
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
    norm_num at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9)]
  obtain ⟨i,hi,hb⟩ := index_exists (by linarith : 0 < H) hm h₁ h₂
  exact ⟨⟨t,r,u,i,ht,hr,rfl,h₁,h₂,hi,hb⟩⟩


/-- The arithmetic and analytic data used to start the auxiliary construction. -/
structure Regime (n : R) where
  a : R
  b : R
  c : R
  d : R
  quad : Quad n a b c d
  sorted : Sorted a b c d
  nonzero : n ≠ 0
  H : ℝ
  L : ℝ
  m : ℝ
  height : H = Real.log ‖inc c‖
  level : L = Real.log (3 + ‖inc n‖)
  ratio : m = Real.log ‖inc d‖ / H
  large : 10^1000 * L < H
  gap : 10^1000 < m
  one : 1 < L
  x : Center n a c H m
  y : Center n b c H m
  k : ℕ
  J : ℕ
  orders : J = 100*k
  minOrder : 10^500 ≤ J
  sep : 10^490 * (J:ℝ) < m
  saving : 10^490 * (m*L+H) < J*H

/-- A violation produces both centers, indices and small parameters. -/
theorem regime_of_failure {n : R} (hn : n ≠ 0)
    (h : ¬ PowerBound n (threshold n exponent) exponent) : Nonempty (Regime n) := by
  obtain ⟨a,b,c,d,hq,hs,hc,hd⟩ := from_violation h
  let L := Real.log (3 + ‖inc n‖)
  let H := Real.log ‖inc c‖
  let m := Real.log ‖inc d‖ / H
  have hL : 1 < L := log_four.trans_le (Real.log_le_log (by norm_num)
    (by linarith [discrete hn] : 4 ≤ 3+‖inc n‖))
  have exp_cast : (exponent : ℝ) = 10^1000 := by rw [exponent, Nat.cast_pow, Nat.cast_ofNat]
  have hc' := Real.log_lt_log (by positivity) hc
  rw [Real.log_pow, exp_cast] at hc'
  have hH : 10^1000 * L < H := hc'
  have hH' : 100 < H := by linarith only [hL,hH]
  have hpos : 0 < ‖inc c‖ := lt_trans (by positivity) hc
  have hd' := Real.log_lt_log (by positivity) hd
  rw [Real.log_pow, exp_cast] at hd'
  have hm : 10^1000 < m := (lt_div_iff₀ (by linarith only [hH'] : 0 < H)).mpr hd'
  have hm' : 24 < m := by linarith only [hm]
  have hh : 2*L < H := by linarith only [hL,hH]
  obtain ⟨x⟩ := center_exists hn hq.1.1 (hs.1.trans hs.2.1) hq.2.2.1 rfl hH' hh hm'
  obtain ⟨y⟩ := center_exists hn hq.1.2.1 hs.2.1 hq.2.2.2.2.1 rfl hH' hh hm'
  obtain ⟨k,J,he,hj,hs',hu⟩ := scales hm hL hH
  exact ⟨⟨a,b,c,d,hq,hs,hn,H,L,m,rfl,rfl,rfl,hH,hm,hL,x,y,k,J,he,hj,hs',hu⟩⟩

end D18.Uniform
end
