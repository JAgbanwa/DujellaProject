import D18.UniformPower

/-!
# Finite polynomial graphs near the selected factor

The lifting argument adapts J. Agbanwa's Problem 1.7(d) FirstProof.lean
to complex centers with coefficients in a discrete subring. Everything
here takes place modulo a fixed power of the linear factor X - C u.
-/

noncomputable section
namespace D18.LocalMultiplicity
open Polynomial

variable {R : Type*} [CommRing R]

private theorem first_order (P : R[X]) (x h : R) :
    ∃ q : R, P.eval (x+h) = P.eval x + P.derivative.eval x * h + q * h^2 := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add P Q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b, ?_⟩
    rw [eval_add, ha, hb, map_add, eval_add, eval_add]
    ring
  | monomial n a ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨(x+h)*q + (derivative (C a * X^n)).eval x, ?_⟩
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, eval_mul, hq]
    simp only [eval_X, eval_mul, eval_add]
    ring

section Field
variable {K : Type*} [Field K]

theorem eval_on_graph {x y : K} {v : K[X]} (hv : v.eval x = y)
    (F : (K[X])[X]) : (F.eval v).eval x = (F.eval (C y)).eval x := by
  change evalRingHom x (F.eval v) = evalRingHom x (F.eval (C y))
  rw [← eval₂_at_apply, ← eval₂_at_apply]
  simp [hv]

/-- Lift a simple root over any field by one power of X-C x. -/
theorem hensel_step {F : (K[X])[X]} {v : K[X]} {x : K} {k : ℕ}
    (hk : k ≠ 0) (hd : (F.derivative.eval v).eval x ≠ 0)
    (ho : (X-C x)^k ∣ F.eval v) :
    ∃ a : K, (X-C x)^(k+1) ∣ F.eval (v + (X-C x)^k * C a) := by
  obtain ⟨p,hp⟩ := ho
  let a := -(p.eval x)/(F.derivative.eval v).eval x
  let t := X - C x
  refine ⟨a, ?_⟩
  obtain ⟨q,hq⟩ := first_order F v (t^k*C a)
  change t^(k+1) ∣ F.eval (v + t^k*C a)
  have he : F.eval (v+t^k*C a) =
      t^k * (p + F.derivative.eval v * C a + q * t^k * (C a)^2) := by
    change F.eval v = t^k * p at hp
    rw [hq, hp]
    ring
  rw [he, pow_succ]
  apply mul_dvd_mul_left
  apply dvd_iff_isRoot.mpr
  rw [IsRoot.def]
  simp only [t, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, sub_self,
    zero_pow hk, mul_zero, zero_mul, add_zero, a, mul_div_cancel₀ _ hd, add_neg_cancel]

theorem hensel_graph {F : (K[X])[X]} {x y : K}
    (hz : (F.eval (C y)).eval x = 0)
    (hd : (F.derivative.eval (C y)).eval x ≠ 0)
    {r : ℕ} (hr : 0 < r) :
    ∃ v : K[X], v.eval x = y ∧ v.natDegree < r ∧ (X-C x)^r ∣ F.eval v := by
  induction r, hr using Nat.le_induction with
  | base =>
    exact ⟨C y, eval_C, by simp, by rw [pow_one]; exact dvd_iff_isRoot.mpr hz⟩
  | succ k hk ih =>
    obtain ⟨v,hv,hdeg,hdiv⟩ := ih
    have hu : (F.derivative.eval v).eval x ≠ 0 := by rw [eval_on_graph hv]; exact hd
    obtain ⟨a, ha⟩ := hensel_step (by omega) hu hdiv
    refine ⟨v + (X-C x)^k * C a, ?_, ?_, ha⟩
    · simp [hv, zero_pow (show k ≠ 0 by omega)]
    · apply lt_of_le_of_lt (natDegree_add_le _ _)
      apply max_lt
      · omega
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_C, add_zero]
      apply lt_of_le_of_lt natDegree_pow_le
      rw [natDegree_X_sub_C, mul_one]
      omega

end Field


variable {ψ : R →+* ℂ}

/-- Lift a smooth center to a polynomial graph with the specified precision. -/
theorem graph_lift {P : (R[X])[X]} {u v : ℂ}
    (hz : (eval₂ (mapRingHom ψ) (C v) P).eval u = 0)
    (hd : (eval₂ (mapRingHom ψ) (C v) P.derivative).eval u ≠ 0)
    {k : ℕ} (hk : 0 < k) :
    ∃ w : ℂ[X], w.eval u = v ∧ w.natDegree < k ∧
      (X-C u)^k ∣ eval₂ (mapRingHom ψ) w P := by
  rw [eval₂_eq_eval_map] at hz
  rw [eval₂_eq_eval_map, ← derivative_map] at hd
  obtain ⟨w, hw, hw', he⟩ := hensel_graph hz hd hk
  exact ⟨w, hw, hw', by rw [eval₂_eq_eval_map]; exact he⟩

private theorem coprime_at_nonzero {t : ℂ[X]} {x : ℂ} (ht : t.eval x ≠ 0) :
    IsCoprime (X - C x) t := by
  have hh : X - C x ∣ C (t.eval x) - t := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  obtain ⟨k, hk⟩ := hh
  refine ⟨C (t.eval x)⁻¹ * k, C (t.eval x)⁻¹, ?_⟩
  calc
    _ = C (t.eval x)⁻¹ * ((X - C x) * k + t) := by ring
    _ = 1 := by rw [← hk, sub_add_cancel, ← C.map_mul, inv_mul_cancel₀ ht, map_one]

/-- Every solution of the same order through this point agrees modulo
the required power. The representatives need not have degree below k. -/
theorem graph_congr {P : (R[X])[X]} {u v : ℂ} {w z : ℂ[X]} {k : ℕ}
    (hd : (eval₂ (mapRingHom ψ) (C v) P.derivative).eval u ≠ 0)
    (hw : w.eval u = v) (hz : z.eval u = v)
    (hp : (X-C u)^k ∣ eval₂ (mapRingHom ψ) w P)
    (hq : (X-C u)^k ∣ eval₂ (mapRingHom ψ) z P) :
    (X-C u)^k ∣ z - w := by
  let G := P.map (mapRingHom ψ)
  rw [eval₂_eq_eval_map, ← derivative_map] at hd
  rw [eval₂_eq_eval_map] at hp hq
  have hn : (G.derivative.eval w).eval u ≠ 0 := by rw [eval_on_graph hw]; exact hd
  obtain ⟨q, he⟩ := first_order G w (z-w)
  rw [add_sub_cancel] at he
  have hdiv : (X-C u)^k ∣ (z - w) * (G.derivative.eval w + q * (z-w)) := by
    rw [show (z - w) * (G.derivative.eval w + q * (z-w)) = G.eval z - G.eval w by
      rw [he]; ring]
    exact dvd_sub hq hp
  have heval : (G.derivative.eval w + q * (z-w)).eval u ≠ 0 := by
    simpa [eval_add, eval_mul, eval_sub, hw, hz] using hn
  exact (coprime_at_nonzero heval).pow_left.dvd_of_dvd_mul_right hdiv

theorem graph_unique {P : (R[X])[X]} {u v : ℂ} {w z : ℂ[X]} {k : ℕ}
    (hd : (eval₂ (mapRingHom ψ) (C v) P.derivative).eval u ≠ 0)
    (hw : w.eval u = v) (hz : z.eval u = v)
    (hw' : w.natDegree < k) (hz' : z.natDegree < k)
    (hp : (X-C u)^k ∣ eval₂ (mapRingHom ψ) w P)
    (hq : (X-C u)^k ∣ eval₂ (mapRingHom ψ) z P) :
    z = w := by
  by_contra hne
  have he := natDegree_le_of_dvd (graph_congr hd hw hz hp hq) (sub_ne_zero.mpr hne)
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at he
  exact not_lt_of_ge he (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hz' hw'))

theorem translated_zero {P : (R[X])[X]} {u v : ℂ} {r : ℕ}
    (h : ∀ i j : ℕ, i + j < r → ((translate ψ u v P).coeff j).coeff i = 0)
    (hr : 0 < r) : (eval₂ (mapRingHom ψ) (C v) P).eval u = 0 := by
  have hh := h 0 0 hr
  rw [translate, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_comp,
    eval_add, eval_X, eval_C, zero_add, eval_map] at hh
  let χ := compRingHom (X+C u)
  change eval 0 (eval₂ (χ.comp (mapRingHom ψ)) (C v) P) = 0 at hh
  rw [← eval₂_map] at hh
  have he : χ (C v) = C v := C_comp
  rw [← he, eval₂_at_apply] at hh
  simp only [χ, coe_compRingHom_apply, eval_comp, eval_add, eval_X, eval_C, zero_add] at hh
  rw [eval₂_eq_eval_map]
  exact hh

/-- Selection bounds alone give simple order and a unique representative
of each graph jet through the prescribed center. -/
theorem selected_graph [IsDomain R] [NoZeroSMulDivisors ℕ R[X]]
    (ψ : R →+* ℂ) (hψ : ∀ a : R, a ≠ 0 → 1 ≤ ‖ψ a‖)
    {P : (R[X])[X]} (hp : Prime P)
    {H : ℝ} (hH : 10^100 ≤ H) {u v : ℂ} (hu : H / 2 ≤ Real.log ‖u‖)
    {r : ℕ} (hr : 0 < r) (hd' : P.natDegree ≤ 10^21*r)
    (hsmall : 10^60 * Real.log (height ψ P) ≤ r*H)
    (h : ∀ i j : ℕ, i + j < r → ((translate ψ u v P).coeff j).coeff i = 0)
    {k : ℕ} (hk : 0 < k) :
    r = 1 ∧ (eval₂ (mapRingHom ψ) (C v) P.derivative).eval u ≠ 0 ∧
      ∃! w : ℂ[X], w.eval u = v ∧ w.natDegree < k ∧
        (X-C u)^k ∣ eval₂ (mapRingHom ψ) w P := by
  have hz := translated_zero h hr
  obtain ⟨he,hd⟩ := selected_factor ψ hψ hp hH hu hr hd' hsmall h hz
  obtain ⟨w, hw, hw', hw''⟩ := graph_lift hz hd hk
  exact ⟨he,hd,w,⟨hw,hw',hw''⟩,fun _ a =>
    graph_unique hd hw a.1 hw' a.2.1 hw'' a.2.2⟩

/-- A vector in the kernel modulo a power, with one entry invertible
modulo that power, forces the substituted determinant to vanish there. -/
theorem determinant_order {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (R[X])[X]) (e : ι → ℂ[X]) {u : ℂ} {w : ℂ[X]}
    {k : ℕ} {j : ι} (hj : (e j).eval u ≠ 0)
    (hr : ∀ i, (X-C u)^k ∣ ∑ t, eval₂ (mapRingHom ψ) w (M i t) * e t) :
    (X-C u)^k ∣ eval₂ (mapRingHom ψ) w M.det := by
  let φ : (R[X])[X] →+* ℂ[X] := eval₂RingHom (mapRingHom ψ) w
  change _ ∣ φ M.det
  rw [RingHom.map_det]
  exact (coprime_at_nonzero hj).pow_left.dvd_of_dvd_mul_right
    (dvd_det_mul_of_mulVec (φ.mapMatrix M) e _ hr j)

theorem HasOrder.eval_dvd {x v : R} {P : R[X]} {r : ℕ}
    (ho : HasOrder x r P) (hv : x ∣ v) : x^r ∣ P.eval v := by
  rw [eval_eq_sum, Polynomial.sum_def]
  apply Finset.dvd_sum
  intro i _
  apply dvd_trans (pow_dvd_pow x (show r ≤ r-i+i by omega))
  rw [pow_add]
  exact mul_dvd_mul (ho _) (pow_dvd_pow_of_dvd hv _)

theorem graph_subst_translation (F : (R[X])[X]) (x y : ℂ) (v : ℂ[X]) :
    (eval₂ (mapRingHom ψ) v F).comp (X+C x) =
    (translate ψ x y F).eval (v.comp (X+C x)-C y) := by
  rw [translate, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel, eval_map]
  let χ := compRingHom (X+C x)
  rw [eval₂_eq_eval_map]
  change χ ((F.map (mapRingHom ψ)).eval v) = eval₂ (χ.comp (mapRingHom ψ)) (χ v) F
  rw [← eval₂_map, eval₂_at_apply]

/-- Pulling a high total order back along any graph through the center
preserves the lower bound. This applies to every finite lift. -/
theorem graph_order {F : (R[X])[X]} {x y : ℂ} {v : ℂ[X]} {r : ℕ}
    (ho : ∀ i j : ℕ, i + j < r → ((translate ψ x y F).coeff j).coeff i = 0)
    (hv : v.eval x = y) : (X-C x)^r ∣ eval₂ (mapRingHom ψ) v F := by
  have hh : X ∣ v.comp (X+C x) - C y := by
    simpa [C_0] using
      (dvd_iff_isRoot.mpr (show IsRoot (v.comp (X+C x) - C y) (0:ℂ) by
        simp [IsRoot.def, eval_comp, hv]))
  have he := (hasOrder_iff_coeff.mpr ho).eval_dvd hh
  rw [← graph_subst_translation] at he
  have h' := _root_.map_dvd (compRingHom (X-C x)) he
  simpa only [coe_compRingHom_apply, pow_comp, X_comp, comp_assoc, add_comp,
    C_comp, sub_add_cancel, comp_X] using h'

theorem graph_order_derivative {F : (R[X])[X]} {x y : ℂ} {v : ℂ[X]} {r : ℕ}
    (ho : ∀ i j : ℕ, i + j < r → ((translate ψ x y F).coeff j).coeff i = 0)
    (hv : v.eval x = y) (m : ℕ) :
    (X-C x)^(r-m) ∣ derivative^[m] (eval₂ (mapRingHom ψ) v F) :=
  pow_sub_dvd_iterate_derivative_of_pow_dvd m (graph_order ho hv)

end D18.LocalMultiplicity

namespace D18.Uniform
open Polynomial LocalMultiplicity

/-- Elimination directly from the rows of the matrix along a lifted graph. -/
theorem last_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (R[X])[X]} (M : Matrix ι ι (R[X])[X]) (hf : Prime F) (hd : 0 < F.natDegree)
    (hw : ¬ F ∣ M.det) {H U J : ℝ} (hH : 4 ≤ H) (hJ : 0 < J)
    (hU : 0 ≤ U) (hu : 10^490 * U < J * H)
    {u : ℂ} (hc : H/2 ≤ Real.log ‖u‖) {v : ℂ[X]} {r : ℕ} (hr : J/200 ≤ r)
    (hfd : (F.natDegree:ℝ) ≤ 10^21) (hwd : (M.det.natDegree:ℝ) ≤ 10^16 * J)
    (hfh : 10^229 * Real.log (height Translate.inc F) ≤ H)
    (hwh : Real.log (height Translate.inc M.det) ≤ 10^40 * U)
    (hF : (X-C u)^r ∣ eval₂ (mapRingHom Translate.inc) v F)
    (e : ι → ℂ[X]) {j : ι} (hj : (e j).eval u ≠ 0)
    (hrow : ∀ i, (X-C u)^r ∣ ∑ t, eval₂ (mapRingHom Translate.inc) v (M i t) * e t) :
    False :=
  last_resultant hf hd hw hH hJ hU hu hc hr hfd hwd hfh hwh hF
    (determinant_order M e hj hrow)

end D18.Uniform
end
