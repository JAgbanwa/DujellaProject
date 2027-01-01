import D18.Graph

/-!
# Tangent rows along a finite polynomial graph

The partial derivatives and graph substitution adapt J. Agbanwa's
Problem 1.7(d) FirstProof.lean. Here the rows use the tangent recurrence
(9) of UniformPower.tex, with the original signed exponents. A common
shift acts only on the monomials evaluated along the graph. The product
rule contributes the same correction to every column.
-/
noncomputable section
namespace D18.Uniform.Jet
open Polynomial LocalMultiplicity
local notation "R₂" => (R[X])[X]

def graphHom (v : ℂ[X]) : R₂ →+* ℂ[X] := eval₂RingHom (mapRingHom Translate.inc) v

/-- Partial differentiation in the coefficient variable. -/
def dx (P : R₂) : R₂ := P.sum fun i a => monomial i a.derivative

theorem dx_add (P Q : R₂) : dx (P+Q) = dx P + dx Q := by
  unfold dx
  apply sum_add_index <;> simp

theorem dx_monomial (a : R[X]) (n : ℕ) :
    dx (monomial n a) = monomial n a.derivative := by
  unfold dx
  rw [sum_monomial_index]
  simp

theorem graph_monomial (v : ℂ[X]) (a : R[X]) (n : ℕ) :
    graphHom v (monomial n a) = a.map Translate.inc * v^n :=
  eval₂_monomial _ _

/-- Chain rule with the numerators still over the original ring. -/
theorem chain (v : ℂ[X]) (P : R₂) :
    (graphHom v P).derivative =
      graphHom v (dx P) + graphHom v P.derivative * v.derivative := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, dx_add, hp, hq]
    ring
  | monomial n a =>
    rw [dx_monomial, derivative_monomial, graph_monomial, graph_monomial, graph_monomial,
      derivative_mul, derivative_map, derivative_pow, C_eq_natCast,
      Polynomial.map_mul, Polynomial.map_natCast]
    ring

def B (F : R₂) : R₂ := C X * X * F.derivative
def delta (F P : R₂) : R₂ := C X * X * (F.derivative * dx P - dx F * P.derivative)

def Q (F : R₂) (a b : ℤ) : R₂ := (a : R₂) * X * F.derivative - (b : R₂) * C X * dx F

def M (v : ℂ[X]) (a b : ℕ) := X^a * v^b

/-- The order s polynomial in the signed tangent recurrence (9). -/
def P (F L : R₂) (a b : ℤ) : ℕ → R₂
  | 0 => L
  | s+1 => delta F (P F L a b s) + Q F a b * P F L a b s

theorem graph_x (v : ℂ[X]) : graphHom v (C X) = X := by
  rw [graphHom, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_X]

theorem graph_y (v : ℂ[X]) : graphHom v X = v := eval₂_X _ _

theorem delta_error (v : ℂ[X]) (F P : R₂) :
    graphHom v (B F) * (graphHom v P).derivative - graphHom v (delta F P) =
      (graphHom v F).derivative * (X*v*graphHom v P.derivative) := by
  simp only [B, delta, chain, map_mul, map_sub, graph_x, graph_y]
  ring

private theorem deriv_power (p : ℂ[X]) (n : ℕ) :
    p * (p^n).derivative = n * p^n * p.derivative := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, map_add, C_eq_natCast, map_one, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem monomial_error (v : ℂ[X]) (F : R₂) (a b : ℕ) :
    graphHom v (B F) * (M v a b).derivative - M v a b * graphHom v (Q F a b) =
      (graphHom v F).derivative * ((b : ℂ[X])*X*M v a b) := by
  unfold M
  rw [derivative_mul, chain]
  simp only [B, Q, map_mul, map_sub, graph_x, graph_y, map_intCast, Int.cast_natCast, map_natCast]
  have h := deriv_power X a
  rw [derivative_X, mul_one] at h
  linear_combination
    v * graphHom v F.derivative * v^b * h +
    X * graphHom v F.derivative * X^a * deriv_power v b

/-- Shifting every exponent by the same amounts leaves a common term
which can be subtracted once from the entire differentiated row. -/
theorem Q_shift (F : R₂) {a b A D : ℤ} (ha : 0 ≤ a + A) (hb : 0 ≤ b + D) :
    Q F (↑(a+A).toNat) (↑(b+D).toNat) = Q F a b + Q F A D := by
  rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
  simp only [Q, Int.cast_add]
  ring

def shifted (v : ℂ[X]) (a b A D : ℤ) := M v (a+A).toNat (b+D).toNat

theorem column_error (v : ℂ[X]) (F L : R₂) {a b A D : ℤ}
    (ha : 0 ≤ a + A) (hb : 0 ≤ b + D) :
    graphHom v (B F) * (shifted v a b A D * graphHom v L).derivative -
      graphHom v (Q F A D) * (shifted v a b A D * graphHom v L) -
      shifted v a b A D * graphHom v (delta F L + Q F a b * L) =
    (graphHom v F).derivative * (shifted v a b A D *
      ((↑(b+D).toNat : ℂ[X]) * X * graphHom v L + X*v*graphHom v L.derivative)) := by
  have hm := monomial_error v F (a+A).toNat (b+D).toNat
  rw [Q_shift F ha hb, map_add] at hm
  rw [derivative_mul, map_add, map_mul]
  unfold shifted
  linear_combination graphHom v L * hm + M v (a+A).toNat (b+D).toNat * delta_error v F L

variable {N : ℕ}

def combination (v : ℂ[X]) (L : Fin N → R₂) (a b : Fin N → ℤ)
    (A D : ℤ) (e : Fin N → ℂ) : ℂ[X] :=
  ∑ j, C (e j) * (shifted v (a j) (b j) A D * graphHom v (L j))

def W (F : R₂) (L : Fin N → R₂) (a b : Fin N → ℤ) :
    Matrix (Fin N) (Fin N) R₂ :=
  Matrix.of fun i j => P F (L j) (a j) (b j) i.val

variable {F : R₂} {v t : ℂ[X]} {q r : ℕ} {L : Fin N → R₂}
    {a b : Fin N → ℤ} {A D : ℤ} {e : Fin N → ℂ}

/-- One step of the recurrence costs at most one order. The derivative
of the graph equation is kept as an error divisible by the required power. -/
theorem combination_step (ha : ∀ j, 0 ≤ a j + A) (hb : ∀ j, 0 ≤ b j + D)
    (ho : t^q ∣ graphHom v F) (hcomb : t^q ∣ combination v L a b A D e) :
    t^(q-1) ∣ combination v (fun j => delta F (L j) + Q F (a j) (b j) * L j) a b A D e := by
  have hc := dvd_sub
    (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hcomb) (graphHom v (B F)))
    (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le q 1)).trans hcomb) (graphHom v (Q F A D)))
  suffices hh : t^(q-1) ∣ graphHom v (B F) * (combination v L a b A D e).derivative -
      graphHom v (Q F A D) * combination v L a b A D e -
      combination v (fun j => delta F (L j) + Q F (a j) (b j) * L j) a b A D e by
    simpa only [sub_sub_cancel] using dvd_sub hc hh
  unfold combination
  rw [Polynomial.derivative_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [derivative_C_mul, mul_left_comm (graphHom v (B F)), mul_left_comm (graphHom v (Q F A D)),
    ← mul_sub, ← mul_sub, column_error v F (L j) (ha j) (hb j)]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (pow_sub_one_dvd_derivative_of_pow_dvd ho) _) _

theorem combination_order (ha : ∀ j, 0 ≤ a j + A) (hb : ∀ j, 0 ≤ b j + D)
    (ho : t^q ∣ graphHom v F) (hcomb : t^q ∣ combination v L a b A D e) (s : ℕ) :
    t^(q-s) ∣ combination v (fun j => P F (L j) (a j) (b j) s) a b A D e := by
  induction s with
  | zero => exact hcomb
  | succ s ih =>
    rw [← Nat.sub_sub]
    exact combination_step ha hb ((pow_dvd_pow _ (Nat.sub_le q s)).trans ho) ih

/-- All rows in the form needed by last_matrix. Neither the matrix nor
its entries use the shift. -/
theorem row_vanishing (ha : ∀ j, 0 ≤ a j + A) (hb : ∀ j, 0 ≤ b j + D)
    (ho : t^q ∣ graphHom v F) (hcomb : t^q ∣ combination v L a b A D e)
    (hr : r + N ≤ q + 1) (i : Fin N) :
    t^r ∣ ∑ j, eval₂ (mapRingHom Translate.inc) v (W F L a b i j) *
      (C (e j) * shifted v (a j) (b j) A D) := by
  have hh := (pow_dvd_pow _ (by omega : r ≤ q - i.val)).trans
    (combination_order ha hb ho hcomb i.val)
  unfold combination at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [W, Matrix.of_apply, graphHom, coe_eval₂RingHom]
  ring

/-- A common shift exists for every finite collection of exponents. -/
theorem shift_exists (a : Fin N → ℤ) : ∃ A : ℤ, ∀ j, 0 ≤ a j + A := by
  refine ⟨∑ j, |a j|, fun j => ?_⟩
  have hh : |a j| ≤ ∑ i, |a i| :=
    Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  linarith only [neg_le_abs (a j), hh]

/-- The shifted combination in coordinates centered at (x,y). -/
def translatedSum (x y : ℂ) (L : Fin N → R₂) (a b : Fin N → ℤ)
    (A D : ℤ) (e : Fin N → ℂ) : (ℂ[X])[X] :=
  ∑ j, C (C (e j)) * ((C (X+C x))^(a j + A).toNat * (X+C (C y))^(b j + D).toNat *
    translate Translate.inc x y (L j))

theorem combination_subst (v : ℂ[X]) (x y : ℂ) (L : Fin N → R₂)
    (a b : Fin N → ℤ) (A D : ℤ) (e : Fin N → ℂ) :
    (combination v L a b A D e).comp (X+C x) =
    (translatedSum x y L a b A D e).eval (v.comp (X+C x)-C y) := by
  simp only [combination, shifted, M, graphHom, coe_eval₂RingHom, translatedSum,
    Polynomial.sum_comp, eval_finset_sum, mul_comp, pow_comp, C_comp, X_comp,
    graph_subst_translation _ x y, eval_mul, eval_C, eval_pow, eval_add, eval_X, sub_add_cancel]

theorem combination_on_graph {x y : ℂ}
    (ho : HasOrder X q (translatedSum x y L a b A D e)) (hv : v.eval x = y) :
    (X-C x)^q ∣ combination v L a b A D e := by
  have hh : X ∣ v.comp (X+C x) - C y := by
    simpa [C_0] using
      (dvd_iff_isRoot.mpr (show IsRoot (v.comp (X+C x) - C y) (0:ℂ) by
        simp [IsRoot.def, eval_comp, hv]))
  have he := ho.eval_dvd hh
  rw [← combination_subst] at he
  have h' := _root_.map_dvd (compRingHom (X-C x)) he
  simpa only [coe_compRingHom_apply, pow_comp, X_comp, comp_assoc, add_comp,
    C_comp, sub_add_cancel, comp_X] using h'

/-- The nonzero coefficient at a torus point gives the unit entry
needed to pass from the rows to the determinant by the adjugate. -/
theorem unit_entry {x : ℂ} (hx : x ≠ 0) (hy : v.eval x ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (a b A D : ℤ) :
    (C c * shifted v a b A D).eval x ≠ 0 := by
  simp only [shifted, M, eval_mul, eval_C, eval_pow, eval_X]
  exact mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))


/-- Only the retained columns must have high order along the graph.
The hypothesis applies to any lift and permits columns with identically
zero restriction to be removed before forming the matrix. -/
theorem last_restricted {x y : ℂ} (hf : Prime F) (hd : 0 < F.natDegree)
    (hw : ¬ F ∣ (W F L a b).det) {H U J : ℝ} (hH : 4 ≤ H) (hJ : 0 < J)
    (hU : 0 ≤ U) (hu : 10^490 * U < J * H)
    (hc : H/2 ≤ Real.log ‖x‖) (hy : y ≠ 0)
    (hz : (graphHom (C y) F).eval x = 0)
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    (hr : J/200 ≤ r) (hq : r + N ≤ q + 1)
    (hfd : (F.natDegree:ℝ) ≤ 10^21) (hwd : ((W F L a b).det.natDegree:ℝ) ≤ 10^16 * J)
    (hfh : 10^229 * Real.log (height Translate.inc F) ≤ H)
    (hwh : Real.log (height Translate.inc (W F L a b).det) ≤ 10^40 * U)
    (ha : ∀ j, 0 ≤ a j + A) (hb : ∀ j, 0 ≤ b j + D)
    (hcomb : ∀ v : ℂ[X], v.eval x = y → (X-C x)^q ∣ graphHom v F →
      (X-C x)^q ∣ combination v L a b A D e) (j : Fin N) (hj : e j ≠ 0) :
    False := by
  have hr' : 0 < r := Nat.pos_of_ne_zero (fun he => by rw [he, Nat.cast_zero] at hr; linarith)
  have hjn := j.isLt
  have hx : x ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (log_lower hH hc).1)
  obtain ⟨v,hv,_,ho⟩ := graph_lift (ψ := Translate.inc) (P := F) (u := x) (v := y)
    hz hs (by omega : 0 < q)
  have hv' : v.eval x ≠ 0 := hv ▸ hy
  exact last_matrix (W F L a b) hf hd hw hH hJ hU hu hc hr hfd hwd hfh hwh
    ((pow_dvd_pow _ (by omega : r ≤ q)).trans ho)
    (fun i => C (e i) * shifted v (a i) (b i) A D) (j := j)
    (unit_entry hx hv' hj _ _ _ _)
    (row_vanishing (F := F) ha hb ho (hcomb v hv ho) hq)

/-- The final resultant from (9), starting with a smooth center and high
total order of the translated sum. The determinant estimates are (10).
No jet, matrix identities or order bounds for individual rows are assumed. -/
theorem last_tangent {x y : ℂ} (hf : Prime F) (hd : 0 < F.natDegree)
    (hw : ¬ F ∣ (W F L a b).det) {H U J : ℝ} (hH : 4 ≤ H) (hJ : 0 < J)
    (hU : 0 ≤ U) (hu : 10^490 * U < J * H)
    (hc : H/2 ≤ Real.log ‖x‖) (hy : y ≠ 0)
    (hz : (graphHom (C y) F).eval x = 0)
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    (hr : J/200 ≤ r) (hq : r + N ≤ q + 1)
    (hfd : (F.natDegree:ℝ) ≤ 10^21) (hwd : ((W F L a b).det.natDegree:ℝ) ≤ 10^16 * J)
    (hfh : 10^229 * Real.log (height Translate.inc F) ≤ H)
    (hwh : Real.log (height Translate.inc (W F L a b).det) ≤ 10^40 * U)
    (ha : ∀ j, 0 ≤ a j + A) (hb : ∀ j, 0 ≤ b j + D)
    (hcomb : HasOrder X q (translatedSum x y L a b A D e)) (j : Fin N) (hj : e j ≠ 0) :
    False :=
  last_restricted hf hd hw hH hJ hU hu hc hy hz hs hr hq hfd hwd hfh hwh ha hb
    (fun _ hv _ => combination_on_graph hcomb hv) j hj

end D18.Uniform.Jet
end
