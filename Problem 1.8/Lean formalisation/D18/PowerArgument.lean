import D18.ReductionPower
import D18.Select
import D18.GraphRows
import D18.Classification

/-! ## Connecting the two determinants to the decision procedure

The hypotheses are separated at the transitions still requiring a
construction in Lean. In particular no PowerBound is supplied below.
All orders, degrees and coefficient bounds refer to explicit polynomials.
-/
noncomputable section
namespace D18.Uniform
open Polynomial LocalMultiplicity Translate AuxLinear
local notation "R₂" => (R[X])[X]

variable {n : R}

/-- The nonconstant prime factors of the first determinant with repetitions.
The scalar content is removed. The factor height bound is the Mahler
inequality for this product. The order at the center is kept separate. -/
structure ProductData (p : Regime n) where
  size : ℕ
  factors : Fin size → R₂
  prime : ∀ i, Prime (factors i)
  degree : ℝ
  deg_le : ((∏ i, factors i).natDegree : ℝ) ≤ degree
  small : degree ≤ 10^16 * (p.J:ℝ)
  norm_le : Real.log (height inc (∏ i, factors i)) ≤ 10^35 * p.U
  factor_le : (∑ i, Real.log (height inc (factors i))) ≤
    Real.log (height inc (∏ i, factors i)) + 2 * degree * Real.log 2

/-- The nonvanishing needed on the selected component, and the two
determinant size estimates of §9. The difference between the full and
retained sums is a multiple of the graph equation. -/
structure Restriction (p : Regime n) (F : R₂) (S : (ℂ[X])[X]) where
  N : ℕ
  count : N ≤ 10^15
  L : Fin N → R₂
  a : Fin N → ℤ
  b : Fin N → ℤ
  A : ℤ
  B : ℤ
  e : Fin N → ℂ
  j : Fin N
  survives : e j ≠ 0
  left : ∀ i, 0 ≤ a i + A
  right : ∀ i, 0 ≤ b i + B
  discard : translate inc p.x.u p.y.u F ∣
    S - Jet.translatedSum p.x.u p.y.u L a b A B e
  independent : ¬ F ∣ (Jet.W F L a b).det
  degree : ((Jet.W F L a b).det.natDegree:ℝ) ≤ 10^16 * (p.J:ℝ)
  small : Real.log (height inc (Jet.W F L a b).det) ≤ 10^40 * p.U


/-- Removing columns divisible by F does not lower the order on the
graph. This avoids claiming high two-variable order for the retained sum. -/
theorem Restriction.on_graph {p : Regime n} {F : R₂} {S : (ℂ[X])[X]}
    (d : Restriction p F S) (ho : HasOrder X p.k S)
    (v : ℂ[X]) (hv : v.eval p.x.u = p.y.u)
    (hf : (X-C p.x.u)^p.k ∣ Jet.graphHom v F) :
    (X-C p.x.u)^p.k ∣ Jet.combination v d.L d.a d.b d.A d.B d.e := by
  let t := v.comp (X+C p.x.u) - C p.y.u
  have ht : X ∣ t := by
    simpa [C_0] using (dvd_iff_isRoot.mpr (show IsRoot t (0:ℂ) by
      simp [t, IsRoot.def, eval_comp, hv]))
  have h := ho.eval_dvd ht
  have hF := _root_.map_dvd (compRingHom (X+C p.x.u)) hf
  simp only [coe_compRingHom_apply, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right,
    Jet.graphHom, coe_eval₂RingHom, graph_subst_translation F p.x.u p.y.u] at hF
  have hd := _root_.map_dvd (evalRingHom t) d.discard
  simp only [coe_evalRingHom,eval_sub] at hd
  have he := dvd_sub h (hF.trans hd)
  rw [sub_sub_cancel] at he
  unfold t at he
  rw [← Jet.combination_subst] at he
  have he' := _root_.map_dvd (compRingHom (X-C p.x.u)) he
  simpa only [coe_compRingHom_apply, pow_comp, X_comp, comp_assoc, add_comp,
    C_comp, sub_add_cancel, comp_X] using he'

/-- The selected indices are exactly those with positive second degree,
small height and degree, and a simple root at the center. -/
def Eligible (p : Regime n) (F : R₂) : Prop :=
  0 < F.natDegree ∧ F.natDegree ≤ 10^21 ∧
  10^229 * Real.log (height inc F) ≤ p.H ∧
  (Jet.graphHom (C p.y.u) F).eval p.x.u = 0 ∧
  (Jet.graphHom (C p.y.u) F.derivative).eval p.x.u ≠ 0


/-- The order on the original sum, product selection and the tangent
determinant force a contradiction for every such set of polynomials. -/
theorem exclude_product {p : Regime n} (w : ProductData p) {S : (ℂ[X])[X]}
    (ho : HasOrder X p.k S)
    (hfirst : ∀ i j : ℕ, i+j < p.k/2+1 →
      ((translate inc p.x.u p.y.u (∏ i, w.factors i)).coeff j).coeff i = 0)
    (keep : ∀ i, Eligible p (w.factors i) → Nonempty (Restriction p (w.factors i) S)) :
    False := by
  have hj : 10^15*2 + 2 ≤ p.k := by
    have hg : 10^20 ≤ p.J :=
      (pow_le_pow_right₀ (by decide : 1 ≤ (10:ℕ)) (by decide : 20 ≤ 500)).trans p.minOrder
    rw [p.orders] at hg
    omega
  have hr : (p.J:ℝ)/200 ≤ ↑(p.k/2 + 1) := by
    have he : p.J ≤ 200 * (p.k/2+1) := by rw [p.orders]; omega
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 200),mul_comm]
    exact_mod_cast he
  obtain ⟨i,_,hp,hd,hfd,hfh,hz,hs⟩ :=
    select_auto Finset.univ w.factors (fun i _ => w.prime i) p.H_big p.J_pos
      p.saving p.J_le_U p.x.lo w.deg_le w.small w.norm_le w.factor_le hr hfirst
  obtain ⟨d⟩ := keep i ⟨hd,hfd,hfh,hz,hs⟩
  have hH : 4 ≤ p.H := by linarith only [p.H_big]
  have hy : p.y.u ≠ 0 := norm_pos_iff.mp
    (zero_lt_one.trans (log_lower hH p.y.lo).1)
  have hc : p.k/2 + 1 + d.N ≤ p.k + 1 := by have := d.count; omega
  exact Jet.last_restricted hp hd d.independent hH p.J_pos (p.J_pos.trans_le p.J_le_U).le
    p.saving p.x.lo hy hz hs hr hc (by exact_mod_cast hfd) d.degree hfh d.small
    d.left d.right (d.on_graph ho) d.j d.survives


/-- The outstanding links between a bounded kernel vector, the translated
expansion, and the factorization of the first determinant. The two
implications isolate the order transfers. The restriction field requires
the geometry and height estimates of §§8–10. -/
structure Transfer (p : Regime n) where
  expansion : p.Expansion
  sum : (ℂ[X])[X]
  first : ProductData p
  change : (∀ r s : ℕ, r+s ≤ p.k →
      Translate.coeff Finset.univ expansion.term p.a p.b p.c r s = 0) →
    HasOrder X p.k sum
  differentiate : HasOrder X p.k sum →
    ∀ i j : ℕ, i+j < p.k/2+1 →
      ((translate inc p.x.u p.y.u (∏ i, first.factors i)).coeff j).coeff i = 0
  restriction : ∀ i, Eligible p (first.factors i) →
    Nonempty (Restriction p (first.factors i) sum)

/-- A family built from a coefficient table. Only short kernel vectors
satisfying all the low coefficient equations need to be handled. -/
structure Construction (p : Regime n) where
  table : Table p.k
  bound : p.Majorant table
  transfer : ∀ z : Col p.k → ℤ, z ≠ 0 → HighOrder table z p.J →
    (∑ w, |(z w : ℝ)|) ≤ Real.exp (10^13*p.U) → Nonempty (Transfer p)

/-- The formal contradiction beginning at the integer linear system.
This does not construct the coefficient table or the transfers. -/
theorem exclude_construction (p : Regime n) (c : Construction p) : False := by
  obtain ⟨z,hz,ho,hs⟩ := p.solve c.table c.bound
  obtain ⟨t⟩ := c.transfer z hz ho hs
  have h := t.change (p.vanish t.expansion)
  exact exclude_product t.first h (t.differentiate h) t.restriction

/-- Conditional reduction at the precise exponent and norm threshold.
The only additional input is the unfinished auxiliary construction. -/
theorem power_of_construction (hn : n ≠ 0)
    (build : ∀ p : Regime n, Nonempty (Construction p)) :
    PowerBound n (threshold n exponent) exponent := by
  by_contra hf
  obtain ⟨p⟩ := regime_of_failure hn hf
  exact (build p).elim (exclude_construction p)


/-- The classifier with the two remaining estimates and the construction
interface. The residual set contains no zero parameter. -/
theorem complete_from_construction (n : R) (H N : ℕ)
    (bounds : ResidualInput n →
      (∀ p : Regime n, Nonempty (Construction p)) ∧ DescentBound n exponent H ∧
        ExtensionBound n (max (threshold n exponent) H) N) :
    classify n N = some true ↔ HasQuad n := by
  apply complete_with_estimates n (threshold n exponent) exponent H N
  intro hr
  obtain ⟨hb,hd,he⟩ := bounds hr
  have hn : n ≠ 0 := by
    intro hz
    exact hr.not_square ⟨0,by rw [hz,mul_zero]⟩
  exact ⟨power_of_construction hn hb,hd,he⟩

end D18.Uniform
end
