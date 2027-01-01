import D18.Regime
import D18.AuxLinear

/-! ## The linear system and Taylor vanishing for the actual parameters -/
noncomputable section
namespace D18.Uniform.Regime
open Translate AuxLinear
variable {n : R} (p : Regime n)

def U := p.m*p.L+p.H

def denominator := n^(10000000*(p.x.i+p.y.i)) * (p.a*p.b*p.c)^10000000

theorem H_big : 10^100 ≤ p.H := by linarith only [p.large,p.one]

theorem J_pos : 0 < (p.J:ℝ) := by
  exact_mod_cast (lt_of_lt_of_le (pow_pos (by decide : 0 < (10:ℕ)) 500 : 0 < (10:ℕ)^500) p.minOrder)

theorem J_le : (p.J:ℝ) ≤ p.m := by linarith only [p.sep,p.J_pos]

theorem J_le_U : (p.J:ℝ) ≤ p.U := by
  have hm : 0 < p.m := p.J_pos.trans_le p.J_le
  unfold U
  linarith only [p.H_big,p.J_le,mul_lt_mul_of_pos_left p.one hm]

theorem k_le : (p.k:ℝ) ≤ p.J := by rw [p.orders]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) p.k]

theorem H_eq : ‖inc p.c‖ = Real.exp p.H := by
  rw [p.height,Real.exp_log (lt_of_lt_of_le zero_lt_one (discrete p.quad.1.2.2.1))]

theorem L_le : 1+‖inc n‖ ≤ Real.exp p.L := by
  rw [p.level,Real.exp_log (by positivity)]
  linarith

theorem le_c : ‖inc p.a‖ ≤ ‖inc p.c‖ ∧ ‖inc p.b‖ ≤ ‖inc p.c‖ := by
  have h {z : R} (hz : norm z ≤ norm p.c) : ‖inc z‖ ≤ ‖inc p.c‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [inc_norm, inc_norm]
    exact_mod_cast hz
  exact ⟨h (p.sorted.1.trans p.sorted.2.1), h p.sorted.2.1⟩


/-- The arithmetic size condition on the coefficient table, before
the logarithmic comparison or the use of the pigeonhole principle. -/
def Majorant (A : Table p.k) : Prop :=
  ∀ b t r s, r+s < p.J → ∀ w,
    ‖inc (A b t r s w)‖ ≤ ‖inc p.denominator‖ * 2^10000000 *
      (20*(1+‖inc n‖))^(max p.x.i p.y.i * 10000000) * (1+‖inc n‖)^10000000

theorem solve (A : Table p.k) (ha : p.Majorant A) :
    ∃ z : Col p.k → ℤ, z ≠ 0 ∧ HighOrder A z p.J ∧
      (∑ w, |(z w : ℝ)|) ≤ Real.exp (10^13*p.U) :=
  auxiliary_from_majorant p.orders (by linarith only [p.gap] : 1 ≤ p.m)
    (p.k_le.trans p.J_le) p.x.range.2 p.y.range.2 (by linarith only [p.H_big])
    p.one.le p.le_c.1 p.le_c.2 p.H_eq p.L_le A ha

/-- After removing the common factor, these are the two inputs to the
arithmetic vanishing argument. The coefficient estimate is the Cauchy
bound, before comparing powers of the third entry. -/
structure Expansion where
  count : ℕ
  term : Fin count → Term
  ready : ∀ i, Ready p.denominator (base n p.a p.b p.c) (p.J-2*p.k) (term i)
  cauchy : ∀ r s : ℕ, r+s ≤ p.k →
    ‖coeff Finset.univ term p.a p.b p.c r s‖ ≤ (2 * (Real.exp p.H)^2)^(2*p.k) *
      Real.exp (10^14*p.U + 100*10^7*p.U)


theorem vanish (e : p.Expansion) (r s : ℕ) (hrs : r+s ≤ p.k) :
    coeff Finset.univ e.term p.a p.b p.c r s = 0 := by
  have hc : 16 ≤ ‖inc p.c‖ := by
    rw [p.H_eq]
    linarith only [Real.add_one_le_exp p.H, p.H_big]
  have hn : ‖inc n‖ < ‖inc p.c‖ := by
    rw [p.H_eq]
    have h := Real.exp_lt_exp.mpr (show p.L < p.H by linarith only [p.one,p.large])
    linarith only [h,p.L_le]
  have hd : p.denominator ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ p.nonzero)
      (pow_ne_zero _ (mul_ne_zero (mul_ne_zero p.quad.1.1 p.quad.1.2.1) p.quad.1.2.2.1))
  have hD : ‖inc p.denominator‖ ≤ Real.exp (10^9*p.U) :=
    scale_upper (i := p.x.i) (j := p.y.i) (n := n) (L := p.L) (m := p.m)
      p.le_c.1 p.le_c.2 p.H_eq (by linarith only [p.L_le])
      (by linarith only [p.H_big]) (by linarith only [p.one])
      (by linarith only [p.x.range.2,p.y.range.2])
  have hu : 0 < p.U := p.J_pos.trans_le p.J_le_U
  have hs : 10^490*p.U < (p.J:ℝ)*p.H := p.saving
  exact center_vanish (J := p.J) (k := p.k) p.quad.1.1 p.quad.1.2.1 p.le_c.1 p.le_c.2
    hc hn (by rw [p.orders,mul_comm]) (by linarith only [p.H_big]) hu.le
    (by linarith only [hu,hs]) p.H_eq hd hD (fun i _ => e.ready i)
    (by rw [p.orders]; omega) (envelope (p.k_le.trans p.J_le_U) (e.cauchy r s hrs))

end D18.Uniform.Regime
end
