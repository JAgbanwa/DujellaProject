import D18.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! # The uniform power estimate

Shared arithmetic for the argument in UniformPower.tex.
All predicates below use D18.Bounds directly. -/

/-! ## Power -/
section

/-!
# Square classes in the height argument

Division with norm-decreasing remainder proves closure under square roots
in the fraction field, expressed by clearing a nonzero denominator. For a
nonzero parameter, if any pair product of a quadruple is a square in the
fraction field, the norms of all its entries are bounded in terms of the
parameter alone. Here and below the norm is the squared complex modulus.
-/

namespace D18.Power

theorem nn (z : R) : 0 ≤ norm z := by
  unfold norm
  linarith [sq_nonneg z.re, sq_nonneg z.im]

theorem pos {z : R} (h : z ≠ 0) : 0 < norm z :=
  lt_of_le_of_ne (nn z) (Ne.symm (mt (norm_eq_zero_iff z).mp h))

private theorem nearest (x : ℤ) {m : ℤ} (hm : 0 < m) :
    ∃ k : ℤ, 4 * (x - k*m)^2 ≤ m^2 := by
  refine ⟨(2*x+m)/(2*m), ?_⟩
  have hp : 0 < 2*m := by omega
  have hr := Int.emod_nonneg (2*x+m) hp.ne'
  have hu := Int.emod_lt_of_pos (2*x+m) hp
  have he := Int.emod_add_ediv (2*x+m) (2*m)
  let k := (2*x+m)/(2*m)
  have he' : (2*x+m) % (2*m) + 2*(k*m) = 2*x+m := by
    convert he using 1
    unfold k
    ring
  have hl : 0 ≤ m + 2*(x - k*m) := by omega
  have hh : 0 ≤ m - 2*(x - k*m) := by omega
  change 4*(x-k*m)^2 ≤ m^2
  linarith [mul_nonneg hl hh]

private def conjR (z : R) : R := ⟨z.re, -z.im⟩

private theorem times_conj (z : R) : z * conjR z = (norm z : R) := by
  ext <;> simp only [R.mul_re, R.mul_im, R.intCast_re, R.intCast_im, norm, conjR] <;> ring

private theorem norm_conj (z : R) : norm (conjR z) = norm z := by
  simp [norm, conjR]

/-- Rounding after multiplying by the conjugate gives squared error at most 3/4. -/
theorem div_rem (u v : R) (hv : v ≠ 0) :
    ∃ q : R, norm (u - q*v) < norm v := by
  let w := u * conjR v
  have hp := pos hv
  obtain ⟨x,hx⟩ := nearest w.re hp
  obtain ⟨y,hy⟩ := nearest w.im hp
  let q : R := ⟨x,y⟩
  refine ⟨q, lt_of_mul_lt_mul_right ?_ hp.le⟩
  have he : norm (u-q*v) * norm v = norm (w - q*(norm v : R)) := by
    rw [← norm_conj v, ← norm_mul, sub_mul, mul_assoc, times_conj, norm_conj]
  rw [he]
  have hb : 4 * norm (w - q*(norm v : R)) ≤ 3 * norm v ^ 2 := by
    simp only [norm, R.sub_re, R.sub_im, R.mul_re, R.mul_im, R.intCast_re,
      R.intCast_im, mul_zero, sub_zero, add_zero, zero_add, q] at *
    linarith
  nlinarith

/-- If a square in the fraction field lies in the ring, it is a square in
the ring. The descent replaces the fraction u/v by (nv-qu)/(u-qv). -/
theorem clear_square {n u v : R} (hv : v ≠ 0) (h : u*u = n*(v*v)) :
    Square n := by
  have aux (k : ℕ) (u v : R) (hv : v ≠ 0) (h : u*u = n*(v*v))
      (hk : (norm v).toNat = k) : Square n := by
    induction k using Nat.strong_induction_on generalizing u v with
    | h k ih =>
      obtain ⟨q,hq⟩ := div_rem u v hv
      by_cases hr : u - q*v = 0
      · refine ⟨q, mul_right_cancel₀ (mul_ne_zero hv hv) ?_⟩
        rw [sub_eq_zero.mp hr] at h
        linear_combination h
      · have hp := pos hv
        refine ih (norm (u-q*v)).toNat (by omega) (n*v-q*u) (u-q*v) hr ?_ rfl
        linear_combination (q*q-n)*h
  exact aux _ u v hv h rfl

/-- The denominator-cleared formulation of a square in the fraction field. -/
def FracSquare (n : R) : Prop := ∃ u v : R, v ≠ 0 ∧ u*u = n*(v*v)

theorem fracSquare_iff (n : R) : FracSquare n ↔ Square n := by
  constructor
  · rintro ⟨u,v,hv,h⟩
    exact clear_square hv h
  · rintro ⟨u,h⟩
    exact ⟨u,1,one_ne_zero,by simpa using h⟩

theorem sub_norm (z w : R) : norm (z-w) ≤ 2*(norm z + norm w) := by
  simp only [norm, R.sub_re, R.sub_im]
  linarith [sq_nonneg (z.re + w.re), sq_nonneg (z.im + w.im)]

theorem add_norm (z w : R) : norm (z+w) ≤ 2*(norm z + norm w) := by
  simp only [norm, R.add_re, R.add_im]
  linarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)]

theorem factor_bound {x y z : R} (h : x*y = z) (hz : z ≠ 0) :
    norm x ≤ norm z ∧ norm y ≤ norm z := by
  have hp := pos hz
  rw [← h, norm_mul] at hp ⊢
  have hx : 0 < norm x := pos_of_mul_pos_left hp (nn y)
  have hy : 0 < norm y := pos_of_mul_pos_right hp (nn x)
  exact ⟨le_mul_of_one_le_right hx.le (by omega), le_mul_of_one_le_left hy.le (by omega)⟩

theorem diff_sq {x y z : R} (h : x*x - y*y = z) (hz : z ≠ 0) :
    norm x ≤ norm z ∧ norm y ≤ norm z := by
  obtain ⟨hp,hm⟩ := factor_bound (show (x+y)*(x-y) = z by linear_combination h) hz
  have he : norm (x+y) + norm (x-y) = 2*(norm x + norm y) := by
    simp only [norm, R.add_re, R.add_im, R.sub_re, R.sub_im]
    ring
  constructor <;> linarith [nn x, nn y]

/-- If the product before adding the parameter is a square, both entries
have modulus at most the squared modulus of the parameter. -/
theorem square_pair_bound {n a b : R} (hn : n ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : Square (a*b+n)) (hp : FracSquare (a*b)) :
    norm a ≤ norm n ^ 2 ∧ norm b ≤ norm n ^ 2 := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := (fracSquare_iff _).mp hp
  have hy' := (diff_sq (show x*x-y*y = n by rw [hx, hy, add_sub_cancel_left]) hn).2
  have hab : norm (a*b) ≤ norm n ^ 2 := by
    rw [← hy, norm_mul, sq]
    exact mul_self_le_mul_self (nn y) hy'
  obtain ⟨ha',hb'⟩ := factor_bound (rfl : a*b = a*b) (mul_ne_zero ha hb)
  exact ⟨ha'.trans hab, hb'.trans hab⟩

/-- The factorization of bn(b-a) bounds the root on an adjacent edge. -/
theorem adjacent_root_bound {n a b c s : R} (hn : n ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hp : FracSquare (a*b)) (hs : s*s = a*c+n) (ht : Square (b*c+n)) :
    norm s ≤ norm n * norm (b-a) := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨w,hw⟩ := (fracSquare_iff _).mp hp
  have he : (b*s)*(b*s) - (w*t)*(w*t) = b*n*(b-a) := by
    linear_combination b*b*hs - w*w*ht - (b*c+n)*hw
  have hk := (diff_sq he (mul_ne_zero (mul_ne_zero hb hn) (sub_ne_zero.mpr hab.symm))).1
  rw [norm_mul, norm_mul, norm_mul, mul_assoc] at hk
  exact le_of_mul_le_mul_left hk (pos hb)

/-- For any third entry c the same pair gives a bound independent of c. -/
theorem third_bound {n a b c : R} (hn : n ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (hp : FracSquare (a*b))
    (hr : Square (a*b+n)) (hs : Square (a*c+n)) (ht : Square (b*c+n)) :
    norm c ≤ 32 * norm n ^ 6 + 2 * norm n := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨ha',hb'⟩ := square_pair_bound hn ha hb hr hp
  have hdiff : norm (b-a) ≤ 4 * norm n ^ 2 := by linarith [sub_norm b a]
  have hs' : norm s ≤ 4 * norm n ^ 3 := by
    apply (adjacent_root_bound hn hb hab hp hs ht).trans
    linarith [mul_le_mul_of_nonneg_left hdiff (nn n)]
  have he : norm c ≤ norm (s*s-n) := by
    rw [hs, add_sub_cancel_right, norm_mul]
    exact le_mul_of_one_le_left (nn c) (by have := pos ha; omega)
  apply (he.trans (sub_norm _ _)).trans
  rw [norm_mul]
  linarith [mul_self_le_mul_self (nn s) hs']

/-- A square among the six products before the shift. -/
def SquareEdge (a b c d : R) : Prop :=
  FracSquare (a*b) ∨ FracSquare (a*c) ∨ FracSquare (a*d) ∨
  FracSquare (b*c) ∨ FracSquare (b*d) ∨ FracSquare (c*d)

/-- A bound for the fourth entry even without an ordering assumption. -/
theorem square_edge_bound {n a b c d : R} (hn : n ≠ 0) (hq : Quad n a b c d)
    (he : SquareEdge a b c d) : norm d ≤ 32 * norm n ^ 6 + 2 * norm n := by
  obtain ⟨⟨ha,hb,hc,hd,hab,hac,_,hbc,_,_⟩,ab,ac,ad,bc,bd,cd⟩ := hq
  have hn' := pos hn
  have h2 : norm n ^ 2 ≤ 32 * norm n ^ 6 + 2 * norm n := by
    have hh : norm n ^ 2 ≤ norm n ^ 6 := by
      exact pow_le_pow_right₀ (by omega) (by decide)
    linarith [sq_nonneg (norm n)]
  rcases he with e|e|e|e|e|e
  · exact third_bound hn ha hb hab e ab ad bd
  · exact third_bound hn ha hc hac e ac ad cd
  · exact (square_pair_bound hn ha hd ad e).2.trans h2
  · exact third_bound hn hb hc hbc e bc bd cd
  · exact (square_pair_bound hn hb hd bd e).2.trans h2
  · exact (square_pair_bound hn hc hd cd e).2.trans h2

/-- An explicit exponent of six works on the square-product locus, with
threshold twice the norm of the parameter. -/
theorem square_edge_power {n a b c d : R} (hn : n ≠ 0) (hq : Quad n a b c d)
    (he : SquareEdge a b c d) (hc : 2 * norm n ≤ norm c) : norm d ≤ norm c ^ 6 := by
  have hn' := pos hn
  have h6 : norm n ≤ norm n ^ 6 := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show 1 ≤ norm n by omega) (show (1:ℕ) ≤ 6 by decide))
  apply (square_edge_bound hn hq he).trans
  apply le_trans _ (pow_le_pow_left₀ (show 0 ≤ 2 * norm n by omega) hc 6)
  linarith

/-- All six products are nonsquares in the fraction field once the
largest norm exceeds this explicit polynomial. -/
theorem no_square_edge {n a b c d : R} (hn : n ≠ 0) (hq : Quad n a b c d)
    (hd : 32 * norm n ^ 6 + 2 * norm n < norm d) : ¬ SquareEdge a b c d :=
  fun he => not_le.mpr hd (square_edge_bound hn hq he)

/-- Large third norm suffices for the three square classes used in Part I. -/
theorem nonsquare_triple {n a b c d : R} (hn : n ≠ 0) (hq : Quad n a b c d)
    (hs : Sorted a b c d) (hc : 32 * norm n ^ 6 + 2 * norm n < norm c) :
    ¬ FracSquare (a*b) ∧ ¬ FracSquare (a*c) ∧ ¬ FracSquare (b*c) := by
  have h := no_square_edge hn hq (hc.trans_le hs.2.2)
  exact ⟨fun e => h (.inl e), fun e => h (.inr (.inl e)),
    fun e => h (.inr (.inr (.inr (.inl e))))⟩

section Biquadratic

variable {F : Type*} [CommRing F] {ι : R →+* F}

theorem quadratic_independent {a x y : R} {r : F}
    (hi : Function.Injective ι) (ha : ¬ FracSquare a) (hr : r*r = ι a)
    (h : ι x + ι y*r = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · refine ⟨hi ?_, hy⟩
    simpa [hy] using h
  · exfalso
    refine ha ⟨x,y,hy,hi ?_⟩
    simp only [map_mul]
    linear_combination (ι x - ι y*r)*h + ι y*ι y*hr

/-- If the classes of a and b are independent, a square root of b
cannot be written as (x + y √a)/z. -/
theorem no_quadratic_fraction {a b x y z : R} {r s : F}
    (hi : Function.Injective ι) (ha : ¬ FracSquare a) (hb : ¬ FracSquare b)
    (hab : ¬ FracSquare (a*b)) (hr : r*r = ι a) (hs : s*s = ι b)
    (h : ι x + ι y*r + ι z*s = 0) : z = 0 := by
  have he : ι (x*x+a*(y*y)-b*(z*z)) + ι (2*x*y)*r = 0 := by
    simp only [map_mul, map_add, map_sub, map_ofNat]
    linear_combination (ι x + ι y*r - ι z*s)*h - ι y*ι y*hr + ι z*ι z*hs
  obtain ⟨h₁,h₂⟩ := quadratic_independent hi ha hr he
  by_contra hz
  rcases mul_eq_zero.mp h₂ with hx|hy
  · have hx' := (mul_eq_zero.mp hx).resolve_left (show (2 : R) ≠ 0 by decide)
    subst x
    apply hab
    refine ⟨a*y,z,hz,?_⟩
    linear_combination a*h₁
  · subst y
    apply hb
    refine ⟨x,z,hz,?_⟩
    linear_combination h₁

/-- Independence of 1, √a, √b, √a √b in any ring containing the two roots
and an embedded copy of R. Clearing denominators allows coefficients in K. -/
theorem biquadratic_independent {a b x y z w : R} {r s : F}
    (hi : Function.Injective ι) (ha : ¬ FracSquare a) (hb : ¬ FracSquare b)
    (hab : ¬ FracSquare (a*b)) (hr : r*r = ι a) (hs : s*s = ι b)
    (h : ι x + ι y*r + ι z*s + ι w*r*s = 0) : x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have he : ι (x*z-a*y*w) + ι (y*z-x*w)*r + ι (z*z-a*(w*w))*s = 0 := by
    simp only [map_mul, map_sub]
    linear_combination (ι z - ι w*r)*h + (ι y*ι w + ι w*ι w*s)*hr
  have hzw := no_quadratic_fraction hi ha hb hab hr hs he
  have hw : w = 0 := by
    by_contra hw
    exact ha ⟨z,w,hw,sub_eq_zero.mp hzw⟩
  have hz : z = 0 := by simpa [hw] using hzw
  have hxy : ι x + ι y*r = 0 := by simpa [hz,hw] using h
  obtain ⟨hx,hy⟩ := quadratic_independent hi ha hr hxy
  exact ⟨hx,hy,hz,hw⟩

/-- The two radicals in the auxiliary polynomial construction satisfy
no nontrivial relation of bidegree at most (1,1). -/
theorem center_independent {n a b c d x y z w : R} {r s : F}
    (hi : Function.Injective ι) (hn : n ≠ 0) (hq : Quad n a b c d)
    (hs : Sorted a b c d) (hc : 32 * norm n ^ 6 + 2 * norm n < norm c)
    (hr : r*r = ι (a*c)) (ht : s*s = ι (b*c))
    (h : ι x + ι y*r + ι z*s + ι w*r*s = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  obtain ⟨hab,hac,hbc⟩ := nonsquare_triple hn hq hs hc
  have hp : ¬ FracSquare (a*c*(b*c)) := by
    rintro ⟨u,v,hv,hu⟩
    refine hab ⟨u,c*v,mul_ne_zero hq.1.2.2.1 hv,?_⟩
    linear_combination hu
  exact biquadratic_independent hi hac hbc hp hr ht h


/-- Bivariate polynomial functions formed from ring coefficients by
addition and multiplication by the two coordinate functions. -/
inductive Poly (ι : R →+* F) : (F → F → F) → Prop
  | coeff (z : R) : Poly ι (fun _ _ => ι z)
  | add {f g} : Poly ι f → Poly ι g → Poly ι (fun r s => f r s + g r s)
  | mulX {f} : Poly ι f → Poly ι (fun r s => r * f r s)
  | mulY {f} : Poly ι f → Poly ι (fun r s => s * f r s)

namespace Poly

theorem mul {f g : F → F → F} (hf : Poly ι f) (hg : Poly ι g) :
    Poly ι (fun r s => f r s * g r s) := by
  induction hf with
  | coeff z =>
    induction hg with
    | coeff u => simpa only [map_mul] using (coeff (ι := ι) (z*u))
    | add _ _ h₁ h₂ => simpa only [mul_add] using h₁.add h₂
    | mulX _ h => simpa only [mul_left_comm] using h.mulX
    | mulY _ h => simpa only [mul_left_comm] using h.mulY
  | add _ _ h₁ h₂ => simpa only [add_mul] using h₁.add h₂
  | mulX _ h => simpa only [mul_assoc] using h.mulX
  | mulY _ h => simpa only [mul_assoc] using h.mulY

theorem pow {f : F → F → F} (hf : Poly ι f) (k : ℕ) :
    Poly ι (fun r s => (f r s)^k) := by
  induction k with
  | zero => simpa using coeff (ι := ι) 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem sub {f g : F → F → F} (hf : Poly ι f) (hg : Poly ι g) :
    Poly ι (fun r s => f r s - g r s) := by
  simpa [sub_eq_add_neg] using hf.add ((coeff (-1)).mul hg)

theorem X : Poly ι (fun r _ => r) := by
  simpa using (coeff (ι := ι) 1).mulX

theorem Y : Poly ι (fun _ s => s) := by
  simpa using (coeff (ι := ι) 1).mulY

/-- Reduction modulo the two monic quadratics. -/
theorem reduce {f : F → F → F} (hf : Poly ι f) (a b : R) :
    ∃ x y z w : R, ∀ r s : F, r*r = ι a → s*s = ι b →
      f r s = ι x + ι y*r + ι z*s + ι w*r*s := by
  induction hf with
  | coeff v =>
    exact ⟨v,0,0,0,by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨x,y,z,w,h⟩ := h₁
    obtain ⟨x',y',z',w',h'⟩ := h₂
    refine ⟨x+x',y+y',z+z',w+w',?_⟩
    intro r s hr hs
    simp only [map_add, h r s hr hs, h' r s hr hs]
    ring
  | mulX _ h =>
    obtain ⟨x,y,z,w,h⟩ := h
    refine ⟨y*a,x,w*a,z,?_⟩
    intro r s hr hs
    simp only [map_mul, h r s hr hs]
    linear_combination (ι y+ι w*s)*hr
  | mulY _ h =>
    obtain ⟨x,y,z,w,h⟩ := h
    refine ⟨z*b,w*b,x,y,?_⟩
    intro r s hr hs
    simp only [map_mul, h r s hr hs]
    linear_combination (ι z+ι w*r)*hs

end Poly

/-- Every polynomial identity over the ring at (√ac, √bc) survives
independent sign changes on the two coordinates. -/
theorem center_conjugation {n a b c d : R} {r s : F} {f : F → F → F}
    (hi : Function.Injective ι) (hn : n ≠ 0) (hq : Quad n a b c d)
    (hs : Sorted a b c d) (hc : 32 * norm n ^ 6 + 2 * norm n < norm c)
    (hr : r*r = ι (a*c)) (ht : s*s = ι (b*c)) (hf : Poly ι f) (h : f r s = 0)
    {r' s' : F} (hr' : r'*r' = ι (a*c)) (ht' : s'*s' = ι (b*c)) : f r' s' = 0 := by
  obtain ⟨x,y,z,w,hf'⟩ := hf.reduce (a*c) (b*c)
  rw [hf' r s hr ht] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := center_independent hi hn hq hs hc hr ht h
  simp [hf' r' s' hr' ht']


private theorem norm_pow (z : R) (k : ℕ) : norm (z^k) = norm z ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ, norm_mul, ih, pow_succ]

/-- The sums of powers of two conjugate roots grow strictly faster in
squared modulus than powers of their product. -/
private theorem trace_growth {n A : R} {u v : F}
    (hn : n ≠ 0) (hA : 4 * norm n < norm A)
    (huv : u*v = ι n) (hs : u+v = ι A) (k : ℕ) :
    ∃ t w : R, ι t = u^k+v^k ∧ ι w = u^(k+1)+v^(k+1) ∧
      4 * norm n ^ (k+1) < norm w ∧ norm n * norm t < norm w := by
  have hn' := pos hn
  induction k with
  | zero =>
    refine ⟨2,A,?_,?_,?_,?_⟩
    · simp only [map_ofNat, pow_zero, one_add_one_eq_two]
    · simpa using hs.symm
    · simpa using hA
    · rw [show norm 2 = 4 by decide, mul_comm]
      exact hA
  | succ k ih =>
    obtain ⟨t,w,ht,hw,hw',hw''⟩ := ih
    refine ⟨w,A*w-n*t,hw,?_,?_⟩
    · rw [map_sub, map_mul, map_mul, ht, hw, ← huv, ← hs]
      simp only [pow_succ]
      ring
    have hg : norm n * norm w < norm (A*w-n*t) := by
      have ha := add_norm (A*w-n*t) (n*t)
      rw [sub_add_cancel, norm_mul, norm_mul n] at ha
      linarith [mul_le_mul_of_nonneg_right hA.le (nn w),
        le_mul_of_one_le_left (nn w) (show 1 ≤ norm n by omega)]
    refine ⟨lt_trans ?_ hg,hg⟩
    rw [pow_succ _ (k+1)]
    linarith [mul_lt_mul_of_pos_left hw' hn']

/-- In particular, no positive powers of these two roots agree. -/
theorem conjugate_powers_ne {n A : R} {u v : F}
    (hi : Function.Injective ι) (hn : n ≠ 0) (hA : 4 * norm n < norm A)
    (huv : u*v = ι n) (hs : u+v = ι A) (k : ℕ) :
    u^(k+1) ≠ v^(k+1) := by
  obtain ⟨_,w,_,hw,hw',_⟩ := trace_growth hn hA huv hs k
  intro h
  have he : w*w = 4*n^(k+1) := by
    apply hi
    rw [map_mul, map_mul, map_ofNat, map_pow, hw, ← huv, mul_pow, h]
    ring
  have he' := congrArg norm he
  rw [norm_mul, norm_mul, norm_pow, show norm 4 = 16 by decide] at he'
  have hn'' : 0 < norm n ^ (k+1) := pow_pos (pos hn) _
  have h1 : 1 ≤ norm n ^ (k+1) := by omega
  nlinarith [mul_self_lt_mul_self (show 0 ≤ 4 * norm n ^ (k+1) by omega) hw']


private theorem center_large {n a c t : R} (hn : n ≠ 0) (ha : a ≠ 0)
    (hc : 32 * norm n ^ 6 + 2 * norm n < norm c) (ht : t*t = a*c+n) :
    4*norm n < norm (2*t) := by
  have hn' := pos hn
  have ha' := pos ha
  have ht' := sub_norm (t*t) n
  have ht'' : norm (t*t-n) = norm a * norm c := by
    rw [ht, add_sub_cancel_right, norm_mul]
  rw [ht'', norm_mul] at ht'
  rw [norm_mul, show norm 2 = 4 by decide]
  have h2 : norm n ^ 2 ≤ norm n ^ 6 := pow_le_pow_right₀ (by omega) (by decide)
  by_contra! h
  have h' : norm t ≤ norm n := by omega
  linarith [sq_nonneg (norm n), mul_self_le_mul_self (nn t) h',
    le_mul_of_one_le_left (nn c) (show 1 ≤ norm a by omega)]

/-- A nonzero scalar multiple of a monomial in the two radicals can
belong to the ground field only when both powers vanish. Squaring the
bases and dividing by n gives the two Pell units in Part I. -/
theorem center_monomial [IsDomain F] {n a b c d t u x y : R} {r s : F}
    (hi : Function.Injective ι) (hn : n ≠ 0) (hq : Quad n a b c d)
    (hs : Sorted a b c d) (hc : 32 * norm n ^ 6 + 2 * norm n < norm c)
    (ht : t*t = a*c+n) (hu : u*u = b*c+n)
    (hr : r*r = ι (a*c)) (hv : s*s = ι (b*c)) (hy : y ≠ 0)
    (p q : ℕ) (h : ι y * ((ι t+r)^p * (ι u+s)^q) = ι x) :
    p = 0 ∧ q = 0 := by
  have hr' : (ι t+r)*(ι t-r) = ι n := by
    rw [← sq_sub_sq, sq, sq, hr, ← map_mul, ht, map_add, add_sub_cancel_left]
  have hv' : (ι u+s)*(ι u-s) = ι n := by
    rw [← sq_sub_sq, sq, sq, hv, ← map_mul, hu, map_add, add_sub_cancel_left]
  have hi' {z : R} (hz : z ≠ 0) : ι z ≠ 0 :=
    fun e => hz (hi (e.trans (map_zero ι).symm))
  have hr₀ := (mul_ne_zero_iff.mp (hr'.symm ▸ hi' hn)).1
  have hv₀ := (mul_ne_zero_iff.mp (hv'.symm ▸ hi' hn)).1
  let f := fun R₁ R₂ : F => ι y * ((ι t+R₁)^p * (ι u+R₂)^q) - ι x
  have hf : Poly ι f :=
    ((Poly.coeff y).mul ((((Poly.coeff t).add Poly.X).pow p).mul
      (((Poly.coeff u).add Poly.Y).pow q))).sub (Poly.coeff x)
  have he := @center_conjugation F _ ι n a b c d r s f hi hn hq hs hc hr hv hf
    (sub_eq_zero.mpr h)
  constructor
  · have h' := sub_eq_zero.mp (he (r' := -r) (by rw [neg_mul_neg, hr]) hv)
    have h'' := mul_right_cancel₀ (pow_ne_zero q hv₀) (mul_left_cancel₀ (hi' hy) (h.trans h'.symm))
    rw [← sub_eq_add_neg] at h''
    cases p with
    | zero => rfl
    | succ i =>
      exact (conjugate_powers_ne hi hn (center_large hn hq.1.1 hc ht) hr'
        (by rw [map_mul, map_ofNat]; ring) i h'').elim
  · have h' := sub_eq_zero.mp (he (s' := -s) hr (by rw [neg_mul_neg, hv]))
    have h'' := mul_left_cancel₀ (pow_ne_zero p hr₀) (mul_left_cancel₀ (hi' hy) (h.trans h'.symm))
    rw [← sub_eq_add_neg] at h''
    cases q with
    | zero => rfl
    | succ i =>
      exact (conjugate_powers_ne hi hn (center_large hn hq.1.2.1 hc hu) hv'
        (by rw [map_mul, map_ofNat]; ring) i h'').elim


private theorem balance {n a t : R} {r : F}
    (ht : t*t = a+n) (hr : r*r = ι a) (p q : ℕ) :
    ∃ (s : F) (k l : ℕ), s*s = ι a ∧ (k = 0 → p = q) ∧
      (ι t+r)^p * (ι t-r)^q = ι (n^l) * (ι t+s)^k := by
  have he : (ι t+r)*(ι t-r) = ι n := by
    rw [← sq_sub_sq, sq, sq, hr, ← map_mul, ht, map_add, add_sub_cancel_left]
  rcases le_total p q with hp|hq
  · refine ⟨-r,q-p,p,by rw [neg_mul_neg, hr],by omega,?_⟩
    rw [map_pow, ← he, mul_pow, sub_eq_add_neg, mul_assoc,
      ← pow_add, Nat.add_sub_of_le hp]
  · refine ⟨r,p-q,q,hr,by omega,?_⟩
    rw [map_pow, ← he, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le hq]

/-- Multiplicative independence modulo the fraction field, expressed
without division. Moving the negative powers to the other side gives
the displayed relation. This also handles the squared bases divided by
n, since powers of n are absorbed in the coefficients. -/
theorem center_multiplicative_independence [IsDomain F]
    {n a b c d t u x y : R} {r s : F}
    (hi : Function.Injective ι) (hn : n ≠ 0) (hq : Quad n a b c d)
    (hs : Sorted a b c d) (hc : 32 * norm n ^ 6 + 2 * norm n < norm c)
    (ht : t*t = a*c+n) (hu : u*u = b*c+n)
    (hr : r*r = ι (a*c)) (hv : s*s = ι (b*c)) (hy : y ≠ 0)
    (p q m l : ℕ)
    (h : ι y * ((ι t+r)^p * (ι u+s)^q) = ι x * ((ι t+r)^m * (ι u+s)^l)) :
    p = m ∧ q = l := by
  obtain ⟨r',i,j,hr',hp,he⟩ := balance ht hr p m
  obtain ⟨s',k,o,hs',hq',hf⟩ := balance hu hv q l
  have ht' : (ι t+r)*(ι t-r) = ι n := by
    rw [← sq_sub_sq, sq, sq, hr, ← map_mul, ht, map_add, add_sub_cancel_left]
  have hu' : (ι u+s)*(ι u-s) = ι n := by
    rw [← sq_sub_sq, sq, sq, hv, ← map_mul, hu, map_add, add_sub_cancel_left]
  have he' : ι (y*(n^j*n^o)) * ((ι t+r')^i * (ι u+s')^k) = ι (x*(n^m*n^l)) := by
    calc
      _ = ι y * ((ι (n^j)*(ι t+r')^i) * (ι (n^o)*(ι u+s')^k)) := by
        simp only [map_mul]
        ring
      _ = ι y * ((ι t+r)^p * (ι u+s)^q) * ((ι t-r)^m * (ι u-s)^l) := by
        rw [← he, ← hf]
        ring
      _ = ι x * (((ι t+r)*(ι t-r))^m * ((ι u+s)*(ι u-s))^l) := by
        rw [h, mul_pow, mul_pow]
        ring
      _ = _ := by rw [ht', hu', map_mul, map_mul, map_pow, map_pow]
  obtain ⟨hi',hk⟩ := center_monomial hi hn hq hs hc ht hu hr' hs'
    (mul_ne_zero hy (mul_ne_zero (pow_ne_zero j hn) (pow_ne_zero o hn))) i k he'
  exact ⟨hp hi', hq' hk⟩

end Biquadratic

end D18.Power

end


section

namespace D18.Uniform

/-- The order and bidegree parameters can be chosen by one integer division. -/
theorem scales {m H L : ℝ} (hm : 10^1000 < m) (hL : 1 < L)
    (hH : 10^1000 * L < H) :
    ∃ k J : ℕ, J = 100*k ∧ 10^500 ≤ J ∧ 10^490 * (J:ℝ) < m ∧
      10^490 * (m*L+H) < J*H := by
  let k := ⌊m / 10^497⌋₊
  have hp : 0 < m := by linarith
  have hH' : 0 < H := by linarith
  have hk : (k : ℝ)*10^497 ≤ m :=
    (le_div_iff₀ (by norm_num : (0:ℝ) < 10^497)).mp (Nat.floor_le (by positivity))
  have hk' : m < ((k : ℝ)+1)*10^497 :=
    (div_lt_iff₀ (by norm_num : (0:ℝ) < 10^497)).mp (Nat.lt_floor_add_one _)
  have hk₁ : (10:ℝ)^500 ≤ k := by linarith only [hm,hk']
  refine ⟨k,100*k,rfl,?_,?_,?_⟩
  · have hh : 10^500 ≤ k := by exact_mod_cast hk₁
    omega
  · push_cast
    linarith only [hk,hk₁]
  · push_cast
    have hu := mul_lt_mul_of_pos_left hH hp
    have hv := mul_lt_mul_of_pos_right hm hH'
    have hw := mul_lt_mul_of_pos_right hk' hH'
    have hq := mul_le_mul_of_nonneg_right hk₁ hH'.le
    linarith only [hu,hv,hw,hq,hH']

theorem dimension {k J : ℕ} (hj : J = 100*k) :
    124 * (4*(10^7/2+1)*J*(J+1)) < (10^7/2+1)^2*(k+1)^2 := by
  subst J
  norm_num
  nlinarith
end D18.Uniform

end

section

/-!
# Divisibility and vanishing of the translated Taylor coefficients

We work with ordinary power-series coefficients. A term is a monomial
in the original variables multiplied by two one-variable series about
the chosen center. The powers of four clearing square-root series are
proved by the coefficient recursion for their squares.
-/

namespace D18.Translate
open Finset

noncomputable section

/-- The embedding sending the distinguished generator to i√2. -/
def inc : R →+* ℂ where
  toFun x := ⟨x.re, x.im * Real.sqrt 2⟩
  map_zero' := by apply Complex.ext <;> simp
  map_one' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp [add_mul]
  map_mul' x y := by
    apply Complex.ext <;> simp
    · linear_combination -((x.im : ℝ) * y.im) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
    · ring

theorem inc_norm (x : R) : ‖inc x‖ ^ 2 = (D18.norm x : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change (x.re : ℝ) * x.re + (x.im * Real.sqrt 2) * (x.im * Real.sqrt 2) = _
  unfold D18.norm
  push_cast
  linear_combination (x.im : ℝ)^2 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

theorem discrete {x : R} (h : x ≠ 0) : 1 ≤ ‖inc x‖ := by
  have hp : (1:ℝ) ≤ (D18.norm x : ℝ) := by
    exact_mod_cast (show 1 ≤ D18.norm x from Power.pos h)
  rw [← inc_norm] at hp
  nlinarith [norm_nonneg (inc x)]

/-- Membership in the embedded ring. -/
def Integral (z : ℂ) : Prop := ∃ x : R, z = inc x

theorem int_inc (x : R) : Integral (inc x) := ⟨x, rfl⟩
theorem int_one : Integral 1 := ⟨1, (map_one inc).symm⟩
theorem int_zero : Integral 0 := ⟨0, (map_zero inc).symm⟩

theorem Integral.mul {x y : ℂ} (hx : Integral x) (hy : Integral y) : Integral (x*y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u*v, (map_mul inc u v).symm⟩

theorem Integral.sub {x y : ℂ} (hx : Integral x) (hy : Integral y) : Integral (x-y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u-v, (map_sub inc u v).symm⟩

theorem Integral.pow {x : ℂ} (hx : Integral x) (k : ℕ) : Integral (x^k) := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨u^k, (map_pow inc u k).symm⟩

theorem int_sum {I : Type*} {s : Finset I} {f : I → ℂ}
    (h : ∀ i ∈ s, Integral (f i)) : Integral (∑ i ∈ s, f i) := by
  classical
  unfold Integral at h
  choose! g hg using h
  refine ⟨∑ i ∈ s, g i, ?_⟩
  rw [map_sum]
  exact sum_congr rfl hg

/-- After multiplying the positive-degree coefficients of the square
of a series by d, they belong to the ring. -/
def SquareSeries (d : R) (f : ℕ → ℂ) : Prop :=
  f 0 = 1 ∧ ∀ r : ℕ, Integral (inc d * ∑ i ∈ range (r+2), f i * f (r+1-i))

/-- The two effects of multiplying the series by a polynomial can be
handled separately. Here d is a common multiple of u*v and the square
of f is (1+T/u)(1+T/v) after clearing denominators. -/
theorem square_series_of_quadratic {u v d : R} {f : ℕ → ℂ} (h : u*v ∣ d)
    (h0 : f 0 = 1)
    (he : ∀ r : ℕ, inc (u*v) * (∑ i ∈ range (r+2), f i * f (r+1-i)) =
      if r = 0 then inc (u+v) else if r = 1 then 1 else 0) :
    SquareSeries d f := by
  obtain ⟨e,rfl⟩ := h
  refine ⟨h0, fun r => ?_⟩
  rw [map_mul inc (u*v), mul_right_comm, he]
  apply Integral.mul _ (int_inc e)
  split
  · exact int_inc _
  split
  · exact int_one
  exact int_zero

theorem square_series_const (d : R) :
    SquareSeries d (fun i => if i = 0 then 1 else 0) := by
  refine ⟨rfl, fun r => ?_⟩
  rw [sum_eq_zero]
  · rw [mul_zero]; exact int_zero
  intro i _
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

private theorem split_square {f : ℕ → ℂ} (h0 : f 0 = 1) (r : ℕ) :
    (∑ i ∈ range (r+2), f i * f (r+1-i)) =
      2*f (r+1) + ∑ i ∈ range r, f (i+1) * f (r-i) := by
  rw [sum_range_succ, sum_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, Nat.sub_zero, h0, mul_one, one_mul]
  ring

/-- Each positive coefficient of a normalized square root, when
scaled by (4d)^r, is even in the coordinate ring. -/
theorem SquareSeries.cleared_half {d : R} {f : ℕ → ℂ} (h : SquareSeries d f) (r : ℕ) :
    Integral (inc (4*d) ^ (r+1) * f (r+1) / 2) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    let B := inc (4*d)
    have hB : B = 4*inc d := by unfold B; rw [map_mul, map_ofNat]
    have h0 := h.2 r
    rw [split_square h.1] at h0
    have hu : Integral (B^r * (inc d *
        (2*f (r+1) + ∑ i ∈ range r, f (i+1) * f (r-i)))) :=
      ((int_inc _).pow _).mul h0
    have hs : Integral (B^r * inc d * ∑ i ∈ range r, f (i+1) * f (r-i)) := by
      rw [mul_sum]
      apply int_sum
      intro i hi
      have hi' := mem_range.mp hi
      have hj : r-i-1 < r := by omega
      have ht := (ih i hi').mul (ih (r-i-1) hj)
      rw [show r-i-1+1 = r-i by omega] at ht
      have he : B^(i+1) * B^(r-i) = B^r * (4*inc d) := by
        rw [← pow_add, show i+1+(r-i) = r+1 by omega, pow_succ, ← hB]
      change Integral (B^(i+1)*f (i+1)/2 * (B^(r-i)*f (r-i)/2)) at ht
      convert ht using 1
      linear_combination -(f (i+1)*f (r-i)/4)*he
    change Integral (B ^ (r+1) * f (r+1) / 2)
    convert hu.sub hs using 1
    rw [pow_succ]
    linear_combination B^r * f (r+1) / 2 * hB

theorem SquareSeries.cleared {d : R} {f : ℕ → ℂ} (h : SquareSeries d f) (r : ℕ) :
    Integral (inc (4*d) ^ r * f r) := by
  cases r with
  | zero => rw [pow_zero,h.1,one_mul]; exact int_one
  | succ k =>
    have hh := (int_inc 2).mul (h.cleared_half k)
    rw [map_ofNat] at hh
    convert hh using 1
    ring

/-- Membership in the principal ideal c^j R in the complex embedding. -/
def Multiple (c : R) (j : ℕ) (z : ℂ) : Prop :=
  ∃ x : R, z = inc c ^ j * inc x

theorem mult_sum {I : Type*} {s : Finset I} {f : I → ℂ} {c : R} {j : ℕ}
    (h : ∀ i ∈ s, Multiple c j (f i)) : Multiple c j (∑ i ∈ s, f i) := by
  classical
  unfold Multiple at h
  choose! g hg using h
  refine ⟨∑ i ∈ s, g i, ?_⟩
  rw [map_sum,mul_sum]
  exact sum_congr rfl hg

theorem Multiple.mul {c : R} {j : ℕ} {u v : ℂ}
    (h : Multiple c j u) (hv : Integral v) : Multiple c j (u*v) := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := hv
  exact ⟨x*y,by rw [map_mul,mul_assoc]⟩

theorem Multiple.pair {c : R} {j k : ℕ} {u v : ℂ}
    (h : Multiple c j u) (hv : Multiple c k v) : Multiple c (j+k) (u*v) := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := hv
  exact ⟨x*y,by rw [map_mul,pow_add]; ring⟩

theorem Multiple.weaken {c : R} {j k : ℕ} {u : ℂ}
    (h : Multiple c j u) (hk : k ≤ j) : Multiple c k u := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨c^(j-k)*x,by rw [map_mul,map_pow,← mul_assoc,← pow_add,Nat.add_sub_of_le hk]⟩

/-- Coefficient at degree r of (A+T)^p, including the case r > p. -/
def shift (A : R) (p r : ℕ) : ℂ := inc A ^ (p-r) * (p.choose r : ℂ)

theorem shift_expansion (A : R) (p : ℕ) (T : ℂ) :
    (inc A + T)^p = ∑ r ∈ range (p+1), shift A p r * T^r := by
  rw [add_comm,add_pow]
  apply sum_congr rfl
  intro i _
  unfold shift
  ring

theorem shift_multiple (c a : R) (p r : ℕ) :
    Multiple c (p-r) (shift (a*c) p r) := by
  refine ⟨a^(p-r) * (p.choose r : R), ?_⟩
  rw [shift,map_mul,map_mul,map_pow,map_natCast,mul_pow]
  ring

/-- Contribution of one monomial times the two normalized square-root series. -/
def contribution (a b c : R) (p q : ℕ) (z : ℂ) (f g : ℕ → ℂ) (r s : ℕ) : ℂ :=
  ∑ i ∈ range (r+1), ∑ j ∈ range (s+1),
     shift (a*c) p i * shift (b*c) q j * z * f (r-i) * g (s-j)

theorem contribution_multiple {a b c d D : R} {p q J : ℕ}
    {z : ℂ} {f g : ℕ → ℂ} (h : J ≤ p+q) (hz : Integral (inc D * z))
    (hf : SquareSeries d f) (hg : SquareSeries d g) (r s : ℕ) :
    Multiple c (J-(r+s)) (inc D * inc (4*d) ^ (r+s) *
      contribution a b c p q z f g r s) := by
  unfold contribution
  rw [mul_sum]
  apply mult_sum
  intro i hi
  rw [mul_sum]
  apply mult_sum
  intro j hj
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hm := ((shift_multiple c a p i).pair (shift_multiple c b q j)).weaken
    (show J-(r+s) ≤ (p-i)+(q-j) by omega)
  have he := ((hm.mul hz).mul (hf.cleared (r-i))).mul (hg.cleared (s-j))
  have he' := he.mul ((int_inc (4*d)).pow (i+j))
  convert he' using 1
  rw [show r+s = (r-i)+(s-j)+(i+j) by omega, pow_add, pow_add]
  ring

/-- A coefficient in a polynomial coordinate after fixing X=d, and
a pair of normalized series for the chosen squarefree basis element.
The constant basis value at the center is included in z. -/
structure Term where
  p : ℕ
  q : ℕ
  z : ℂ
  f : ℕ → ℂ
  g : ℕ → ℂ

/-- All occupied monomials have total degree at least J.
The denominator of z divides D, and d clears the two squared series. -/
def Ready (D d : R) (J : ℕ) (t : Term) : Prop :=
  J ≤ t.p + t.q ∧ Integral (inc D * t.z) ∧ SquareSeries d t.f ∧ SquareSeries d t.g

def coeff {I : Type*} (S : Finset I) (T : I → Term) (a b c : R) (r s : ℕ) : ℂ :=
  ∑ i ∈ S, contribution a b c (T i).p (T i).q (T i).z (T i).f (T i).g r s

/-- Center Taylor divisibility including the coefficients of the
squarefree basis, for any finite list of terms. -/
theorem center_multiple {I : Type*} {S : Finset I} {T : I → Term} {J : ℕ}
    {D d : R} (h : ∀ i ∈ S, Ready D d J (T i)) (a b c : R) (r s : ℕ) :
    Multiple c (J-(r+s)) (inc D * inc (4*d) ^ (r+s) * coeff S T a b c r s) := by
  rw [coeff, mul_sum]
  apply mult_sum
  intro i hi
  obtain ⟨hp,hz,hf,hg⟩ := h i hi
  exact contribution_multiple hp hz hf hg _ _

/-- The nonzero lattice points in c^j R have modulus at least |c|^j. -/
theorem Multiple.vanish {c : R} {j : ℕ} {u : ℂ} (h : Multiple c j u)
    (hu : ‖u‖ < ‖inc c‖^j) : u = 0 := by
  obtain ⟨x,rfl⟩ := h
  by_cases hx : x = 0
  · rw [hx,map_zero,mul_zero]
  rw [_root_.norm_mul,norm_pow] at hu
  exact (not_le_of_gt hu (le_mul_of_one_le_right
    (pow_nonneg (norm_nonneg _) j) (discrete hx))).elim

/-- The numerical comparison with the constants in the auxiliary
polynomial argument. The weaker separation 10^18 U < J H suffices. -/
theorem exponent_gap {J k h : ℕ} {H U : ℝ} (hk : k*100 ≤ J) (hh : h*100 ≤ J)
    (hH : 0 < H) (hU : 0 ≤ U) (hu : 10^18*U < J*H) :
    10^9*U + h*(9*H) + (4*k*H + 10^16*U) < ((J-2*k-h:ℕ):ℝ)*H := by
  have he : J-2*k-h+(2*k+h) = J := by omega
  have he' := congrArg (fun n : ℕ => (n:ℝ)) he
  dsimp only at he'
  push_cast at he'
  have hk' : (k:ℝ)*100 ≤ J := by exact_mod_cast hk
  have hh' : (h:ℝ)*100 ≤ J := by exact_mod_cast hh
  linarith only [mul_le_mul_of_nonneg_right hk' hH.le,
    mul_le_mul_of_nonneg_right hh' hH.le, congrArg (fun x : ℝ => x*H) he', hU, hu]

/-- Comparison of the complex modulus with the lattice spacing. -/
theorem height_gap {J k h : ℕ} {H U : ℝ} {D E c : R} {z : ℂ}
    (hk : k*100 ≤ J) (hh : h*100 ≤ J)
    (hH : 0 < H) (hU : 0 ≤ U) (hu : 10^18*U < J*H)
    (hc : ‖inc c‖ = Real.exp H) (hD : ‖inc D‖ ≤ Real.exp (10^9*U))
    (hE : ‖inc E‖ ≤ ‖inc c‖^9) (hz : ‖z‖ ≤ Real.exp (4*k*H + 10^16*U)) :
    ‖inc D * inc E ^ h * z‖ < ‖inc c‖ ^ (J-2*k-h) := by
  rw [_root_.norm_mul,_root_.norm_mul,norm_pow]
  apply lt_of_le_of_lt (mul_le_mul
    (mul_le_mul hD (pow_le_pow_left₀ (norm_nonneg _) hE h) (pow_nonneg (norm_nonneg _) _)
      (Real.exp_pos _).le) hz (norm_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg (pow_nonneg (norm_nonneg _) _) _)))
  rw [hc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]
  push_cast
  exact exponent_gap hk hh hH hU hu

/-- Product of the two squared radical arguments at the center. -/
def base (n a b c : R) : R :=
  (a*c*(a*c+n)) * (b*c*(b*c+n))

private theorem pair_upper {n p c : R} (hp : ‖inc p‖ ≤ ‖inc c‖)
    (hc : 16 ≤ ‖inc c‖) (hn : ‖inc n‖ < ‖inc c‖) :
    ‖inc (p*c*(p*c+n))‖ ≤ 2*‖inc c‖^4 := by
  have hp' : ‖inc (p*c)‖ ≤ ‖inc c‖^2 := by
    rw [map_mul,_root_.norm_mul,sq]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have hn' : ‖inc n‖ ≤ ‖inc c‖^2 := by
    rw [sq]
    exact hn.le.trans (le_mul_of_one_le_right (norm_nonneg _) (by linarith only [hc]))
  have h : ‖inc (p*c+n)‖ ≤ 2*‖inc c‖^2 := by
    rw [map_add]
    linarith only [norm_add_le (inc (p*c)) (inc n),hp',hn']
  rw [map_mul inc (p*c),_root_.norm_mul]
  exact (mul_le_mul hp' h (norm_nonneg _) (sq_nonneg _)).trans (le_of_eq (by ring))

theorem base_upper {n a b c : R} (ha : ‖inc a‖ ≤ ‖inc c‖)
    (hb : ‖inc b‖ ≤ ‖inc c‖) (hc : 16 ≤ ‖inc c‖) (hn : ‖inc n‖ < ‖inc c‖) :
    ‖inc (4*base n a b c)‖ ≤ ‖inc c‖^9 := by
  have h := mul_le_mul (pair_upper ha hc hn) (pair_upper hb hc hn)
    (norm_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg (norm_nonneg _) 4))
  rw [base,map_mul,map_mul inc (a*c*(a*c+n)),_root_.norm_mul,_root_.norm_mul,map_ofNat]
  have h4 : ‖(4:ℂ)‖ = 4 := by norm_num
  rw [h4]
  linarith only [h, mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg (inc c)) 8)]

private theorem inc_ne {a : R} (ha : a ≠ 0) : inc a ≠ 0 := by
  intro he
  have hh := discrete ha
  rw [he,norm_zero] at hh
  exact (not_le_of_gt zero_lt_one) hh

private theorem pair_ne {n p c : R} (hp : p ≠ 0) (hn : ‖inc n‖ < ‖inc c‖) :
    p*c*(p*c+n) ≠ 0 := by
  have hu : ‖inc n‖ < ‖inc (p*c)‖ := by
    rw [map_mul,_root_.norm_mul]
    exact hn.trans_le (le_mul_of_one_le_left (norm_nonneg _) (discrete hp))
  apply mul_ne_zero
  · intro he
    rw [he,map_zero,norm_zero] at hu
    exact (not_lt_of_ge (norm_nonneg _)) hu
  · intro he
    rw [eq_neg_of_add_eq_zero_left he,map_neg,norm_neg] at hu
    exact (lt_irrefl _) hu

theorem base_ne {n a b c : R} (ha : a ≠ 0) (hb : b ≠ 0) (hn : ‖inc n‖ < ‖inc c‖) :
    4*base n a b c ≠ 0 :=
  mul_ne_zero (by decide) (mul_ne_zero (pair_ne ha hn) (pair_ne hb hn))

/-- The arithmetic and analytic estimates force every center coefficient
of order at most J/100 to vanish. The finite family is arbitrary, so the
same result covers all four squarefree coordinates simultaneously. -/
theorem center_vanish {I : Type*} {S : Finset I} {T : I → Term} {J k : ℕ}
    {D n a b c : R} {H U : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hac : ‖inc a‖ ≤ ‖inc c‖) (hbc : ‖inc b‖ ≤ ‖inc c‖)
    (hc16 : 16 ≤ ‖inc c‖) (hn : ‖inc n‖ < ‖inc c‖)
    (hk : k*100 ≤ J) (hH : 0 < H) (hU : 0 ≤ U) (hu : 10^18*U < J*H)
    (hc : ‖inc c‖ = Real.exp H) (hd : D ≠ 0) (hD : ‖inc D‖ ≤ Real.exp (10^9*U))
    (h : ∀ i ∈ S, Ready D (base n a b c) (J-2*k) (T i))
    {r s : ℕ} (hrs : (r+s)*100 ≤ J)
    (hz : ‖coeff S T a b c r s‖ ≤ Real.exp (4*k*H + 10^16*U)) :
    coeff S T a b c r s = 0 := by
  have hsmall := height_gap hk hrs hH hU hu hc hD (base_upper hac hbc hc16 hn) hz
  have he := (center_multiple h a b c r s).vanish hsmall
  exact (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (inc_ne hd) (pow_ne_zero _ (inc_ne (base_ne ha hb hn))))

/-- Size of the denominator clearing the polynomial coordinates. -/
theorem scale_upper {a b c n : R} {i j : ℕ} {m L H : ℝ}
    (ha : ‖inc a‖ ≤ ‖inc c‖) (hb : ‖inc b‖ ≤ ‖inc c‖)
    (hc : ‖inc c‖ = Real.exp H) (hn : ‖inc n‖ ≤ Real.exp L)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hij : (i:ℝ) + j ≤ 4*m) :
    ‖inc (n^(10000000*(i+j)) * (a*b*c)^10000000)‖ ≤ Real.exp (10^9*(m*L+H)) := by
  have ht : ‖inc (a*b*c)‖ ≤ Real.exp (3*H) := by
    rw [map_mul,map_mul,_root_.norm_mul,_root_.norm_mul,
        show 3*H = H+H+H by ring,Real.exp_add,Real.exp_add,← hc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ha hb (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  rw [map_mul,map_pow,map_pow,_root_.norm_mul,norm_pow,norm_pow]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn _)
    (pow_le_pow_left₀ (norm_nonneg _) ht _) (pow_nonneg (norm_nonneg _) _)
      (pow_nonneg (Real.exp_pos _).le _))
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have hm : 0 ≤ m := by linarith only [hij,Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
  linarith only [mul_le_mul_of_nonneg_right hij hL,mul_nonneg hm hL,hH]

/-- Numerical simplification of the bound on a Taylor coefficient after
Cauchy's estimate on the two disks. -/
theorem envelope {k : ℕ} {H U : ℝ} {z : ℂ} (hk : (k : ℝ) ≤ U)
    (hz : ‖z‖ ≤ (2 * (Real.exp H)^2)^(2*k) * Real.exp (10^14*U + 100*10^7*U)) :
    ‖z‖ ≤ Real.exp (4*k*H + 10^16*U) := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have he : 2 * (Real.exp H)^2 ≤ Real.exp (1+2*H) := by
    rw [Real.exp_add,two_mul H,Real.exp_add,sq]
    exact mul_le_mul_of_nonneg_right h2 (mul_self_nonneg _)
  apply hz.trans
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) (sq_nonneg _)) he _) (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [hk,Nat.cast_nonneg (α := ℝ) k]

end
end D18.Translate

end

section

/-!
# Laurent supports and monomial widths

The exponent of a Laurent monomial is a pair of integers. In a torus
substitution with primitive direction (a,b), the transverse exponent
of (r,l) is b*r-a*l. We separate the elementary width argument from
the geometric estimate for the intersections of the two curves.
-/
namespace D18.Width

abbrev Point := ℤ × ℤ

/-- Bidegrees at most (f,f), with both coordinates nonnegative. -/
def Box (f : ℤ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ f ∧ 0 ≤ p.2 ∧ p.2 ≤ f

def det (p q : Point) : ℤ := p.1*q.2 - p.2*q.1

def transExp (a b : ℤ) (p : Point) : ℤ := b*p.1 - a*p.2

/-- Two independent differences from a common point of the support. -/
def Noncollinear (S : Set Point) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, det (y-x) (z-x) ≠ 0

def WidthAtMost (S : Set Point) (a b W : ℤ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, |transExp a b p - transExp a b q| ≤ W

theorem box_diff {p q : Point} {f : ℤ} (hp : Box f p) (hq : Box f q) :
    |(p-q).1| ≤ f ∧ |(p-q).2| ≤ f := by
  simp only [Box, Prod.fst_sub, Prod.snd_sub, abs_le] at *
  omega

theorem trans_diff (a b : ℤ) (p q : Point) :
    transExp a b (p-q) = transExp a b p - transExp a b q := by
  simp only [transExp, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem cramer {u v X Y M f W : ℤ}
    (hm : M ≠ 0) (hu : |u| ≤ f) (hv : |v| ≤ f)
    (hx : |X| ≤ W) (hy : |Y| ≤ W)
    {t : ℤ} (he : M*t = v*X-u*Y) : |t| ≤ 2*f*W := by
  have hf := (abs_nonneg u).trans hu
  calc
    |t| ≤ |M| * |t| := le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hm)
    _ = |v*X-u*Y| := by rw [← abs_mul, he]
    _ ≤ |v*X|+|u*Y| := abs_sub _ _
    _ ≤ f*W + f*W := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hv hx (abs_nonneg _) hf)
        (mul_le_mul hu hy (abs_nonneg _) hf)
    _ = _ := by ring

/-- Cramer's rule with nonzero integral determinant. -/
theorem inverse_width {p q : Point} {a b f W : ℤ}
    (hp : |p.1| ≤ f ∧ |p.2| ≤ f) (hq : |q.1| ≤ f ∧ |q.2| ≤ f)
    (hd : det p q ≠ 0) (hx : |transExp a b p| ≤ W) (hy : |transExp a b q| ≤ W) :
    |a| + |b| ≤ 4*f*W := by
  have ha : |a| ≤ 2*f*W := cramer hd hp.1 hq.1 hx hy (by unfold det transExp; ring)
  have hb : |b| ≤ 2*f*W := cramer hd hp.2 hq.2 hx hy (by unfold det transExp; ring)
  linarith only [ha,hb]

theorem width_bound {S : Set Point} {a b f W : ℤ} (hn : Noncollinear S)
    (hb : ∀ p ∈ S, Box f p) (hw : WidthAtMost S a b W) :
    |a| + |b| ≤ 4*f*W := by
  obtain ⟨x,hx,y,hy,z,hz,hd⟩ := hn
  apply inverse_width (box_diff (hb y hy) (hb x hx)) (box_diff (hb z hz) (hb x hx)) hd
  · rw [trans_diff]
    exact hw y hy x hx
  · rw [trans_diff]
    exact hw z hz x hx

/-- For exponents g*(a,b), a bound g*W ≤ f*B on the number of
intersections gives the exponent bound 4*f²*B. -/
theorem bezout_bound {S : Set Point} {a b f W g B : ℤ} (hn : Noncollinear S)
    (hb : ∀ p ∈ S, Box f p) (hw : WidthAtMost S a b W)
    (hg : 0 ≤ g) (hz : g*W ≤ f*B) :
    |g*a| + |g*b| ≤ 4*f^2*B := by
  have h := width_bound hn hb hw
  obtain ⟨p,hp,_⟩ := hn
  have hf := (hb p hp).1.trans (hb p hp).2.1
  rw [abs_mul, abs_mul, abs_of_nonneg hg]
  linarith only [mul_le_mul_of_nonneg_left h hg, mul_le_mul_of_nonneg_left hz hf]

/-- Initial Laurent shift for the column indexed by (ℓ,h). -/
def shift (i j : ℤ) (p : Point) : Point := (i*p.1, j*p.2)

private theorem component_gap {i x y : ℤ} (hi : 0 ≤ i) (h : x ≠ y) :
    i ≤ |i*x-i*y| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hi]
  exact le_mul_of_one_le_right hi (Int.one_le_abs (sub_ne_zero.mpr h))

theorem shift_gap {i j : ℤ} {p q : Point} (hi : 0 ≤ i) (hj : 0 ≤ j) (h : p ≠ q) :
    i ≤ |(shift i j p - shift i j q).1| ∨ j ≤ |(shift i j p - shift i j q).2| := by
  by_cases hx : p.1 = q.1
  · exact Or.inr (component_gap hj (fun he => h (Prod.ext hx he)))
  exact Or.inl (component_gap hi hx)

/-- Every lattice point of the translated rectangle identifies its column. -/
theorem separated {k i j : ℤ} {p q x : Point} (hk : 0 ≤ k) (hi : 2*k < i)
    (hj : 2*k < j) (hp : Box (2*k) (x-shift i j p)) (hq : Box (2*k) (x-shift i j q)) :
    p = q := by
  by_contra hne
  have h := box_diff hq hp
  rw [show (x-shift i j q)-(x-shift i j p) = shift i j p - shift i j q by
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring] at h
  rcases shift_gap (by omega : 0 ≤ i) (by omega : 0 ≤ j) hne with hx|hy
  · exact (not_le_of_gt hi) (hx.trans h.1)
  · exact (not_le_of_gt hj) (hy.trans h.2)

/-- A family of nonzero coefficient arrays supported on those rectangles
is linearly independent. No restriction on the ground field is needed. -/
theorem independent {K I : Type*} [Field K] {k i j : ℤ}
    (hk : 0 ≤ k) (hi : 2*k < i) (hj : 2*k < j)
    {label : I → Point} (hinj : Function.Injective label)
    (g : I → Point → K) (hn : ∀ l, ∃ x, g l x ≠ 0)
    (hb : ∀ l x, g l x ≠ 0 → Box (2*k) (x-shift i j (label l))) :
    LinearIndependent K g := by
  apply linearIndependent_iff'.mpr
  intro s c h l hl
  obtain ⟨x,hx⟩ := hn l
  have ha := congrFun h x
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl] at ha
  · change c l * g l x = 0 at ha
    exact (mul_eq_zero.mp ha).resolve_right hx
  · intro l' _ hne
    have hz : g l' x = 0 := by
      by_contra h'
      exact hne (hinj (separated hk hi hj (hb _ _ h') (hb _ _ hx)))
    rw [Pi.smul_apply, hz, smul_zero]

/-- Every determinant norm in the draft uses d ≤ 10¹⁶ J, and the
small irreducible factor has degree f ≤ 10²¹. An intersection count of
at most f*d therefore gives this explicit control on the shifts. -/
theorem numerical_bound {S : Set Point} {a b f W g d J : ℤ}
    (hn : Noncollinear S) (hb : ∀ p ∈ S, Box f p) (hw : WidthAtMost S a b W)
    (hg : 0 ≤ g) (hz : g*W ≤ f*d)
    (hf : f ≤ 10^21) (hd : d ≤ 10^16*J) (hj : 0 ≤ J) :
    |g*a| + |g*b| ≤ 4*10^58*J := by
  have he := bezout_bound hn hb hw hg hz
  obtain ⟨p,hp,_⟩ := hn
  have hf' := (hb p hp).1.trans (hb p hp).2.1
  have he' := pow_le_pow_left₀ hf' hf 2
  have he'' := mul_le_mul_of_nonneg_right he' hj
  linarith only [he, he'', mul_le_mul_of_nonneg_left hd (sq_nonneg f)]

/-- A linear dependence on the curve would give a width estimate for
a difference of shifts. For distinct columns this is impossible.
The inequalities 10^490*J < 8*i, 8*j follow from J < m/10^490
and i,j ≥ m/8, in a form requiring only integer arithmetic. -/
theorem no_short_relation {S : Set Point} {a b f W g d J i j : ℤ} {p q : Point}
    (hn : Noncollinear S) (hb : ∀ r ∈ S, Box f r) (hw : WidthAtMost S a b W)
    (hg : 0 ≤ g) (hz : g*W ≤ f*d) (hf : f ≤ 10^21) (hd : d ≤ 10^16*J) (hJ : 0 ≤ J)
    (hi : 10^490*J < 8*i) (hj : 10^490*J < 8*j) (hne : p ≠ q)
    (hs : shift i j p - shift i j q = (g*a,g*b)) : False := by
  have hx := numerical_bound hn hb hw hg hz hf hd hJ
  have hl := shift_gap (by omega : 0 ≤ i) (by omega : 0 ≤ j) hne
  rw [hs] at hl
  have ha := abs_nonneg (g*a)
  have hc := abs_nonneg (g*b)
  simp only at hl
  omega

/-! ## The torus change of coordinates and the fiber count -/

section Torus
variable {K : Type*} [Field K]

/-- From (s,t) to (u,v), with a*i + b*j = 1. -/
def torus (a b i j : ℤ) (s t : K) : K × K :=
  (s^i*t^b, s^j*t^(-a))

/-- The second exponent is precisely the functional used in the width. -/
theorem torus_powers (a b i j : ℤ) {s t : K} (hs : s ≠ 0) (ht : t ≠ 0) (p : Point) :
    (torus a b i j s t).1 ^ p.1 * (torus a b i j s t).2 ^ p.2 =
      s^(i*p.1+j*p.2) * t^(transExp a b p) := by
  simp only [torus, mul_zpow, ← zpow_mul]
  rw [mul_mul_mul_comm, ← zpow_add₀ hs, ← zpow_add₀ ht, neg_mul, ← sub_eq_add_neg]
  rfl

theorem torus_inverse {a b i j : ℤ} (h : a*i+b*j = 1)
    {s t : K} (hs : s ≠ 0) (ht : t ≠ 0) :
    let uv := torus a b i j s t
    uv.1^a * uv.2^b = s ∧ uv.1^j * uv.2^(-i) = t := by
  have he := torus_powers a b i j hs ht (a,b)
  have he' := torus_powers a b i j hs ht (j,-i)
  simp only [transExp, show i*a+j*b = 1 by linarith only [h], show b*a-a*b = 0 by ring,
    show i*j+j*(-i) = 0 by ring, show b*j-a*(-i) = 1 by linarith only [h],
    zpow_zero, zpow_one, one_mul, mul_one] at he he'
  exact ⟨he, he'⟩

/-- Distinct s-values and distinct t-values in each fiber give distinct
points of the original torus. -/
theorem torus_fibers {a b i j : ℤ} (h : a*i+b*j = 1)
    {G W : ℕ} (s : Fin G → K) (t : Fin G → Fin W → K)
    (hs : ∀ l, s l ≠ 0) (ht : ∀ l r, t l r ≠ 0)
    (his : Function.Injective s) (hit : ∀ l, Function.Injective (t l)) :
    Function.Injective (fun p : Fin G × Fin W => torus a b i j (s p.1) (t p.1 p.2)) := by
  rintro ⟨l,r⟩ ⟨m,q⟩ he
  change torus a b i j (s l) (t l r) = torus a b i j (s m) (t m q) at he
  obtain ⟨h₁,h₂⟩ := torus_inverse h (hs l) (ht l r)
  obtain ⟨h₃,h₄⟩ := torus_inverse h (hs m) (ht m q)
  rw [he] at h₁ h₂
  have hm := his (h₁.symm.trans h₃)
  subst m
  have hr := hit l (h₂.symm.trans h₄)
  rw [hr]

/-- An affine projection can be chosen to distinguish any given
finite family of distinct points, avoiding any prescribed finite
set of exceptional slopes. -/
theorem separate_points [Infinite K] {I : Type*} [Fintype I] (p : I → K × K)
    (hp : Function.Injective p) (bad : Finset K) :
    ∃ r : K, r ∉ bad ∧ Function.Injective (fun l => (p l).1 + r*(p l).2) := by
  classical
  let slope := fun x : I × I =>
    ((p x.2).1 - (p x.1).1) / ((p x.1).2 - (p x.2).2)
  obtain ⟨r, hr⟩ := (bad ∪ Finset.univ.image slope).exists_not_mem
  refine ⟨r, fun h => hr (Finset.mem_union.mpr (Or.inl h)), ?_⟩
  intro l m he
  change (p l).1 + r*(p l).2 = (p m).1 + r*(p m).2 at he
  by_cases hy : (p l).2 = (p m).2
  · rw [hy] at he
    exact hp (Prod.ext (add_right_cancel he) hy)
  have hs : r = slope (l,m) := by
    apply (eq_div_iff (sub_ne_zero.mpr hy)).mpr
    linear_combination he
  exact (hr (Finset.mem_union.mpr (Or.inr
    (Finset.mem_image.mpr ⟨(l,m),Finset.mem_univ _,hs.symm⟩)))).elim

/-- A nonzero univariate polynomial vanishing at all projected points
has degree at least the number of points when the projection separates. -/
theorem projection_count {G W : ℕ} {p : Fin G × Fin W → K} (hp : Function.Injective p)
    {R : Polynomial K} (hr : R ≠ 0) (hz : ∀ x, R.IsRoot (p x)) :
    G * W ≤ R.natDegree := by
  classical
  have h : (Finset.univ : Finset (Fin G × Fin W)).card ≤ R.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn p ?_ hp.injOn
    intro x _
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr).mpr (hz x))
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact h.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' R))

/-- If all but finitely many projections have nonzero vanishing
polynomials of degree at most B, the product of the fiber counts is
at most B. The argument does not require the points to be defined
over the original coefficient field. -/
theorem fiber_bound [Infinite K] {a b i j : ℤ} (h : a*i+b*j = 1)
    {G W : ℕ} (s : Fin G → K) (t : Fin G → Fin W → K)
    (hs : ∀ l, s l ≠ 0) (ht : ∀ l r, t l r ≠ 0)
    (his : Function.Injective s) (hit : ∀ l, Function.Injective (t l))
    {B : ℤ} (bad : Finset K)
    (hel : ∀ c ∉ bad, ∃ R : Polynomial K, R ≠ 0 ∧ (R.natDegree : ℤ) ≤ B ∧
      ∀ l r, let p := torus a b i j (s l) (t l r)
             R.IsRoot (p.1+c*p.2)) :
    (G : ℤ)*W ≤ B := by
  let P := fun x : Fin G × Fin W => torus a b i j (s x.1) (t x.1 x.2)
  obtain ⟨c,hc,hi⟩ := separate_points P (torus_fibers h s t hs ht his hit) bad
  obtain ⟨R,hr,hd,hz⟩ := hel c hc
  have he := projection_count hi hr (fun x => hz x.1 x.2)
  exact (show (G : ℤ)*W ≤ (R.natDegree : ℤ) by exact_mod_cast he).trans hd

/-- A distinct pair of shifts cannot give a torus fiber with the
stated noncollinear support, width, and elimination degree. The
geometric inputs to this implication are explicit hypotheses. -/
theorem fiber_exclusion [Infinite K] {S : Set Point} {a b f d J i j r l : ℤ}
    {G W : ℕ} {p q : Point} (hn : Noncollinear S) (hb : ∀ x ∈ S, Box f x)
    (hw : WidthAtMost S a b W) (hf : f ≤ 10^21) (hd : d ≤ 10^16*J)
    (hJ : 0 ≤ J) (hi : 10^490*J < 8*i) (hj : 10^490*J < 8*j)
    (hne : p ≠ q) (he : shift i j p - shift i j q = (G*a,G*b))
    (h : a*r+b*l = 1) (s : Fin G → K) (t : Fin G → Fin W → K)
    (hs : ∀ k, s k ≠ 0) (ht : ∀ k m, t k m ≠ 0)
    (his : Function.Injective s) (hit : ∀ k, Function.Injective (t k))
    (bad : Finset K)
    (hel : ∀ c ∉ bad, ∃ R : Polynomial K, R ≠ 0 ∧ (R.natDegree : ℤ) ≤ f*d ∧
      ∀ k m, let pt := torus a b r l (s k) (t k m)
             R.IsRoot (pt.1+c*pt.2)) : False :=
  no_short_relation hn hb hw (Int.natCast_nonneg G)
    (fiber_bound h s t hs ht his hit bad hel) hf hd hJ hi hj hne he

/-- All the points in a common s^g-fiber have the same value of the
monomial with exponent pair (g*a,g*b). -/
theorem torus_monomial {a b i j : ℤ} (h : a*i+b*j = 1)
    {s t : K} (hs : s ≠ 0) (ht : t ≠ 0) (g : ℤ) :
    let uv := torus a b i j s t
    uv.1^(g*a) * uv.2^(g*b) = s^g := by
  dsimp only
  rw [mul_comm g a, mul_comm g b, zpow_mul, zpow_mul, ← mul_zpow,
    (torus_inverse h hs ht).1]

/-- At every specialization with the required number of distinct
roots, the finite intersection set has at least G*W points.
The ratio identity is used after clearing its denominator, so it
also holds at common zeros of numerator and denominator. -/
theorem count_intersections {a b i j : ℤ} (h : a*i+b*j = 1)
    {G W : ℕ} (s : Fin G → K) (t : Fin G → Fin W → K)
    (hs : ∀ l, s l ≠ 0) (ht : ∀ l r, t l r ≠ 0)
    (his : Function.Injective s) (hit : ∀ l, Function.Injective (t l))
    {c : K} (hc : ∀ l, (s l)^(G : ℤ) = c)
    {curve : Set (K × K)}
    (hf : ∀ l r, torus a b i j (s l) (t l r) ∈ curve)
    {P Q : K × K → K}
    (hr : ∀ x ∈ curve, P x = (x.1^(G*a) * x.2^(G*b))*Q x)
    (Z : Finset (K × K)) (hz : ∀ x ∈ curve, P x = c * Q x → x ∈ Z) :
    G*W ≤ Z.card := by
  let T := fun x : Fin G × Fin W => torus a b i j (s x.1) (t x.1 x.2)
  have he : (Finset.univ : Finset (Fin G × Fin W)).card ≤ Z.card := by
    refine Finset.card_le_card_of_injOn T ?_ (torus_fibers h s t hs ht his hit).injOn
    intro x _
    have hx : T x ∈ curve := hf x.1 x.2
    refine hz _ hx ?_
    have hm := torus_monomial h (hs x.1) (ht x.1 x.2) (G : ℤ)
    exact (hr _ hx).trans (congrArg (fun w => w * Q (T x)) (hm.trans (hc x.1)))
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using he

end Torus

/-- Excluding a constant transverse exponent in every nonzero
integer direction suffices for noncollinearity. -/
theorem noncollinear_of_variation {S : Set Point}
    (h : ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 →
      ∃ p ∈ S, ∃ q ∈ S, transExp a b p ≠ transExp a b q) :
    Noncollinear S := by
  obtain ⟨x,hx,y,hy,he⟩ := h 1 0 (Or.inl one_ne_zero)
  have hne : (y-x).1 ≠ 0 ∨ (y-x).2 ≠ 0 := by
    right
    simp only [transExp] at he
    rw [Prod.snd_sub]
    omega
  obtain ⟨p,hp,q,hq,hpq⟩ := h _ _ hne
  have aux (r : Point) (hr : det (y-x) (r-x) = 0) :
      transExp (y-x).1 (y-x).2 r = transExp (y-x).1 (y-x).2 x := by
    apply sub_eq_zero.mp
    rw [← trans_diff]
    unfold transExp
    unfold det at hr
    linear_combination -hr
  refine ⟨x,hx,y,hy,?_⟩
  by_cases hv : det (y-x) (p-x) = 0
  · exact ⟨q,hq,fun hv' => hpq ((aux p hv).trans (aux q hv').symm)⟩
  exact ⟨p,hp,hv⟩

/-- After clearing the common monomial u^k v^k, a Laurent support
in [-k,k]² is confined to the rectangle used in the independence proof. -/
theorem clear_support {k : ℤ} {x : Point} (hx : |x.1| ≤ k) (hy : |x.2| ≤ k) :
    Box (2*k) (x + (k,k)) := by
  simp only [Box, Prod.fst_add, Prod.snd_add, abs_le] at *
  omega

/-- The scale inequalities in the auxiliary polynomial construction
imply strict separation at both indices. -/
theorem index_separation {k i j J : ℤ} (hk : 0 ≤ k) (hJ : 100*k ≤ J)
    (hi : 10^490*J < 8*i) (hj : 10^490*J < 8*j) : 2*k < i ∧ 2*k < j := by
  omega

/-- If the support is noncollinear, every primitive direction has
positive transverse width. -/
theorem width_pos {S : Set Point} {a b i j f W : ℤ}
    (hn : Noncollinear S) (hb : ∀ p ∈ S, Box f p)
    (hw : WidthAtMost S a b W) (h : a*i+b*j = 1) : 0 < W := by
  have he := width_bound hn hb hw
  obtain ⟨p,hp,_⟩ := hn
  have hf := (hb p hp).1.trans (hb p hp).2.1
  by_contra! hW
  have h₀ : |a| + |b| ≤ 0 := he.trans (mul_nonpos_of_nonneg_of_nonpos (by omega) hW)
  have ha : a = 0 := abs_eq_zero.mp (by have := abs_nonneg a; have := abs_nonneg b; omega)
  have hb' : b = 0 := abs_eq_zero.mp (by have := abs_nonneg a; have := abs_nonneg b; omega)
  subst a b
  simp at h

/-- Monomial bound (8) from the geometric input. Here Z covers the
intersection of the curve and the level set P = c Q, and hbez is the
Bézout upper bound on its size. -/
theorem monomial_bound {K : Type*} [Field K] {S : Set Point} {a b i j f d : ℤ}
    {G W : ℕ} (hn : Noncollinear S) (hb : ∀ p ∈ S, Box f p)
    (hw : WidthAtMost S a b W) (h : a*i+b*j = 1)
    (s : Fin G → K) (t : Fin G → Fin W → K)
    (hs : ∀ l, s l ≠ 0) (ht : ∀ l r, t l r ≠ 0)
    (his : Function.Injective s) (hit : ∀ l, Function.Injective (t l))
    {c : K} (hc : ∀ l, (s l)^(G : ℤ) = c)
    {curve : Set (K × K)}
    (hf : ∀ l r, torus a b i j (s l) (t l r) ∈ curve)
    {P Q : K × K → K}
    (hr : ∀ x ∈ curve, P x = (x.1^(G*a) * x.2^(G*b))*Q x)
    (Z : Finset (K × K)) (hz : ∀ x ∈ curve, P x = c * Q x → x ∈ Z)
    (hbez : (Z.card : ℤ) ≤ f*d) : |G*a| + |G*b| ≤ 4*f^2*d := by
  have hcount := count_intersections h s t hs ht his hit hc hf hr Z hz
  exact bezout_bound hn hb hw (Int.natCast_nonneg G)
    ((show (G : ℤ)*W ≤ (Z.card : ℤ) by exact_mod_cast hcount).trans hbez)

/-- Encode the signed indices in a finite square. -/
theorem column_count {I : Type*} [Fintype I] {q : ℕ}
    (label : I → Point) (hi : Function.Injective label)
    (hb : ∀ l, |(label l).1| + |(label l).2| ≤ q) :
    Fintype.card I ≤ (2*q+1)^2 := by
  have ha (l : I) := abs_le.mp (show |(label l).1| ≤ q by
    have := abs_nonneg (label l).2
    have := hb l
    omega)
  have hc (l : I) := abs_le.mp (show |(label l).2| ≤ q by
    have := abs_nonneg (label l).1
    have := hb l
    omega)
  let code : I → Fin (2*q+1) × Fin (2*q+1) := fun l =>
    (⟨((label l).1+q).toNat, by have := ha l; omega⟩,
      ⟨((label l).2+q).toNat, by have := hc l; omega⟩)
  have h : Function.Injective code := by
    intro l m he
    have hx := congrArg (fun z => z.1.val) he
    have hy := congrArg (fun z => z.2.val) he
    simp only [code] at hx hy
    apply hi
    apply Prod.ext
    · have := ha l
      have := ha m
      omega
    · have := hc l
      have := hc m
      omega
  simpa only [Fintype.card_prod, Fintype.card_fin, sq] using Fintype.card_le_of_injective code h

/-- The explicit column count used in the determinant argument. -/
theorem column_count_explicit {I : Type*} [Fintype I]
    (label : I → Point) (hi : Function.Injective label)
    (hb : ∀ l, |(label l).1| + |(label l).2| ≤ 10^7) : Fintype.card I < 10^15 := by
  have h := column_count (q := 10^7) label hi (by norm_num; exact hb)
  exact lt_of_le_of_lt h (by decide)

end D18.Width

end

section

/-!
# Multiplicity at the algebraic center

The Sylvester determinant, translation, and coefficient estimates below
adapt the arguments in J. Agbanwa's Problem 1.7(d) FirstProof.lean.
The height comparison uses a complex center and the coefficients may be
in any discrete subring of the complex numbers.
-/
noncomputable section
namespace D18.LocalMultiplicity
open Finset Polynomial
variable {R : Type*} [CommRing R]

/-- Row and column potentials for an arbitrary determinant. -/
theorem power_dvd_det {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I R) (x : R) (col row : I → ℕ) {t : ℕ}
    (ht : t + ∑ j, row j ≤ ∑ j, col j)
    (hM : ∀ i j, x ^ (col j - row i) ∣ M i j) :
    x ^ t ∣ M.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have he : t ≤ ∑ j, (col j - row (σ j)) := by
    have hu : ∑ j, col j ≤ ∑ j, (col j - row (σ j) + row (σ j)) := by
      exact Finset.sum_le_sum (fun j _ => by omega)
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ row] at hu
    omega
  apply dvd_trans (pow_dvd_pow x he)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => hM (σ j) j

def deficit (r m : ℕ) : ℕ := ∑ j : Fin m, (r - j.val)

private theorem deficit_succ (r m : ℕ) :
    deficit (r+1) (m+1) = r+1 + deficit r m := by
  unfold deficit
  rw [Fin.sum_univ_succ]
  simp

private theorem deficit_stable {r n : ℕ} (h : r ≤ n) (m : ℕ) :
    deficit r (n+m) = deficit r n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ]
    unfold deficit at *
    rw [Fin.sum_univ_castSucc]
    simp [Nat.sub_eq_zero_of_le (h.trans (Nat.le_add_right n m)), ih]

/-- Full deficit in the columns exceeds the sum of the two row deficits
by exactly the product of the orders. -/
theorem deficit_add {a b m n : ℕ} (ha : a ≤ m) (hb : b ≤ n) :
    deficit (a+b) (m+n) = deficit a m + deficit b n + a*b := by
  induction a generalizing m with
  | zero =>
    rw [Nat.zero_add, add_comm m n, deficit_stable hb m]
    simp [deficit]
  | succ a ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.succ_add, Nat.succ_add m, deficit_succ, deficit_succ,
        ih (Nat.le_of_succ_le_succ ha), Nat.succ_mul]
      omega

/-- Order at the origin in the main variable and a parameter x.
For R = A[X], x = X, the coefficient of degree j in Y is a multiple of
X^(r-j), expressing that every nonzero monomial has total degree ≥ r. -/
def HasOrder (x : R) (r : ℕ) (P : R[X]) : Prop :=
  ∀ j : ℕ, x ^ (r - j) ∣ P.coeff j

theorem HasOrder.deriv {x : R} {r : ℕ} {P : R[X]} (h : HasOrder x r P) :
    HasOrder x (r - 1) P.derivative := by
  intro j
  rw [coeff_derivative, show r - 1 - j = r - (j + 1) by omega]
  exact dvd_mul_of_dvd_left (h _) _

theorem HasOrder.shift {x : R} {a : ℕ} {P : R[X]} (h : HasOrder x a P)
    (i j : ℕ) : x ^ (a + i - j) ∣ (X ^ i * P).coeff j := by
  rw [coeff_X_pow_mul']
  split
  · rename_i hij
    rw [show a + i - j = a - (j - i) by omega]
    exact h _
  · exact dvd_zero _

/-- Size m+n.  The first n rows are the coefficient vectors of Y^i P.
The final m rows are the coefficient vectors of Y^i Q. -/
def matrix (P Q : R[X]) (m n : ℕ) : Matrix (Fin (n+m)) (Fin (n+m)) R :=
  Matrix.of fun i j =>
    if i.val < n then (X ^ i.val * P).coeff j.val
    else (X ^ (i.val - n) * Q).coeff j.val

def resultant (P Q : R[X]) (m n : ℕ) : R := (matrix P Q m n).det

/-- A common zero of orders at least a and b contributes at least ab
to the order of the Sylvester determinant in the remaining parameter. -/
theorem power_dvd_resultant {a b m n : ℕ} {x : R} {P Q : R[X]}
    (ha : a ≤ m) (hb : b ≤ n) (hP : HasOrder x a P) (hQ : HasOrder x b Q) :
    x ^ (a*b) ∣ resultant P Q m n := by
  let col : Fin (n+m) → ℕ := fun j => a + b - j.val
  let row : Fin (n+m) → ℕ := fun i =>
    if i.val < n then b - i.val else a - (i.val - n)
  have he : (∑ i, row i) = deficit b n + deficit a m := by
    rw [Fin.sum_univ_add]
    simp [row, deficit]
  apply power_dvd_det _ x col row
  · rw [he]
    change a * b + (deficit b n + deficit a m) ≤ deficit (a+b) (n+m)
    rw [add_comm a b, deficit_add hb ha, mul_comm b a, add_comm (a*b)]
  · intro i j
    simp only [matrix, Matrix.of_apply, col, row]
    split
    · exact dvd_trans (pow_dvd_pow x (by omega : a + b - j.val - (b - i.val) ≤
          a + i.val - j.val)) (hP.shift _ _)
    · exact dvd_trans (pow_dvd_pow x (by omega : a + b - j.val - (a - (i.val - n)) ≤
          b + (i.val - n) - j.val)) (hQ.shift _ _)

/-- The r(r-1) bound used in the proof. The matrix includes degree padding. -/
theorem power_dvd_resultant_derivative {r d : ℕ} {x : R} {P : R[X]}
    (hr : r ≤ d) (hp : HasOrder x r P) :
    x ^ (r * (r-1)) ∣ resultant P P.derivative d (d-1) :=
  power_dvd_resultant hr (Nat.sub_le_sub_right hr 1) hp hp.deriv

/-- Identification with the usual total-order condition in two variables. -/
theorem hasOrder_iff_coeff {r : ℕ} {P : (R[X])[X]} :
    HasOrder X r P ↔ ∀ i j : ℕ, i + j < r → (P.coeff j).coeff i = 0 := by
  constructor
  · intro h i j hij
    exact X_pow_dvd_iff.mp (h j) i (by omega)
  · intro h j
    apply X_pow_dvd_iff.mpr
    intro i hi
    exact h i j (by omega)

/-- Resultants commute with change of coefficient ring, with the original
two sizes retained even if the operation lowers the degrees. -/
theorem map_resultant {S : Type*} [CommRing S] (f : R →+* S) (P Q : R[X]) (m n : ℕ) :
    f (resultant P Q m n) = resultant (P.map f) (Q.map f) m n := by
  unfold resultant
  rw [RingHom.map_det]
  congr 1
  ext i j
  change f (matrix P Q m n i j) = _
  simp only [matrix, Matrix.of_apply, coeff_X_pow_mul', coeff_map, apply_ite f, map_zero]

private theorem det_lower_one {k : ℕ} (T : Matrix (Fin k) (Fin k) R)
    (diag : ∀ i, T i i = 1) (low : ∀ i j, i.val < j.val → T i j = 0) : T.det = 1 := by

  rw [Matrix.det_of_lowerTriangular T (fun i j h => low i j h)]
  simp [diag]

private def shiftCol (t : R) (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => ((X + C t)^i.val).coeff j.val

private def shiftRow (t : R) (m n : ℕ) : Matrix (Fin (n+m)) (Fin (n+m)) R :=
  Matrix.of fun i j =>
    if i.val < n then
      if j.val < n then ((X + C t)^i.val).coeff j.val else 0
    else
      if j.val < n then 0 else ((X + C t)^(i.val-n)).coeff (j.val-n)

private theorem det_shiftCol (t : R) (k : ℕ) : (shiftCol t k).det = 1 := by
  refine det_lower_one _ (fun i => ?_) (fun i j h => ?_)
  · simp [shiftCol, coeff_X_add_C_pow]
  · simp [shiftCol, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt h]

private theorem det_shiftRow (t : R) (m n : ℕ) : (shiftRow t m n).det = 1 := by
  refine det_lower_one _ (fun i => ?_) (fun i j h => ?_)
  · by_cases hi : i.val < n <;> simp [hi, shiftRow, coeff_X_add_C_pow]
  · by_cases hi : i.val < n
    · simp [shiftRow, hi, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt h]
    · have h' : i.val - n < j.val - n := by omega
      simp [shiftRow, hi, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt h']

private theorem sum_shiftCol {k : ℕ} {p : R[X]} (hp : p.natDegree < k)
    (t : R) (j : ℕ) :
    ∑ i : Fin k, p.coeff i.val * ((X + C t)^i.val).coeff j =
      (p.comp (X + C t)).coeff j := by
  rw [comp_eq_sum_left, Polynomial.coeff_sum,
    Polynomial.sum_over_range' _ _ k hp]
  · simp only [coeff_C_mul]
    exact Fin.sum_univ_eq_sum_range (fun i => p.coeff i * ((X+C t)^i).coeff j) k
  · intro i
    simp

private theorem sum_shiftRow [Nontrivial R] {k i : ℕ} (hi : i < k)
    (p : R[X]) (t : R) (j : ℕ) :
    ∑ u : Fin k, ((X + C t)^i).coeff u.val * (X^u.val*p).coeff j =
      ((X+C t)^i * p).coeff j := by
  have hd : ((X+C t)^i).natDegree < k :=
    lt_of_le_of_lt natDegree_pow_le (by simpa using hi)
  conv_rhs => rw [Polynomial.as_sum_range' _ k hd, Finset.sum_mul, finset_sum_coeff]
  simp only [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul]
  exact Fin.sum_univ_eq_sum_range
    (fun u => ((X + C t)^i).coeff u * (X^u*p).coeff j) k

private theorem mul_shiftCol [Nontrivial R] (P Q : R[X]) {m n : ℕ}
    (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ n) (t : R)
    (i j : Fin (n+m)) :
    (matrix P Q m n * shiftCol t (n+m)) i j =
      if i.val < n then ((X+C t)^i.val * P.comp (X+C t)).coeff j.val
      else ((X+C t)^(i.val-n) * Q.comp (X+C t)).coeff j.val := by
  rw [Matrix.mul_apply]
  by_cases hi : i.val < n
  · have h : (X^i.val * P).natDegree < n+m :=
      lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X_pow]; omega)
    simp only [matrix, shiftCol, Matrix.of_apply, hi, if_true]
    rw [sum_shiftCol h, mul_comp, pow_comp, X_comp]
  · have h : (X^(i.val-n) * Q).natDegree < n+m :=
      lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X_pow]; omega)
    simp only [matrix, shiftCol, Matrix.of_apply, if_neg hi]
    rw [sum_shiftCol h, mul_comp, pow_comp, X_comp]

private theorem shiftRow_mul [Nontrivial R] (P Q : R[X]) (m n : ℕ)
    (t : R) (i j : Fin (n+m)) :
    (shiftRow t m n * matrix P Q m n) i j =
      if i.val < n then ((X+C t)^i.val * P).coeff j.val
      else ((X+C t)^(i.val-n) * Q).coeff j.val := by
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  by_cases hi : i.val < n
  · simp [shiftRow, matrix, hi]
    exact sum_shiftRow hi P t j.val
  · have h : i.val-n < m := by omega
    simp [shiftRow, matrix, hi]
    exact sum_shiftRow h Q t j.val

/-- Translating the eliminated variable has determinant one in both
the domain and codomain of the Sylvester linear map. -/
theorem resultant_comp_X_add_C [Nontrivial R] {P Q : R[X]} {m n : ℕ}
    (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ n) (t : R) :
    resultant (P.comp (X+C t)) (Q.comp (X+C t)) m n = resultant P Q m n := by
  have he : shiftRow t m n * matrix (P.comp (X+C t)) (Q.comp (X+C t)) m n =
      matrix P Q m n * shiftCol t (n+m) := by
    ext i j
    rw [shiftRow_mul, mul_shiftCol P Q hp hq]
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, det_shiftRow, det_shiftCol, one_mul, mul_one] at h
  exact h

variable {S : Type*} [CommRing S]

/-- First change coefficients, then move the two coordinates independently.
In particular the original coefficient ring can be ℤ and the target ℂ. -/
def translate (f : R →+* S) (u v : S) (P : (R[X])[X]) : (S[X])[X] :=
  (P.map ((compRingHom (X+C u)).comp (mapRingHom f))).comp (X+C (C v))

theorem translate_derivative (f : R →+* S) (u v : S) (P : (R[X])[X]) :
    translate f u v P.derivative = (translate f u v P).derivative := by
  unfold translate
  rw [derivative_comp, derivative_X_add_C, one_mul, derivative_map]

theorem resultant_translate [Nontrivial S] (f : R →+* S) (u v : S)
    {P Q : (R[X])[X]} {m n : ℕ} (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ n) :
    resultant (translate f u v P) (translate f u v Q) m n =
      ((resultant P Q m n).map f).comp (X+C u) := by
  let ψ := (compRingHom (X+C u)).comp (mapRingHom f)
  have hp' : (P.map ψ).natDegree ≤ m := natDegree_map_le.trans hp
  have hq' : (Q.map ψ).natDegree ≤ n := natDegree_map_le.trans hq
  unfold translate
  rw [resultant_comp_X_add_C hp' hq', ← map_resultant]
  rfl

/-- A strengthened version that also handles r > d. The additional r-d
orders can be charged to every column. No assertion about a nonvanishing
specialized leading term is required. -/
theorem derivative_power_unrestricted {r d : ℕ} {x : R} {P : R[X]}
    (hp : HasOrder x r P) :
    x ^ (min r d * (r-1)) ∣ resultant P P.derivative d (d-1) := by
  by_cases hr : r ≤ d
  · rw [min_eq_left hr]
    exact power_dvd_resultant_derivative hr hp
  rw [min_eq_right (by omega : d ≤ r)]
  let col : Fin (d-1+d) → ℕ := fun j => d + (d-1) - j.val + (r-d)
  let row : Fin (d-1+d) → ℕ := fun i =>
    if i.val < d-1 then d-1 - i.val else d - (i.val - (d-1))
  have he : (∑ i, row i) = deficit (d-1) (d-1) + deficit d d := by
    rw [Fin.sum_univ_add]
    simp [row, deficit]
  have hc : ∑ j, col j = deficit (d-1 + d) (d-1 + d) + (d-1+d) * (r-d) := by
    simp [col, add_comm d (d-1), sum_add_distrib, deficit]
  apply power_dvd_det _ x col row
  · rw [he, hc, deficit_add le_rfl le_rfl, mul_comm (d-1) d]
    have hmul := Nat.mul_le_mul_right (r-d) (Nat.le_add_left d (d-1))
    have hsplit : d*(r-1) ≤ d*(d-1)+d*(r-d) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  · intro i j
    simp only [matrix, Matrix.of_apply, col, row]
    split
    · exact dvd_trans (pow_dvd_pow x (by omega : d + (d-1) - j.val + (r-d) -
          (d-1 - i.val) ≤ r + i.val - j.val)) (hp.shift _ _)
    · exact dvd_trans (pow_dvd_pow x (by omega : d + (d-1) - j.val + (r-d) -
          (d - (i.val - (d-1))) ≤ r-1 + (i.val - (d-1)) - j.val)) (hp.deriv.shift _ _)

theorem order_deriv_unrestricted {S : Type*} [CommRing S] [Nontrivial S]
    (f : R →+* S) (u v : S)
    {P : (R[X])[X]} {r d : ℕ} (hp : P.natDegree ≤ d)
    (h : ∀ i j : ℕ, i + j < r → ((translate f u v P).coeff j).coeff i = 0) :
    (X-C u) ^ (min r d * (r-1)) ∣ (resultant P P.derivative d (d-1)).map f := by
  have hq := (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hp 1)
  have he := derivative_power_unrestricted (d := d) (hasOrder_iff_coeff.mpr h)
  rw [← translate_derivative, resultant_translate f u v hp hq] at he
  have h' := _root_.map_dvd (compRingHom (X-C u)) he
  simp only [coe_compRingHom_apply, pow_comp, X_comp, comp_assoc, add_comp,
    C_comp, sub_add_cancel, comp_X] at h'
  exact h'

section Prime
/-- Bundle the multiplier coefficients in a row relation as a polynomial. -/
private def bundle {k : ℕ} (a : Fin k → R) : R[X] :=
  ∑ i, C (a i) * X^i.val

private theorem bundle_coeff {k : ℕ} (a : Fin k → R) (i : Fin k) :
    (bundle a).coeff i.val = a i := by
  rw [bundle, finset_sum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have h : j.val ≠ i.val := fun h => hj (Fin.ext h)
    simp [C_mul_X_pow_eq_monomial, coeff_monomial, h]
  · simp

private theorem bundle_high {k i : ℕ} (a : Fin k → R) (hi : k ≤ i) :
    (bundle a).coeff i = 0 := by
  rw [bundle, finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  simp [C_mul_X_pow_eq_monomial, coeff_monomial, (show j.val ≠ i by omega)]

private theorem bundle_mul {k : ℕ} (a : Fin k → R) (p : R[X]) (j : ℕ) :
    (bundle a * p).coeff j = ∑ i, a i * (X^i.val * p).coeff j := by
  rw [bundle, Finset.sum_mul, finset_sum_coeff]
  simp only [mul_assoc, coeff_C_mul]

variable [IsDomain R]

private theorem bundle_mul_high {k m i : ℕ} (a : Fin k → R) {p : R[X]}
    (hp : p.natDegree ≤ m) (hi : k+m ≤ i) :
    (bundle a * p).coeff i = 0 := by
  rw [bundle_mul]
  apply Finset.sum_eq_zero
  intro j _
  have hh : (X^j.val * p).natDegree < i :=
    lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X_pow]; omega)
  rw [coeff_eq_zero_of_natDegree_lt hh, mul_zero]

/-- A zero determinant would give AP + BQ = 0 with B of degree below
the actual degree of P. No irreducibility over the extension field
containing the center is needed. The Q block may be padded. -/
theorem resultant_ne_zero_of_prime {P Q : R[X]} {n : ℕ} (hp : Prime P)
    (hq : Q.natDegree ≤ n) (hnd : ¬ P ∣ Q) :
    resultant P Q P.natDegree n ≠ 0 := by
  intro hz
  obtain ⟨v, hv, he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  let a : Fin n → R := fun i => v (Fin.castAdd P.natDegree i)
  let b : Fin P.natDegree → R := fun i => v (Fin.natAdd n i)
  have heq : bundle a * P + bundle b * Q = 0 := by
    ext j
    rw [coeff_add, coeff_zero]
    by_cases hj : j < n + P.natDegree
    · have h := congrFun he ⟨j,hj⟩
      change ∑ i, v i * matrix P Q P.natDegree n i ⟨j,hj⟩ = 0 at h
      rw [Fin.sum_univ_add] at h
      rw [bundle_mul, bundle_mul]
      simpa [matrix, a, b] using h
    · rw [bundle_mul_high a le_rfl (by omega), bundle_mul_high b hq (by omega), zero_add]
  have hdiv : P ∣ bundle b * Q := by
    rw [show bundle b * Q = -(bundle a * P) from eq_neg_of_add_eq_zero_right heq]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have hb : bundle b = 0 := by
    by_contra hb
    have hle := natDegree_le_of_dvd ((hp.dvd_or_dvd hdiv).resolve_right hnd) hb
    exact (leadingCoeff_ne_zero.mpr hb) (bundle_high b hle)
  rw [hb, zero_mul, add_zero] at heq
  have ha := (mul_eq_zero.mp heq).resolve_right hp.ne_zero
  apply hv
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change a j = 0
    rw [← bundle_coeff a j, ha, coeff_zero]
  · intro j
    change b j = 0
    rw [← bundle_coeff b j, hb, coeff_zero]

theorem resultant_derivative_ne_zero_of_prime [NoZeroSMulDivisors ℕ R]
    {P : R[X]} (hp : Prime P) (hd : P.natDegree ≠ 0) :
    resultant P P.derivative P.natDegree (P.natDegree-1) ≠ 0 := by
  apply resultant_ne_zero_of_prime hp (natDegree_derivative_le P)
  intro h
  have hne : P.derivative ≠ 0 := by
    intro hz
    apply hd
    apply Nat.eq_zero_of_le_zero
    apply natDegree_le_iff_coeff_eq_zero.mpr
    rintro (_|i) hi
    · exact (lt_irrefl _ hi).elim
    have hc : (i+1) • P.coeff (i+1) = 0 := by
      rw [nsmul_eq_mul, mul_comm, Nat.cast_add, Nat.cast_one, ← coeff_derivative, hz, coeff_zero]
    exact (smul_eq_zero.mp hc).resolve_left (Nat.succ_ne_zero i)
  exact not_le_of_gt (natDegree_derivative_lt hd) (natDegree_le_of_dvd h hne)

end Prime

open scoped NNReal
/-- Basic inequalities also obeyed by iterated sums of absolute coefficients. -/
structure Size (R : Type*) [CommRing R] where
  val : R → ℝ≥0
  zero : val 0 = 0
  one : val 1 = 1
  neg : ∀ a, val (-a) = val a
  add : ∀ a b, val (a+b) ≤ val a + val b
  mul : ∀ a b, val (a*b) ≤ val a * val b

namespace Size

/-- Coefficient modulus from a complex embedding. -/
def embedded (ψ : R →+* ℂ) : Size R where
  val t := ‖ψ t‖₊
  zero := by simp
  one := by simp
  neg := by simp
  add := by intro x y; rw [map_add]; exact nnnorm_add_le _ _
  mul := by intro x y; rw [map_mul, nnnorm_mul]

variable (N : Size R)

theorem sum_le {I : Type*} (s : Finset I) (f : I → R) :
    N.val (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (N.add _ _).trans (add_le_add le_rfl ih)

theorem prod_le {I : Type*} (s : Finset I) (f : I → R) :
    N.val (∏ i ∈ s, f i) ≤ ∏ i ∈ s, N.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.one]
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (N.mul _ _).trans (mul_le_mul_of_nonneg_left ih (zero_le _))

def l1 (p : R[X]) : ℝ≥0 := p.sum fun _ a => N.val a

theorem l1_range (p : R[X]) (k : ℕ) (hk : p.natDegree < k) :
    N.l1 p = ∑ i ∈ range k, N.val (p.coeff i) :=
  p.sum_over_range' (f := fun _ a => N.val a) (fun _ => N.zero) k hk

theorem l1_add (p q : R[X]) : N.l1 (p+q) ≤ N.l1 p + N.l1 q := by
  let k := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < k := Nat.lt_succ_of_le (le_max_left _ _)
  have hq : q.natDegree < k := Nat.lt_succ_of_le (le_max_right _ _)
  have hpq : (p+q).natDegree < k := Nat.lt_succ_of_le (natDegree_add_le _ _)
  rw [N.l1_range p k hp, N.l1_range q k hq, N.l1_range _ k hpq, ← sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => by rw [coeff_add]; exact N.add _ _)

theorem l1_sum {I : Type*} (s : Finset I) (f : I → R[X]) :
    N.l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N.l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (N.l1_add _ _).trans (add_le_add le_rfl ih)

theorem l1_monomial (a : R) (n : ℕ) : N.l1 (monomial n a) = N.val a :=
  sum_monomial_index _ (fun _ b => N.val b) N.zero

theorem l1_mul (p q : R[X]) : N.l1 (p*q) ≤ N.l1 p * N.l1 q := by
  rw [mul_eq_sum_sum]
  simp only [Polynomial.sum_def]
  apply (N.l1_sum _ _).trans
  change _ ≤ (∑ i ∈ p.support, N.val (p.coeff i)) * ∑ j ∈ q.support, N.val (q.coeff j)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply (N.l1_sum _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [N.l1_monomial]
  exact N.mul _ _

/-- Iterate this construction to use the sum of absolute coefficients
on polynomials with an arbitrary finite number of variables. -/
def poly : Size R[X] where
  val := N.l1
  zero := by simp [l1]
  one := by
    rw [← C_1, l1, sum_C_index (f := fun _ a => N.val a) N.zero]
    exact N.one
  neg := by
    intro a
    simp [l1, Polynomial.sum_def, N.neg]
  add := N.l1_add
  mul := N.l1_mul

theorem l1_X_pow_mul_le (p : R[X]) (i : ℕ) : N.l1 (X^i * p) ≤ N.l1 p := by
  apply (N.l1_mul _ _).trans
  rw [show (X : R[X])^i = monomial i 1 by rw [← C_mul_X_pow_eq_monomial, C_1, one_mul],
    N.l1_monomial, N.one, one_mul]

theorem partial_l1_le (p : R[X]) (k : ℕ) :
    (∑ j : Fin k, N.val (p.coeff j.val)) ≤ N.l1 p := by
  rw [Fin.sum_univ_eq_sum_range (fun j => N.val (p.coeff j))]
  let b := p.natDegree + 1 + k
  rw [N.l1_range p b (by unfold b; omega)]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by unfold b; omega))

theorem det_le {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I R) :
    N.val A.det ≤ ∏ i, ∑ j, N.val (A i j) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply', Fintype.prod_sum
    (κ := fun _ : I => I) (fun i j => N.val (A i j))]
  apply (N.sum_le _ _).trans
  let incl : Equiv.Perm I ↪ (I → I) :=
    ⟨fun σ i => σ i, fun _ _ h => Equiv.ext (congrFun h)⟩
  let f : (I → I) → ℝ≥0 := fun g => ∏ i, N.val (A i (g i))
  refine le_trans (b := ∑ g ∈ (univ.map incl), f g) ?_
    (Finset.sum_le_sum_of_subset (subset_univ _))
  rw [Finset.sum_map]
  apply Finset.sum_le_sum
  intro σ _
  rw [show (∏ i, A.transpose (σ i) i) = ∏ i, A i (σ i) from rfl]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp only [h, Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one, neg_mul,
      one_mul, N.neg] <;> exact N.prod_le _ _

/-- No factorial loss in the dimension of the determinant. -/
theorem resultant_le (P Q : R[X]) (m n : ℕ) :
    N.val (resultant P Q m n) ≤ N.l1 P ^ n * N.l1 Q ^ m := by
  apply (N.det_le _).trans
  rw [Fin.prod_univ_add]
  refine mul_le_mul ?_ ?_ (zero_le _) (zero_le _)
  · rw [show N.l1 P ^ n = ∏ _i : Fin n, N.l1 P by simp]
    apply Finset.prod_le_prod (fun _ _ => zero_le _)
    intro i _
    simp only [matrix, Matrix.of_apply, Fin.coe_castAdd, i.isLt, if_true]
    exact (N.partial_l1_le _ _).trans (N.l1_X_pow_mul_le _ _)
  · rw [show N.l1 Q ^ m = ∏ _i : Fin m, N.l1 Q by simp]
    apply Finset.prod_le_prod (fun _ _ => zero_le _)
    intro i _
    simp [matrix]
    exact (N.partial_l1_le _ _).trans (N.l1_X_pow_mul_le _ _)


theorem val_natCast_le (i : ℕ) : N.val (i : R) ≤ i := by
  induction i with
  | zero => simp [N.zero]
  | succ i ih =>
    rw [Nat.cast_succ]
    apply (N.add _ _).trans
    rw [N.one]
    exact by simpa using add_le_add ih (le_refl (1:ℝ≥0))

theorem l1_derivative_le (P : R[X]) {d : ℕ} (h : P.natDegree ≤ d) :
    N.l1 P.derivative ≤ d*N.l1 P := by
  have hd : P.derivative.natDegree < d+1 :=
    Nat.lt_succ_of_le ((natDegree_derivative_le P).trans (by omega))
  have hz : P.derivative.coeff d = 0 := by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h), zero_mul]
  rw [N.l1_range _ (d+1) hd, N.l1_range P (d+1) (by omega), Finset.sum_range_succ,
    hz, N.zero, add_zero, Finset.sum_range_succ' (fun i => N.val (P.coeff i)) d, mul_add]
  refine le_trans ?_ (le_add_right le_rfl)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [coeff_derivative, mul_comm (d:ℝ≥0)]
  apply (N.mul _ _).trans
  rw [← Nat.cast_succ]
  exact mul_le_mul_of_nonneg_left ((N.val_natCast_le (i+1)).trans (by exact_mod_cast mem_range.mp hi)) (zero_le _)

theorem resultant_derivative_le (P : R[X]) {d : ℕ} (h : P.natDegree ≤ d) :
    N.val (resultant P P.derivative d (d-1)) ≤ N.l1 P ^ (d-1) * (d*N.l1 P)^d := by
  apply (N.resultant_le _ _ _ _).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le _) (N.l1_derivative_le P h) _) (zero_le _)

end Size

/-! ### Complex roots and coefficient contraction -/
theorem linear_factor_contraction {u : ℂ} {B : ℝ} (hu : 1 < ‖u‖) {Q : ℂ[X]}
    (h : ∀ i, ‖((X - C u) * Q).coeff i‖ ≤ B) :
    ∀ i, ‖Q.coeff i‖ ≤ B / (‖u‖ - 1) := by
  have hd : 0 < ‖u‖ - 1 := by linarith
  intro i
  induction i with
  | zero =>
    have h₀ := h 0
    rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, norm_neg, _root_.norm_mul] at h₀
    rw [le_div_iff₀ hd]
    linarith [norm_nonneg (Q.coeff 0)]
  | succ i ih =>
    have hs := h (i+1)
    rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, norm_sub_rev] at hs
    have hi := (norm_sub_norm_le _ _).trans hs
    rw [_root_.norm_mul] at hi
    have he : B / (‖u‖ - 1) * (‖u‖ - 1) = B := div_mul_cancel₀ _ hd.ne'
    apply le_of_mul_le_mul_left _ (show 0 < ‖u‖ by linarith)
    linarith

theorem leading_bound_of_root_power {u : ℂ} {B : ℝ} (hu : 1 < ‖u‖) {r : ℕ} {P : ℂ[X]}
    (hd : (X - C u) ^ r ∣ P) (h : ∀ i, ‖P.coeff i‖ ≤ B) :
    ‖P.leadingCoeff‖ * (‖u‖ - 1) ^ r ≤ B := by
  induction r generalizing P B with
  | zero =>
    rw [pow_zero, mul_one]
    exact h P.natDegree
  | succ r ih =>
    obtain ⟨Q, rfl⟩ := hd
    rw [pow_succ', mul_assoc] at h ⊢
    have h' := ih (P := (X - C u) ^ r * Q) (dvd_mul_right _ _)
      (linear_factor_contraction hu h)
    rw [leadingCoeff_mul, (monic_X_sub_C u).leadingCoeff, one_mul, pow_succ, ← mul_assoc]
    exact (le_div_iff₀ (by linarith : 0 < ‖u‖ - 1)).mp h'

theorem Size.coeff_le (N : Size R) (P : R[X]) (k : ℕ) :
    N.val (P.coeff k) ≤ N.l1 P := by
  let b := P.natDegree + k + 1
  rw [N.l1_range P b (by unfold b; omega)]
  exact Finset.single_le_sum (f := fun i => N.val (P.coeff i))
    (fun _ _ => zero_le _) (mem_range.mpr (by unfold b; omega : k < b))

/-- The nonzero leading coefficient of a polynomial over a discrete
subring of the complex numbers has modulus at least one. -/
theorem root_power_height {u : ℂ} (hu : 1 < ‖u‖) {r : ℕ} {P : R[X]}
    (ψ : R →+* ℂ) (hψ : ∀ a : R, a ≠ 0 → 1 ≤ ‖ψ a‖)
    (hp : P ≠ 0) (hd : (X - C u) ^ r ∣ P.map ψ) :
    (‖u‖ - 1) ^ r ≤ ((Size.embedded ψ).l1 P : ℝ) := by
  have h₁ := hψ _ (leadingCoeff_ne_zero.mpr hp)
  have hn : ψ P.leadingCoeff ≠ 0 := norm_pos_iff.mp (by linarith)
  have he := leading_bound_of_root_power hu hd (B := ((Size.embedded ψ).l1 P : ℝ))
    (fun i => by
      rw [coeff_map]
      exact NNReal.coe_le_coe.mpr ((Size.embedded ψ).coeff_le P i))
  rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hn] at he
  exact (le_mul_of_one_le_left (pow_nonneg (sub_nonneg.mpr hu.le) _) h₁).trans he

/-- At the center, the loss from using coefficient contraction in place
of Mahler measure costs less than half the lower exponent. -/
theorem log_lower {u : ℂ} {H : ℝ} (hH : 4 ≤ H) (hu : H / 2 ≤ Real.log ‖u‖) :
    1 < ‖u‖ ∧ H / 4 ≤ Real.log (‖u‖ - 1) := by
  have hne : 0 < ‖u‖ := by
    by_contra! h
    rw [le_antisymm h (norm_nonneg _), Real.log_zero] at hu
    linarith
  have h := Real.log_le_sub_one_of_pos hne
  have hu' : 1 < ‖u‖ := by linarith
  have h' : ‖u‖ ≤ 2*(‖u‖-1) := by linarith
  have hl := Real.log_le_log hne h'
  rw [Real.log_mul (by norm_num) (by linarith)] at hl
  exact ⟨hu',by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]⟩

/-- The arithmetic contradiction works even at much weaker cutoffs
than the ones supplied by the factor selection in Part I. -/
theorem multiplicity_contradiction {H d r s L : ℝ}
    (hH : 10^100 ≤ H) (hr : 2 ≤ r) (hd : 0 < d)
    (hs : d ≤ 10^21*s) (hd' : d ≤ 10^21*r)
    (hL : 0 ≤ L) (hsmall : 10^60*L ≤ r*H)
    (hresult : s*(r-1)*(H/4) ≤ (d-1)*L + d*(Real.log d + L)) : False := by
  have hr' : 0 < r := by linarith
  have hs' : 0 < s := by linarith
  have hH' : 0 < H := by linarith
  have hlog : 10^60*Real.log d ≤ r*H := by
    linarith only [Real.log_le_sub_one_of_pos hd,hd',mul_le_mul_of_nonneg_left hH hr'.le,hr']
  have hs'' : d*r*H ≤ 10^21*(s*r*H) := by
    linarith only [mul_le_mul_of_nonneg_right hs (mul_pos hr' hH').le]
  have hr'' : s*r*H ≤ 2*(s*(r-1)*H) := by
    linarith only [mul_le_mul_of_nonneg_right hr (mul_pos hs' hH').le]
  linarith only [hresult, mul_le_mul_of_nonneg_left hsmall hd.le,
    mul_le_mul_of_nonneg_left hlog hd.le, hs'', hr'', hL, mul_pos (mul_pos hd hr') hH']

/-- The coefficient norm used before translating either coordinate. -/
def height (ψ : R →+* ℂ) (P : (R[X])[X]) : ℝ := ((Size.embedded ψ).poly.l1 P : ℝ)

theorem one_le_height (ψ : R →+* ℂ) (hψ : ∀ a : R, a ≠ 0 → 1 ≤ ‖ψ a‖)
    {P : (R[X])[X]} (hp : P ≠ 0) : 1 ≤ height ψ P := by
  have h := hψ _ (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp))
  have h₁ := (Size.embedded ψ).coeff_le P.leadingCoeff P.leadingCoeff.natDegree
  have h₂ := (Size.embedded ψ).poly.coeff_le P P.natDegree
  exact h.trans (NNReal.coe_le_coe.mpr (h₁.trans h₂))

/-- The Sylvester upper bound and the complex root inequality, combined. -/
theorem derivative_height [IsDomain R] [NoZeroSMulDivisors ℕ R[X]]
    (ψ : R →+* ℂ) (hψ : ∀ a : R, a ≠ 0 → 1 ≤ ‖ψ a‖)
    {P : (R[X])[X]} (hp : Prime P) (hd : 0 < P.natDegree)
    {u v : ℂ} (hu : 1 < ‖u‖) {r : ℕ}
    (h : ∀ i j : ℕ, i + j < r → ((translate ψ u v P).coeff j).coeff i = 0) :
    (‖u‖-1) ^ (min r P.natDegree * (r-1)) ≤
      height ψ P ^ (P.natDegree-1) * (P.natDegree * height ψ P)^P.natDegree := by
  have hl := root_power_height hu ψ hψ (resultant_derivative_ne_zero_of_prime hp hd.ne')
    (order_deriv_unrestricted ψ u v le_rfl h)
  have he := NNReal.coe_le_coe.mpr ((Size.embedded ψ).poly.resultant_derivative_le P le_rfl)
  rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_natCast] at he
  exact hl.trans he

/-- The selected prime factor has multiplicity one at the center.
The degree is the degree in the second variable. Coefficients and height
are those of the original polynomial, before translation. -/
theorem simple_of_height [IsDomain R] [NoZeroSMulDivisors ℕ R[X]]
    (ψ : R →+* ℂ) (hψ : ∀ a : R, a ≠ 0 → 1 ≤ ‖ψ a‖)
    {P : (R[X])[X]} (hp : Prime P) (hd : 0 < P.natDegree)
    {H : ℝ} (hH : 10^100 ≤ H) {u v : ℂ} (hu : H / 2 ≤ Real.log ‖u‖)
    {r : ℕ} (hr : 0 < r) (hd' : P.natDegree ≤ 10^21*r)
    (hsmall : 10^60 * Real.log (height ψ P) ≤ r*H)
    (h : ∀ i j : ℕ, i + j < r → ((translate ψ u v P).coeff j).coeff i = 0) : r = 1 := by
  by_contra hr'
  have hr₂ : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
  have hd₂ : (0:ℝ) < P.natDegree := by exact_mod_cast hd
  have hd₃ : (P.natDegree:ℝ) ≤ 10^21*r := by exact_mod_cast hd'
  have hs : (P.natDegree:ℝ) ≤ 10^21*(min r P.natDegree:ℕ) := by
    rcases le_total r P.natDegree with le|le
    · rw [min_eq_left le]; exact hd₃
    · rw [min_eq_right le]
      linarith
  have hL := one_le_height ψ hψ hp.ne_zero
  have hpos : 0 < height ψ P := by linarith
  obtain ⟨hu₁,hu₂⟩ := log_lower (by linarith : 4 ≤ H) hu
  have hpow : 0 < ‖u‖ - 1 := by linarith
  have hbound := derivative_height ψ hψ hp hd hu₁ h
  have hlog := Real.log_le_log (pow_pos hpow _) hbound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_mul hd₂.ne' hpos.ne', Nat.cast_mul,
    Nat.cast_sub hr, Nat.cast_sub hd, Nat.cast_one] at hlog
  apply multiplicity_contradiction hH hr₂ hd₂ hs hd₃ (Real.log_nonneg hL) hsmall
  exact le_trans (mul_le_mul_of_nonneg_left hu₂
    (mul_nonneg (Nat.cast_nonneg _) (by linarith))) hlog


open Matrix
/-- Adjugate identity, allowing coefficients that are not rational. -/
theorem dvd_det_mul_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (v : ι → R) (d : R)
    (h : ∀ i, d ∣ (M *ᵥ v) i) (j : ι) : d ∣ M.det * v j := by
  have hh : d ∣ (M.adjugate *ᵥ (M *ᵥ v)) j :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _
  rw [mulVec_mulVec, adjugate_mul, Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at hh
  exact hh

private theorem eval₂_fin (φ : R →+* S) (v : S) {P : R[X]} {n : ℕ}
    (h : P.natDegree < n) :
    (∑ j : Fin n, φ (P.coeff j.val) * v ^ j.val) = eval₂ φ v P := by
  rw [eval₂_eq_sum_range' φ h, ← Fin.sum_univ_eq_sum_range]

theorem dvd_resultant_of_eval [Nontrivial R] (φ : R →+* S) (v d : S)
    {P Q : R[X]} {m n : ℕ} (hm : P.natDegree ≤ m) (hn : Q.natDegree ≤ n)
    (hpos : 0 < n + m) (hp : d ∣ eval₂ φ v P) (hq : d ∣ eval₂ φ v Q) :
    d ∣ φ (resultant P Q m n) := by
  let M := φ.mapMatrix (matrix P Q m n)
  let powers : Fin (n+m) → S := fun j => v ^ j.val
  have row : ∀ i, d ∣ (M *ᵥ powers) i := by
    intro i
    change d ∣ ∑ j : Fin (n+m), φ (matrix P Q m n i j) * v ^ j.val
    by_cases hi : i.val < n
    · have hdeg : (X^i.val * P).natDegree < n+m := by
        apply lt_of_le_of_lt natDegree_mul_le
        rw [natDegree_X_pow]
        omega
      simp only [matrix, of_apply, if_pos hi]
      rw [eval₂_fin φ v hdeg, eval₂_mul]
      exact dvd_mul_of_dvd_right hp _
    · have hdeg : (X^(i.val-n) * Q).natDegree < n+m := by
        apply lt_of_le_of_lt natDegree_mul_le
        rw [natDegree_X_pow]
        omega
      simp only [matrix, of_apply, if_neg hi]
      rw [eval₂_fin φ v hdeg, eval₂_mul]
      exact dvd_mul_of_dvd_right hq _
  have h := dvd_det_mul_of_mulVec M powers d row ⟨0,hpos⟩
  rw [resultant, φ.map_det]
  simpa only [powers, pow_zero, mul_one] using h

/-- For the resulting small factor the graph is nonsingular over the
first coordinate. The proof does not assume absolute irreducibility. -/
theorem smooth_at_center [IsDomain R] [NoZeroSMulDivisors ℕ R[X]]
    (ψ : R →+* ℂ) (hψ : ∀ a : R, a ≠ 0 → 1 ≤ ‖ψ a‖)
    {P : (R[X])[X]} (hp : Prime P) (hd : 0 < P.natDegree)
    {H : ℝ} (hH : 10^100 ≤ H) {u v : ℂ} (hu : H / 2 ≤ Real.log ‖u‖)
    (hd' : P.natDegree ≤ 10^21)
    (hsmall : 10^60 * Real.log (height ψ P) ≤ H)
    (hz : (eval₂ (mapRingHom ψ) (C v) P).eval u = 0) :
    (eval₂ (mapRingHom ψ) (C v) P.derivative).eval u ≠ 0 := by
  intro hz'
  have hn := resultant_derivative_ne_zero_of_prime hp hd.ne'
  have hdiv := dvd_resultant_of_eval (mapRingHom ψ) (C v)
    (X-C u) (le_refl P.natDegree) (natDegree_derivative_le P)
    (by omega) (dvd_iff_isRoot.mpr hz) (dvd_iff_isRoot.mpr hz')
  obtain ⟨hu₁,hu₂⟩ := log_lower (by linarith : 4 ≤ H) hu
  have hl := root_power_height hu₁ ψ hψ hn (r := 1) (by rw [pow_one]; exact hdiv)
  rw [pow_one] at hl
  have he := NNReal.coe_le_coe.mpr ((Size.embedded ψ).poly.resultant_derivative_le P le_rfl)
  rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_natCast] at he
  have hL := one_le_height ψ hψ hp.ne_zero
  have hpos : 0 < height ψ P := by linarith
  have hd₂ : (0:ℝ) < P.natDegree := by exact_mod_cast hd
  have hd₃ : (P.natDegree:ℝ) ≤ 10^21 := by exact_mod_cast hd'
  have hbound : ‖u‖-1 ≤ height ψ P ^ (P.natDegree-1) * (P.natDegree * height ψ P)^P.natDegree :=
    hl.trans he
  have hlog := Real.log_le_log (sub_pos.mpr hu₁) hbound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul hd₂.ne' hpos.ne', Nat.cast_sub hd, Nat.cast_one] at hlog
  apply multiplicity_contradiction (s := 1) (r := 2) hH le_rfl hd₂
    (by linarith) (by linarith) (Real.log_nonneg hL) (by linarith)
  linarith

/-- Elimination at the last graph jet. Each degree and height bound is
on the polynomial before specializing v. The jet itself is complex. -/
theorem graph_exclusion [IsDomain R] (ψ : R →+* ℂ) (hψ : ∀ a : R, a ≠ 0 → 1 ≤ ‖ψ a‖)
    {P Q : (R[X])[X]} (hp : Prime P) (hd : 0 < P.natDegree) (hq : ¬ P ∣ Q)
    {H J : ℝ} (hH : 4 ≤ H) (hJ : 0 < J) {u : ℂ} (hu : H / 2 ≤ Real.log ‖u‖)
    {v : ℂ[X]} {r : ℕ} (hr : J/200 ≤ r)
    (hheight : (Q.natDegree:ℝ)*Real.log (height ψ P) +
      (P.natDegree:ℝ)*Real.log (height ψ Q) ≤ J*H/1000)
    (hP : (X-C u)^r ∣ eval₂ (mapRingHom ψ) v P)
    (hQ : (X-C u)^r ∣ eval₂ (mapRingHom ψ) v Q) : False := by
  have hn := resultant_ne_zero_of_prime hp le_rfl hq
  have hdiv := dvd_resultant_of_eval (mapRingHom ψ) v
    ((X-C u)^r) (le_refl P.natDegree) (le_refl Q.natDegree) (by omega) hP hQ
  obtain ⟨hu₁,hu₂⟩ := log_lower hH hu
  have hl := root_power_height hu₁ ψ hψ hn (r := r) hdiv
  have he := NNReal.coe_le_coe.mpr ((Size.embedded ψ).poly.resultant_le P Q P.natDegree Q.natDegree)
  rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_pow] at he
  have hbound : (‖u‖-1)^r ≤ height ψ P ^ Q.natDegree * height ψ Q ^ P.natDegree := hl.trans he
  have hpos : 0 < height ψ P := lt_of_lt_of_le zero_lt_one (one_le_height ψ hψ hp.ne_zero)
  have hpos' : 0 < height ψ Q :=
    lt_of_lt_of_le zero_lt_one (one_le_height ψ hψ (fun h => hq (h ▸ dvd_zero _)))
  have hlog := Real.log_le_log (pow_pos (sub_pos.mpr hu₁) r) hbound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  have hH' : 0 < H := by linarith
  linarith only [hlog, hheight, mul_pos hJ hH', mul_le_mul_of_nonneg_right hr hH'.le,
    mul_le_mul_of_nonneg_left hu₂ (Nat.cast_nonneg r)]

/-- A factor independent of the second variable cannot have high
multiplicity at this center with the selected height. -/
theorem degree_positive (ψ : R →+* ℂ) (hψ : ∀ a : R, a ≠ 0 → 1 ≤ ‖ψ a‖)
    {P : (R[X])[X]} (hp : P ≠ 0)
    {H : ℝ} (hH : 10^100 ≤ H) {u v : ℂ} (hu : H / 2 ≤ Real.log ‖u‖)
    {r : ℕ} (hr : 0 < r)
    (hsmall : 10^60 * Real.log (height ψ P) ≤ r*H)
    (h : ∀ i j : ℕ, i + j < r → ((translate ψ u v P).coeff j).coeff i = 0) :
    0 < P.natDegree := by
  by_contra! hzero
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hzero)
  have ha : P.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact hp he
  have hm := hasOrder_iff_coeff.mpr h 0
  rw [Nat.sub_zero, translate, he, map_C, C_comp, coeff_C_zero,
    RingHom.comp_apply, coe_compRingHom_apply] at hm
  have hm' := _root_.map_dvd (compRingHom (X-C u)) hm
  simp only [coe_compRingHom_apply, pow_comp, X_comp, comp_assoc, add_comp,
    C_comp, sub_add_cancel, comp_X] at hm'
  obtain ⟨hu₁,hu₂⟩ := log_lower (by linarith : 4 ≤ H) hu
  have hl := root_power_height hu₁ ψ hψ ha (r := r) hm'
  have hv : (‖u‖-1)^r ≤ height ψ P :=
    hl.trans (NNReal.coe_le_coe.mpr ((Size.embedded ψ).poly.coeff_le P 0))
  have hlog := Real.log_le_log (pow_pos (sub_pos.mpr hu₁) r) hv
  rw [Real.log_pow] at hlog
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hH' : 0 < H := by linarith
  linarith only [hlog, hsmall, mul_pos hr' hH', mul_le_mul_of_nonneg_left hu₂ hr'.le]

/-- At every selected prime factor the order equals one and the partial
derivative in the second coordinate is nonzero. -/
theorem selected_factor [IsDomain R] [NoZeroSMulDivisors ℕ R[X]]
    (ψ : R →+* ℂ) (hψ : ∀ a : R, a ≠ 0 → 1 ≤ ‖ψ a‖)
    {P : (R[X])[X]} (hp : Prime P)
    {H : ℝ} (hH : 10^100 ≤ H) {u v : ℂ} (hu : H / 2 ≤ Real.log ‖u‖)
    {r : ℕ} (hr : 0 < r) (hd' : P.natDegree ≤ 10^21*r)
    (hsmall : 10^60 * Real.log (height ψ P) ≤ r*H)
    (h : ∀ i j : ℕ, i + j < r → ((translate ψ u v P).coeff j).coeff i = 0)
    (hz : (eval₂ (mapRingHom ψ) (C v) P).eval u = 0) :
    r = 1 ∧ (eval₂ (mapRingHom ψ) (C v) P.derivative).eval u ≠ 0 := by
  have hd := degree_positive ψ hψ hp.ne_zero hH hu hr hsmall h
  have hs := simple_of_height ψ hψ hp hd hH hu hr hd' hsmall h
  subst r
  rw [mul_one] at hd'
  rw [Nat.cast_one, one_mul] at hsmall
  exact ⟨rfl,smooth_at_center ψ hψ hp hd hH hu hd' hsmall hz⟩

end D18.LocalMultiplicity
end

end

section

namespace D18.Uniform

/-- Zero must be excluded from a theorem that bounds every extension. -/
theorem zero_exception (T M : ℕ) : ¬ PowerBound 0 T M := by
  intro hp
  let h : ℤ := T + (3:ℤ)
  let d : ℤ := (h^4)^M + h + 1
  have hh : 3 ≤ h := by unfold h; omega
  have hp0 : 0 ≤ (h^4)^M := pow_nonneg (by positivity) _
  have hd : h < d := by unfold d; omega
  have h2 : h ≤ h^2 := by nlinarith
  have h4 : h^2 ≤ h^4 := by nlinarith [sq_nonneg (h^2-1)]
  have hd2 : d ≤ d^2 := by nlinarith
  have hd4 : d^2 ≤ d^4 := by nlinarith [sq_nonneg (d^2-1)]
  have hbig : (T:ℤ) < h^4 := by
    have : (T:ℤ) < h := by unfold h; omega
    omega
  have hh' : h^2 < d^2 := by nlinarith
  have hhd : h^4 < d^4 := by linarith only [mul_self_lt_mul_self (sq_nonneg h) hh']
  have hu : (h^4)^M < d^4 := by
    have : (h^4)^M < d := by unfold d; omega
    omega
  have hv : Valid ((1:R)^2) ((2:R)^2) ((h:R)^2) ((d:R)^2) := by
    have hh4 : 4 < h^2 := by nlinarith
    unfold Valid
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro he <;>
      have he' := congrArg R.re he <;> simp [pow_two] at he' <;>
      linarith only [hh4,hh',he',hh,hd]
  have nh (x : ℤ) : norm ((x:R)^2) = x^4 := by
    rw [sq, norm_mul]
    simp only [norm, R.intCast_re, R.intCast_im]
    ring
  have hs : Sorted ((1:R)^2) ((2:R)^2) ((h:R)^2) ((d:R)^2) := by
    unfold Sorted
    rw [nh h,nh d,show norm ((1:R)^2) = 1 by decide, show norm ((2:R)^2) = 16 by decide]
    have : 16 ≤ h^4 := by nlinarith [show 9 ≤ h^2 by nlinarith]
    omega
  have hx := hp _ _ _ _ (quad_zero_of_squares hv) hs (by rw [nh]; exact hbig)
  rw [nh, nh] at hx
  exact (not_le_of_gt hu) hx

open LocalMultiplicity Polynomial

/-- Specialize elimination on the graph to R, the actual center and
the paper's degree and logarithmic height estimates. -/
theorem last_resultant {F W : (R[X])[X]} (hf : Prime F) (hd : 0 < F.natDegree)
    (hw : ¬ F ∣ W) {H U J : ℝ} (hH : 4 ≤ H) (hJ : 0 < J)
    (hU : 0 ≤ U) (hu : 10^490 * U < J * H)
    {u : ℂ} (hc : H/2 ≤ Real.log ‖u‖) {v : ℂ[X]} {r : ℕ} (hr : J/200 ≤ r)
    (hfd : (F.natDegree:ℝ) ≤ 10^21) (hwd : (W.natDegree:ℝ) ≤ 10^16 * J)
    (hfh : 10^229 * Real.log (height Translate.inc F) ≤ H)
    (hwh : Real.log (height Translate.inc W) ≤ 10^40 * U)
    (hF : (X-C u)^r ∣ eval₂ (mapRingHom Translate.inc) v F)
    (hW : (X-C u)^r ∣ eval₂ (mapRingHom Translate.inc) v W) : False := by
  refine graph_exclusion Translate.inc (fun _ hx => Translate.discrete hx)
    hf hd hw hH hJ hc hr ?_ hF hW
  have h0 : 0 ≤ H := by linarith
  linarith only [hu, hU, mul_le_mul_of_nonneg_right hwd h0,
    mul_le_mul_of_nonneg_left hfh (Nat.cast_nonneg W.natDegree),
    mul_le_mul_of_nonneg_left hwh (Nat.cast_nonneg F.natDegree),
    mul_le_mul_of_nonneg_right hfd hU]

end D18.Uniform

namespace D18.Uniform

open Translate

/-- An integral threshold for the squared norm used by PowerBound. -/
def threshold (n : R) (M : ℕ) := (18 + 2*(norm n).toNat)^M

/-- A violation at the integral threshold produces exactly the two
strict complex-modulus inequalities used in the proof. -/
theorem from_violation {n : R} {M : ℕ} (h : ¬ PowerBound n (threshold n M) M) :
    ∃ a b c d, Quad n a b c d ∧ Sorted a b c d ∧
      (3 + ‖inc n‖)^M < ‖inc c‖ ∧ ‖inc c‖^M < ‖inc d‖ := by
  unfold PowerBound at h
  push_neg at h
  obtain ⟨a,b,c,d,hq,ho,hc,hd⟩ := h
  refine ⟨a,b,c,d,hq,ho,?_,?_⟩
  · have hh : (3+‖inc n‖)^2 ≤ 18 + 2 * ‖inc n‖^2 := by
      linarith only [sq_nonneg (‖inc n‖-3)]
    have ht : (threshold n M : ℝ) = (18 + 2 * ‖inc n‖^2)^M := by
      unfold threshold
      rw [inc_norm]
      push_cast
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Power.nn n)]
    have hc' : (threshold n M : ℝ) < (norm c : ℝ) := by exact_mod_cast hc
    rw [ht, ← inc_norm] at hc'
    have hm := (pow_le_pow_left₀ (sq_nonneg _) hh M).trans_lt hc'
    rw [← pow_mul, mul_comm 2 M, pow_mul] at hm
    exact lt_of_not_ge (fun he => (not_le_of_gt hm) (pow_le_pow_left₀ (norm_nonneg _) he _))
  · have hd' : (norm c : ℝ)^M < (norm d : ℝ) := by exact_mod_cast hd
    rw [← inc_norm, ← inc_norm, ← pow_mul, mul_comm 2 M, pow_mul] at hd'
    exact lt_of_not_ge (fun he => (not_le_of_gt hd') (pow_le_pow_left₀ (norm_nonneg _) he _))

end D18.Uniform

end
