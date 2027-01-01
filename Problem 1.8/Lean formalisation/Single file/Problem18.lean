import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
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
import Mathlib.Data.Fintype.Pigeonhole
import Std
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Data.Rat.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.GCongr
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Problem 1.8 over ℤ[√-2]

Write N(x) = x.re² + 2 x.im². Heights in this file are squared moduli.
For every parameter n and k ≥ 1, D18.Subcubic.test_iff decides existence
with N(d)^k N(c) ≤ (N(c)³)^k after sorting. No external estimate is used.
Other unconditional results include D18.Gap.cubic_gap,
D18.Power.center_multiplicative_independence, D18.Four.upper,
D18.Small.extension, D18.conicSearch_iff and D18.outside_residual_iff.

D18.Uniform.power_bound proves the general uniform power estimate for
every nonzero n. D18.Uniform.power_bound_complex gives the modulus form.
D18.Uniform.power_bound_iff also accounts for the exceptional input zero.
The unrestricted decision theorem D18.Uniform.complete_after_power still
requires effective descent and extension bounds on residual inputs.
-/

/-! ## Basic -/
section

/-! The integer coordinate model for ℤ[√-2]. A square is allowed to be zero. -/
namespace D18

@[ext] structure R where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

namespace R

instance : Zero R := ⟨⟨0, 0⟩⟩
instance : One R := ⟨⟨1, 0⟩⟩
instance : Add R := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg R := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Mul R := ⟨fun x y =>
  ⟨x.re * y.re - 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] theorem zero_re : (0 : R).re = 0 := rfl
@[simp] theorem zero_im : (0 : R).im = 0 := rfl
@[simp] theorem one_re : (1 : R).re = 1 := rfl
@[simp] theorem one_im : (1 : R).im = 0 := rfl
@[simp] theorem add_re (x y : R) : (x+y).re = x.re+y.re := rfl
@[simp] theorem add_im (x y : R) : (x+y).im = x.im+y.im := rfl
@[simp] theorem neg_re (x : R) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : R) : (-x).im = -x.im := rfl
@[simp] theorem mul_re (x y : R) : (x*y).re = x.re*y.re - 2*x.im*y.im := rfl
@[simp] theorem mul_im (x y : R) : (x*y).im = x.re*y.im + x.im*y.re := rfl

instance : CommRing R := by
  refine {
    add := (· + ·), zero := 0, neg := Neg.neg, mul := (· * ·), one := 1
    nsmul := nsmulRec, zsmul := zsmulRec
    natCast := fun n => ⟨n, 0⟩
    intCast := fun z => ⟨z, 0⟩
    add_assoc := ?_, add_comm := ?_, add_zero := ?_, zero_add := ?_
    neg_add_cancel := ?_, mul_assoc := ?_, mul_comm := ?_
    mul_one := ?_, one_mul := ?_, zero_mul := ?_, mul_zero := ?_
    left_distrib := ?_, right_distrib := ?_ } <;>
    intros <;> apply R.ext <;> simp <;> ring

@[simp] theorem sub_re (x y : R) : (x-y).re = x.re-y.re := rfl
@[simp] theorem sub_im (x y : R) : (x-y).im = x.im-y.im := rfl
@[simp] theorem natCast_re (n : ℕ) : (n : R).re = n := rfl
@[simp] theorem natCast_im (n : ℕ) : (n : R).im = 0 := rfl
@[simp] theorem intCast_re (z : ℤ) : (z : R).re = z := rfl
@[simp] theorem intCast_im (z : ℤ) : (z : R).im = 0 := rfl
@[simp] theorem ofNat_re (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R).re = n := rfl
@[simp] theorem ofNat_im (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R).im = 0 := rfl

instance : Nontrivial R := ⟨⟨0,1,by decide⟩⟩
instance : CharZero R where
  cast_injective _ _ h := by simpa using congrArg re h

end R

def norm (x : R) : ℤ := x.re^2 + 2*x.im^2

theorem norm_mul (x y : R) : norm (x*y) = norm x * norm y := by
  simp [norm]
  ring

def Square (x : R) : Prop := ∃ r : R, r*r = x

def Valid (a b c d : R) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def Quad (n a b c d : R) : Prop :=
  Valid a b c d ∧ Square (a*b+n) ∧ Square (a*c+n) ∧ Square (a*d+n) ∧
  Square (b*c+n) ∧ Square (b*d+n) ∧ Square (c*d+n)

/-- The unit slice of the exceptional conic, at n = 8. -/
theorem unitConic {x y : R} (hq : x*x+x*y+y*y = 7)
    (hv : Valid 1 (x*x-8) (y*y-8) ((x+y)*(x+y)-8)) :
    Quad 8 1 (x*x-8) (y*y-8) ((x+y)*(x+y)-8) := by
  refine ⟨hv, ⟨x, by ring⟩, ⟨y, by ring⟩, ⟨x+y, by ring⟩,
    ⟨x*y+4, ?_⟩, ⟨x*x+x*y-4, ?_⟩, ⟨y*y+x*y-4, ?_⟩⟩
  all_goals linear_combination 8 * hq

end D18

end

/-! ## Pell -/
section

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

end

/-! ## Recovery -/
section

/-!
# Recovering a fourth entry and algebraic identities for the gap argument

The first section works in a field containing the chosen square roots.
The noncoincidence argument in the second section instead requires that
the parameter remain a nonsquare in the field under consideration.
The results are algebraic. They do not bound heights or enumerate units.
-/

namespace D18

section Recovery

variable {F : Type*} [Field F]

/-- The parameter U for three chosen roots of the shifted fourth entry. -/
def shiftRatio (x y z : F) : F := (x-y)/(x-z)

/-- The rational expression for the square of T = x-z. -/
def recoverTSq (A B C U : F) : F := ((A-B)-U*(A-C))/(U*(1-U))

/-- The rational map from the three shifts and U to the fourth entry. -/
def recoverD (A B C U : F) : F :=
  let S := recoverTSq A B C U
  (S + 2*(A-C) + (A-C)^2/S)/4 - A

theorem shift_ne {n p q : F} (hn : n ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : p ≠ q) : n/p ≠ n/q := by
  intro h
  exact hpq (mul_left_cancel₀ hn ((div_eq_div_iff hp hq).mp h).symm)

theorem normalized_root {n p d r s : F} (hp : p ≠ 0) (hr : r^2 = p*d+n)
    (hs : s^2 = p) : (r/s)^2 = d+n/p := by
  rw [div_pow, hr, hs, div_eq_iff hp]
  field_simp
  ring

theorem shift_factors {A B d x y : F} (hx : x^2 = d+A) (hy : y^2 = d+B) :
    (x-y)*(x+y) = A-B := by
  linear_combination hx - hy

theorem shift_factors_ne {A B d x y : F} (hx : x^2 = d+A) (hy : y^2 = d+B)
    (hab : A ≠ B) : x-y ≠ 0 ∧ x+y ≠ 0 := by
  rw [← mul_ne_zero_iff, shift_factors hx hy]
  exact sub_ne_zero.mpr hab

/-- The two equivalent expressions for the recovery map. -/
theorem recoverD_compact [CharZero F] {A B C U : F} (hs : recoverTSq A B C U ≠ 0) :
    recoverD A B C U = (recoverTSq A B C U + (A-C))^2 / (4*recoverTSq A B C U) - A := by
  unfold recoverD
  field_simp
  ring

/-- All denominators in the recovery formulas are nonzero on genuine input. -/
structure Recovery (A B C x y z d : F) : Prop where
  diff_ne : x-z ≠ 0
  shift_diff_ne : A-C ≠ 0
  ratio_ne : shiftRatio x y z ≠ 0
  complement : 1-shiftRatio x y z = (y-z)/(x-z)
  complement_ne : 1-shiftRatio x y z ≠ 0
  excluded : shiftRatio x y z ≠ (A-B)/(A-C)
  tsq : recoverTSq A B C (shiftRatio x y z) = (x-z)^2
  tsq_ne : recoverTSq A B C (shiftRatio x y z) ≠ 0
  fourth : recoverD A B C (shiftRatio x y z) = d

/-- Recovery from three pairwise distinct shifts, with no restriction on root signs. -/
theorem recovery [CharZero F] {A B C x y z d : F}
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (hx : x^2 = d+A) (hy : y^2 = d+B) (hz : z^2 = d+C) :
    Recovery A B C x y z d := by
  let U := shiftRatio x y z
  have ht := (shift_factors_ne hx hz hac).1
  have hδ := sub_ne_zero.mpr hac
  have hu : U ≠ 0 := div_ne_zero (shift_factors_ne hx hy hab).1 ht
  have hc : 1-U = (y-z)/(x-z) := by
    unfold U shiftRatio
    rw [one_sub_div ht]
    ring
  have hv : 1-U ≠ 0 := hc.symm ▸ div_ne_zero (shift_factors_ne hy hz hbc).1 ht
  have hden := mul_ne_zero hu hv
  have hnum : (A-B)-U*(A-C) = (x-z)^2*(U*(1-U)) := by
    rw [← shift_factors hx hy, ← shift_factors hx hz]
    unfold U shiftRatio
    field_simp
    ring
  have hbad : U ≠ (A-B)/(A-C) := by
    intro he
    apply mul_ne_zero (pow_ne_zero 2 ht) hden
    rw [← hnum]
    exact sub_eq_zero.mpr ((eq_div_iff hδ).mp he).symm
  have hs : recoverTSq A B C U = (x-z)^2 := (div_eq_iff hden).mpr hnum
  have hsne : recoverTSq A B C U ≠ 0 := by rw [hs]; exact pow_ne_zero 2 ht
  refine ⟨ht, hδ, hu, hc, hv, hbad, hs, hsne, ?_⟩
  have hsum : (x-z)^2 + (A-C) = 2*x*(x-z) := by linear_combination hz - hx
  rw [recoverD_compact hsne, hs, hsum, sub_eq_iff_eq_add,
    div_eq_iff (mul_ne_zero (by norm_num : (4 : F) ≠ 0) (pow_ne_zero 2 ht)), ← hx]
  ring

/-- Apply recovery directly to square roots of the entries and the three products. -/
theorem recovery_of_products [CharZero F] {n a b c d ra rb rc sa sb sc : F}
    (hn : n ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hra : ra^2 = a*d+n) (hrb : rb^2 = b*d+n) (hrc : rc^2 = c*d+n)
    (hsa : sa^2 = a) (hsb : sb^2 = b) (hsc : sc^2 = c) :
    Recovery (n/a) (n/b) (n/c) (ra/sa) (rb/sb) (rc/sc) d :=
  recovery (shift_ne hn ha hb hab) (shift_ne hn ha hc hac) (shift_ne hn hb hc hbc)
    (normalized_root ha hra hsa) (normalized_root hb hrb hsb) (normalized_root hc hrc hsc)

end Recovery

section Gap

variable {K : Type*} [CommRing K]

/-- The gap identity after clearing p, with X = sx - pζ. -/
theorem gap_identity {n p c d s x z : K}
    (hs : s^2 = p*c+n) (hx : x^2 = p*d+n) (hz : z^2 = c*d+n) :
    p*(2*z*(s*x-p*z)) = p*n*(c+d-p) + n^2 - (s*x-p*z)^2 := by
  linear_combination x^2 * hs + (p*c+n) * hx - p^2 * hz

/-- Subtraction of the two gap identities when the gap variables coincide. -/
theorem gap_coincidence [IsDomain K] {n a b c d X z : K} (hab : a ≠ b)
    (ha : a*(2*z*X) = a*n*(c+d-a) + n^2 - X^2)
    (hb : b*(2*z*X) = b*n*(c+d-b) + n^2 - X^2) :
    X^2 = n*(a*b+n) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
  linear_combination a * hb - b * ha

/-- The product of the two unnormalized regular extensions. -/
theorem extension_product {n b c d h y z : K}
    (hh : h^2 = b*c+n) (hy : y^2 = b*d+n) (hz : z^2 = c*d+n) :
    (n*(b+c+d)+2*b*c*d+2*h*y*z) * (n*(b+c+d)+2*b*c*d-2*h*y*z) =
      n^2*((d-b-c)^2-4*b*c-4*n) := by
  rw [← sq_sub_sq, mul_pow, mul_pow, mul_pow, hh, hy, hz]
  ring

/-- A second difference of squares used with a regular triple. -/
theorem regular_difference {n a b c x y h : K}
    (hx : x^2 = a*b+n) (hy : y^2 = a*c+n) (hh : h^2 = b*c+n) :
    (x*y)^2 - a^2*h^2 = n*(a*(b+c-a)+n) := by
  rw [mul_pow, hx, hy, hh]
  ring

end Gap

section GapField

variable {F : Type*} [Field F]

/-- Gap variables cannot coincide when n is a nonsquare in this field. -/
theorem gap_ne {n a b c d r s t x y z : F}
    (hns : ¬ ∃ u : F, u^2 = n) (ha : a ≠ 0) (hab : a ≠ b) (hcb : c ≠ b)
    (hr : r^2 = a*b+n) (hs : s^2 = a*c+n) (ht : t^2 = b*c+n)
    (hx : x^2 = a*d+n) (hy : y^2 = b*d+n) (hz : z^2 = c*d+n) :
    s*x-a*z ≠ t*y-b*z := by
  intro he
  have hn : n ≠ 0 := by
    intro hn
    exact hns ⟨0, by rw [hn]; ring⟩
  have hA := gap_identity hs hx hz
  have hB := gap_identity ht hy hz
  rw [← he] at hB
  have hX := gap_coincidence hab hA hB
  have hr0 : r = 0 := by
    by_contra hrne
    apply hns
    refine ⟨(s*x-a*z)/r, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hrne), hr, hX]
  have habn : a*b+n = 0 := by rw [← hr, hr0]; ring
  have hX0 : s*x-a*z = 0 := by
    by_contra hnz
    apply pow_ne_zero 2 hnz
    rw [hX, habn, mul_zero]
  rw [hX0] at hA
  have hsum : c+d-a-b = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero ha hn)
    rw [mul_zero]
    linear_combination -hA - n * habn
  have hsne : s ≠ 0 := by
    intro hs0
    rw [hs0] at hs
    apply mul_ne_zero ha (sub_ne_zero.mpr hcb)
    linear_combination -hs - habn
  apply hns
  refine ⟨a*y/s, ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hsne), mul_pow, hs, hy]
  linear_combination (a*d-n) * habn - a*n * hsum

/-- Product of the extensions normalized by n in the Pell reduction. -/
theorem normalized_extension_product {n a b c r s t : F}
    (hn : n ≠ 0) (hr : r^2 = a*b+n) (hs : s^2 = a*c+n) (ht : t^2 = b*c+n) :
    (a+b+c + 2*(a*b*c+r*s*t)/n) * (a+b+c + 2*(a*b*c-r*s*t)/n) =
      (c-a-b)^2 - 4*(a*b+n) := by
  have h := extension_product hr hs ht
  field_simp
  linear_combination h

end GapField

end D18

end

/-! ## Domain -/
section

/-! Cancellation in the coordinate ring follows from the positive definite norm. -/
namespace D18

theorem norm_eq_zero_iff (z : R) : norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold norm at h
    apply R.ext
    · simp only [R.zero_re]
      nlinarith [sq_nonneg z.im]
    · simp only [R.zero_im]
      nlinarith [sq_nonneg z.re]
  · rintro rfl
    rfl

instance : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have e := (norm_eq_zero_iff (x*y)).2 h
    rw [norm_mul, mul_eq_zero, norm_eq_zero_iff, norm_eq_zero_iff] at e
    exact e

instance : IsDomain R := NoZeroDivisors.to_isDomain R

end D18

end

/-! ## Search -/
section

/-!
# Certified search in a disk of bounded norm

The search tests a square by integer square roots and a final multiplication in
the ring. Each new member of a quadruple restricts the remaining list to common
neighbors. The parameter `N` bounds the norm of each member, so a disk of
radius `r` corresponds to `N = r^2`.
-/

namespace D18

/-- If `x = r*r` and `k = norm r`, the squared coordinates of `r` are
`(k + x.re)/2` and `(k - x.re)/4`. We try all signs. -/
def rootCandidates (x : R) (k : ℤ) : List R :=
  let u : ℤ := ((k + x.re) / 2).natAbs.sqrt
  let v : ℤ := ((k - x.re) / 4).natAbs.sqrt
  [⟨u, v⟩, ⟨u, -v⟩, ⟨-u, v⟩, ⟨-u, -v⟩]

theorem mem_rootCandidates (r : R) :
    r ∈ rootCandidates (r * r) (norm r) := by
  have hre : (norm r + (r * r).re) / 2 = r.re ^ 2 := by
    have e : norm r + (r * r).re = 2 * r.re ^ 2 := by
      simp only [norm, R.mul_re]
      ring
    rw [e]
    omega
  have him : (norm r - (r * r).re) / 4 = r.im ^ 2 := by
    have e : norm r - (r * r).re = 4 * r.im ^ 2 := by
      simp only [norm, R.mul_re]
      ring
    rw [e]
    omega
  simp only [rootCandidates, hre, him, Int.natAbs_pow, Nat.sqrt_eq']
  cases r
  simp only [List.mem_cons, List.not_mem_nil, or_false, R.mk.injEq]
  omega

/-- An executable square test, with a quick rejection for nonsquare norms. -/
def squareB (x : R) : Bool :=
  let m := norm x
  let k : ℤ := m.natAbs.sqrt
  decide (k * k = m) && (rootCandidates x k).any fun r => decide (r * r = x)

theorem squareB_iff (x : R) : squareB x = true ↔ Square x := by
  simp only [squareB, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, r, _, hr⟩
    exact ⟨r, hr⟩
  · rintro ⟨r, rfl⟩
    have hn : 0 ≤ norm r := by
      unfold norm
      linarith [sq_nonneg r.re, sq_nonneg r.im]
    rw [norm_mul, Int.natAbs_mul, Nat.sqrt_eq, Int.natAbs_of_nonneg hn]
    exact ⟨rfl, r, mem_rootCandidates r, rfl⟩

private def coords (q : ℕ) : List ℤ :=
  (List.range (2 * q + 1)).map fun i : ℕ => (i : ℤ) - q

private theorem mem_coords (x : ℤ) (q : ℕ) : x ∈ coords q ↔ x.natAbs ≤ q := by
  simp only [coords, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, he⟩
    omega
  · intro h
    exact ⟨(x + q).toNat, by omega, by omega⟩

private theorem coord_le {x : ℤ} {N : ℕ} (h : x ^ 2 ≤ N) : x.natAbs ≤ N.sqrt := by
  apply Nat.le_sqrt'.2
  exact_mod_cast (Int.natAbs_sq x).trans_le h

/-- All ring elements of norm at most `N`, including zero. -/
def disk (N : ℕ) : List R :=
  let xs := coords N.sqrt
  (xs.flatMap fun i => xs.map fun j => (⟨i, j⟩ : R)).filter fun x => decide (norm x ≤ N)

theorem mem_disk (x : R) (N : ℕ) : x ∈ disk N ↔ norm x ≤ N := by
  simp only [disk, List.mem_filter, List.mem_flatMap, List.mem_map, mem_coords,
    decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    refine ⟨⟨x.re, coord_le ?_, x.im, coord_le ?_, rfl⟩, h⟩ <;>
      unfold norm at h <;> linarith [sq_nonneg x.re, sq_nonneg x.im]

private def vertices (N : ℕ) : List R := (disk N).filter fun a => decide (a ≠ 0)

private theorem mem_vertices (a : R) (N : ℕ) :
    a ∈ vertices N ↔ norm a ≤ N ∧ a ≠ 0 := by
  simp [vertices, mem_disk]

private def edge (n a b : R) : Bool := decide (a ≠ b) && squareB (a * b + n)

private theorem edge_iff (n a b : R) :
    edge n a b = true ↔ a ≠ b ∧ Square (a * b + n) := by
  simp [edge, squareB_iff]

/-- Search for a quadruple in the norm disk by intersecting neighbor lists. -/
def search (n : R) (N : ℕ) : Bool :=
  let xs := vertices N
  xs.any fun a =>
    let ys := xs.filter (edge n a)
    ys.any fun b =>
      let zs := ys.filter (edge n b)
      zs.any fun c => zs.any (edge n c)

/-- Existence in the disk, with all four norm constraints explicit. -/
def BoundedQuad (n : R) (N : ℕ) : Prop :=
  ∃ a b c d : R, norm a ≤ N ∧ norm b ≤ N ∧ norm c ≤ N ∧ norm d ≤ N ∧ Quad n a b c d

theorem search_iff (n : R) (N : ℕ) : search n N = true ↔ BoundedQuad n N := by
  simp only [search, List.any_eq_true, List.mem_filter, mem_vertices, edge_iff]
  constructor
  · rintro ⟨a, ⟨ha, a0⟩, b, ⟨⟨hb, b0⟩, ab, sab⟩, c, ⟨⟨⟨hc, c0⟩, ac, sac⟩, bc, sbc⟩,
      d, ⟨⟨⟨hd, d0⟩, ad, sad⟩, bd, sbd⟩, cd, scd⟩
    exact ⟨a, b, c, d, ha, hb, hc, hd, ⟨a0, b0, c0, d0, ab, ac, ad, bc, bd, cd⟩,
      sab, sac, sad, sbc, sbd, scd⟩
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, ⟨a0, b0, c0, d0, ab, ac, ad, bc, bd, cd⟩,
      sab, sac, sad, sbc, sbd, scd⟩
    exact ⟨a, ⟨ha, a0⟩, b, ⟨⟨hb, b0⟩, ab, sab⟩, c, ⟨⟨⟨hc, c0⟩, ac, sac⟩, bc, sbc⟩,
      d, ⟨⟨⟨hd, d0⟩, ad, sad⟩, bd, sbd⟩, cd, scd⟩

theorem BoundedQuad.exists_quad {n : R} {N : ℕ} (h : BoundedQuad n N) :
    ∃ a b c d, Quad n a b c d := by
  obtain ⟨a, b, c, d, _, _, _, _, hq⟩ := h
  exact ⟨a, b, c, d, hq⟩

/-- Increasing the norm bound eventually detects every existing quadruple. -/
theorem exists_quad_iff_exists_search (n : R) :
    (∃ a b c d, Quad n a b c d) ↔ ∃ N, search n N = true := by
  constructor
  · rintro ⟨a, b, c, d, hq⟩
    refine ⟨(norm a).natAbs + (norm b).natAbs + (norm c).natAbs + (norm d).natAbs,
      (search_iff _ _).2 ⟨a, b, c, d, ?_, ?_, ?_, ?_, hq⟩⟩ <;> omega
  · rintro ⟨N, hN⟩
    exact ((search_iff n N).1 hN).exists_quad

/-- A bound for *some* witness whenever one exists suffices for a decision. -/
theorem search_iff_of_bound (n : R) (N : ℕ)
    (bound : (∃ a b c d, Quad n a b c d) → BoundedQuad n N) :
    search n N = true ↔ ∃ a b c d, Quad n a b c d :=
  (search_iff n N).trans ⟨BoundedQuad.exists_quad, bound⟩

end D18

end

/-! ## Divisors -/
section

/-!
# The three-root divisor parametrization

For a fixed parameter `z`, the input roots `x,y,t` are the roots on the
edges incident to the member `a`. All tests below use ring equations,
divisibility and inequalities. No bound on these three roots is assumed.
-/

namespace D18

/-- The factorization target associated to an input pair. -/
def pairK (a x y : R) : R :=
  (a*a - (x+y)^2) * (a*a - (x-y)^2)

/-- Membership of `z` in the set associated to the pair `x,y`.
When the factorization target is zero the set is the whole ring. -/
def PairTest (z a x y : R) : Prop :=
  pairK a x y = 0 ∨
    ∃ u v : R, u*v = pairK a x y ∧ 4*a ∣ u-v ∧
      u+v + 2*(x*x+y*y-a*a) = 4*z

theorem pairK_eq {z a x y b c : R} (hx : x*x = a*b+z) (hy : y*y = a*c+z) :
    pairK a x y = (2*z+a*a-x*x-y*y)^2 - 4*a*a*(b*c+z) := by
  calc
    _ = (2*z+a*a-x*x-y*y)^2 - 4*((x*x-z)*(y*y-z)+a*a*z) := by
      unfold pairK
      ring
    _ = _ := by rw [hx, hy]; ring

/-- A vanishing target specifies the two possible squares of the second root. -/
theorem pairK_zero_iff (a x y : R) :
    pairK a x y = 0 ↔ y*y = (x+a)^2 ∨ y*y = (x-a)^2 := by
  have e : pairK a x y = (y*y-(x+a)^2)*(y*y-(x-a)^2) := by
    unfold pairK
    ring
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- At a vanishing target the missing root can be taken as `b+x` or `b-x`. -/
theorem square_of_pairK_zero {z a x y b c : R} (ha : a ≠ 0)
    (hx : x*x = a*b+z) (hy : y*y = a*c+z) (hk : pairK a x y = 0) :
    Square (b*c+z) := by
  rcases (pairK_zero_iff a x y).1 hk with h | h
  · have hc : c = b+a+2*x := by
      apply mul_left_cancel₀ ha
      linear_combination hx - hy + h
    exact ⟨b+x, by rw [hc]; linear_combination hx⟩
  · have hc : c = b+a-2*x := by
      apply mul_left_cancel₀ ha
      linear_combination hx - hy + h
    exact ⟨b-x, by rw [hc]; linear_combination hx⟩

/-- Each pair test is necessary and sufficient for its missing square. -/
theorem pairTest_iff {z a x y b c : R} (ha : a ≠ 0)
    (hx : x*x = a*b+z) (hy : y*y = a*c+z) :
    PairTest z a x y ↔ Square (b*c+z) := by
  let L := 2*z+a*a-x*x-y*y
  constructor
  · rintro (hk | ⟨u, v, huv, ⟨h, hd⟩, hs⟩)
    · exact square_of_pairK_zero ha hx hy hk
    · have hsum : u+v = 2*L := by
        unfold L
        linear_combination hs
      have e : (4*a*h)^2 = (2*L)^2 - 4*pairK a x y := by
        calc
          _ = (u-v)^2 := by rw [hd]
          _ = (u+v)^2 - 4*(u*v) := by ring
          _ = _ := by rw [hsum, huv]
      rw [pairK_eq hx hy] at e
      refine ⟨h, mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (show (4 : R) ≠ 0 by decide) ha)) ?_⟩
      unfold L at e
      linear_combination e
  · rintro ⟨h, hh⟩
    right
    refine ⟨L+2*a*h, L-2*a*h, ?_, ⟨h, by ring⟩, ?_⟩
    · rw [pairK_eq hx hy, ← hh]
      unfold L
      ring
    · unfold L
      ring

/-- Three distinct input squares ensure a nonzero factorization target. -/
theorem one_pairK_ne_zero {a x y t : R} (hxy : x*x ≠ y*y)
    (hxt : x*x ≠ t*t) (hyt : y*y ≠ t*t) :
    pairK a x y ≠ 0 ∨ pairK a x t ≠ 0 ∨ pairK a y t ≠ 0 := by
  by_cases hy : pairK a x y = 0
  · by_cases ht : pairK a x t = 0
    · right
      right
      have e : pairK a y t = -3*(x*x-y*y)*(x*x-t*t) := by
        have hK : pairK a y t = (a*a-y*y-t*t)^2 - 4*(y*y)*(t*t) := by
          unfold pairK
          ring
        rw [hK]
        rcases (pairK_zero_iff a x y).1 hy with hy | hy <;>
          rcases (pairK_zero_iff a x t).1 ht with ht | ht
        · exact (hyt (hy.trans ht.symm)).elim
        · rw [hy, ht]; ring
        · rw [hy, ht]; ring
        · exact (hyt (hy.trans ht.symm)).elim
      rw [e]
      exact mul_ne_zero (mul_ne_zero (by decide) (sub_ne_zero.mpr hxy)) (sub_ne_zero.mpr hxt)
    · exact Or.inr (Or.inl ht)
  · exact Or.inl hy

/-- The quotient `(x*x-z)/a` exists in the ring and differs from zero and `a`. -/
def RootTest (z a x : R) : Prop :=
  a ∣ x*x-z ∧ x*x ≠ z ∧ x*x ≠ a*a+z

theorem rootTest_iff {z a x : R} (ha : a ≠ 0) :
    RootTest z a x ↔ ∃ b : R, b ≠ 0 ∧ a ≠ b ∧ x*x = a*b+z := by
  constructor
  · rintro ⟨⟨b, hb⟩, h0, h1⟩
    have e : x*x = a*b+z := by linear_combination hb
    refine ⟨b, ?_, ?_, e⟩
    · rintro rfl
      exact h0 (by simpa using e)
    · rintro rfl
      exact h1 e
  · rintro ⟨b, hb, hab, e⟩
    refine ⟨⟨b, by linear_combination e⟩, ?_, ?_⟩
    · intro he
      exact mul_ne_zero ha hb (by linear_combination he - e)
    · intro he
      exact hab (mul_left_cancel₀ ha (by linear_combination e - he))

private theorem roots_ne_iff {z a x y b c : R} (ha : a ≠ 0)
    (hx : x*x = a*b+z) (hy : y*y = a*c+z) :
    x*x ≠ y*y ↔ b ≠ c := by
  constructor
  · rintro h rfl
    exact h (hx.trans hy.symm)
  · intro h e
    exact h (mul_left_cancel₀ ha (by linear_combination e - hx + hy))

/-- Divisor tests on three roots. The common-divisor condition follows
from the three root tests, as shown in `DivisorData.common`. -/
def DivisorData (z a x y t : R) : Prop :=
  a ≠ 0 ∧ x*x ≠ y*y ∧ x*x ≠ t*t ∧ y*y ≠ t*t ∧
  RootTest z a x ∧ RootTest z a y ∧ RootTest z a t ∧
  PairTest z a x y ∧ PairTest z a x t ∧ PairTest z a y t

theorem DivisorData.common {z a x y t : R} (h : DivisorData z a x y t) :
    a ∣ x*x-y*y ∧ a ∣ x*x-t*t := by
  obtain ⟨_, _, _, _, ⟨⟨b, hb⟩, _⟩, ⟨⟨c, hc⟩, _⟩, ⟨⟨d, hd⟩, _⟩, _⟩ := h
  exact ⟨⟨b-c, by linear_combination hb - hc⟩, ⟨b-d, by linear_combination hb - hd⟩⟩

/-- Exact characterization with the pivot `a` and all three roots fixed. -/
theorem divisorData_iff (z a x y t : R) :
    DivisorData z a x y t ↔
      ∃ b c d, Quad z a b c d ∧ x*x = a*b+z ∧ y*y = a*c+z ∧ t*t = a*d+z := by
  constructor
  · rintro ⟨ha, hxy, hxt, hyt, rx, ry, rt, pxy, pxt, pyt⟩
    obtain ⟨b, hb, hab, hx⟩ := (rootTest_iff ha).1 rx
    obtain ⟨c, hc, hac, hy⟩ := (rootTest_iff ha).1 ry
    obtain ⟨d, hd, had, ht⟩ := (rootTest_iff ha).1 rt
    have hv : Valid a b c d :=
      ⟨ha, hb, hc, hd, hab, hac, had, (roots_ne_iff ha hx hy).1 hxy,
        (roots_ne_iff ha hx ht).1 hxt, (roots_ne_iff ha hy ht).1 hyt⟩
    exact ⟨b, c, d, ⟨hv, ⟨x, hx⟩, ⟨y, hy⟩, ⟨t, ht⟩, (pairTest_iff ha hx hy).1 pxy,
      (pairTest_iff ha hx ht).1 pxt, (pairTest_iff ha hy ht).1 pyt⟩, hx, hy, ht⟩
  · rintro ⟨b, c, d, ⟨⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩, _, _, _, bc, bd, cd⟩,
      hx, hy, ht⟩
    exact ⟨ha, (roots_ne_iff ha hx hy).2 hbc, (roots_ne_iff ha hx ht).2 hbd,
      (roots_ne_iff ha hy ht).2 hcd, (rootTest_iff ha).2 ⟨b, hb, hab, hx⟩,
      (rootTest_iff ha).2 ⟨c, hc, hac, hy⟩, (rootTest_iff ha).2 ⟨d, hd, had, ht⟩,
      (pairTest_iff ha hx hy).2 bc, (pairTest_iff ha hx ht).2 bd, (pairTest_iff ha hy ht).2 cd⟩

/-- Existence for a prescribed parameter in terms of three roots and a common divisor. -/
theorem exists_quad_iff_divisorData (z : R) :
    (∃ a b c d, Quad z a b c d) ↔ ∃ x y t a, DivisorData z a x y t := by
  constructor
  · rintro ⟨a, b, c, d, hq⟩
    obtain ⟨x, hx⟩ := hq.2.1
    obtain ⟨y, hy⟩ := hq.2.2.1
    obtain ⟨t, ht⟩ := hq.2.2.2.1
    exact ⟨x, y, t, a, (divisorData_iff ..).2 ⟨b, c, d, hq, hx, hy, ht⟩⟩
  · rintro ⟨x, y, t, a, h⟩
    obtain ⟨b, c, d, hq, _⟩ := (divisorData_iff ..).1 h
    exact ⟨a, b, c, d, hq⟩

/-! ## Finite lists for fixed roots -/

/-- Multiply by the conjugate, then divide the integer coordinates by the norm.
This gives an exact quotient whenever the denominator is a nonzero divisor
of the numerator. -/
def ringQuotient (m a : R) : R :=
  ⟨(m.re*a.re + 2*m.im*a.im) / norm a, (m.im*a.re - m.re*a.im) / norm a⟩

theorem ringQuotient_mul {a : R} (ha : a ≠ 0) (b : R) :
    ringQuotient (a*b) a = b := by
  have hn := (norm_eq_zero_iff a).not.mpr ha
  have re : (a*b).re*a.re + 2*(a*b).im*a.im = b.re * norm a := by
    simp only [norm, R.mul_re, R.mul_im]
    ring
  have im : (a*b).im*a.re - (a*b).re*a.im = b.im * norm a := by
    simp only [norm, R.mul_re, R.mul_im]
    ring
  apply R.ext <;> simp only [ringQuotient, re, im, Int.mul_ediv_cancel _ hn]

theorem dvd_iff_ringQuotient (a m : R) : a ∣ m ↔ m = a * ringQuotient m a := by
  constructor
  · rintro ⟨b, rfl⟩
    by_cases ha : a = 0
    · simp [ha]
    · rw [ringQuotient_mul ha]
  · exact fun h => ⟨_, h⟩

local instance (a m : R) : Decidable (a ∣ m) :=
  decidable_of_iff _ (dvd_iff_ringQuotient a m).symm

/-- All signed divisors of a nonzero element. Only the smaller factor needs
to be sought in a disk of norm at most `sqrt (norm m)`. Include its partner
by exact division. The empty list is returned at zero. -/
def divisorList (m : R) : List R :=
  if m = 0 then [] else
    let small := (disk (norm m).natAbs.sqrt).filter fun a => decide (a ∣ m)
    small ++ small.map (ringQuotient m)

theorem mem_divisorList {m a : R} (hm : m ≠ 0) : a ∈ divisorList m ↔ a ∣ m := by
  simp only [divisorList, if_neg hm, List.mem_append, List.mem_map, List.mem_filter,
    mem_disk, decide_eq_true_eq]
  constructor
  · rintro (⟨_, h⟩ | ⟨b, ⟨_, hb⟩, rfl⟩)
    · exact h
    · exact ⟨b, ((dvd_iff_ringQuotient ..).1 hb).trans (mul_comm ..)⟩
  · rintro ⟨b, rfl⟩
    rw [norm_mul, Int.natAbs_mul]
    rcases le_total (norm a).natAbs (norm b).natAbs with h | h
    · have h' := Nat.le_sqrt.2 (Nat.mul_le_mul_left _ h)
      exact Or.inl ⟨by omega, b, rfl⟩
    · have hb : b ≠ 0 := by
        intro h
        exact hm (by rw [h, mul_zero])
      have h' := Nat.le_sqrt.2 (Nat.mul_le_mul_right _ h)
      exact Or.inr ⟨b, ⟨by omega, a, mul_comm ..⟩, by rw [mul_comm a b, ringQuotient_mul hb]⟩

/-- The finite list associated to a pair with nonzero target. The unrestricted
zero case is handled separately by `pairTest_iff_mem`. -/
def pairOutputs (a x y : R) : List R :=
  let k := pairK a x y
  let s := 2*(x*x+y*y-a*a)
  let us := (divisorList k).filter fun u =>
    let v := ringQuotient k u
    decide (4*a ∣ u-v ∧ (4 : R) ∣ u+v+s)
  us.map fun u => ringQuotient (u+ringQuotient k u+s) 4

theorem pairTest_iff_mem (z a x y : R) :
    PairTest z a x y ↔ pairK a x y = 0 ∨ z ∈ pairOutputs a x y := by
  by_cases hk : pairK a x y = 0
  · simp [PairTest, hk]
  · simp only [PairTest, hk, false_or, pairOutputs, List.mem_map, List.mem_filter,
      decide_eq_true_eq, mem_divisorList hk]
    constructor
    · rintro ⟨u, v, huv, hd, hs⟩
      have hu : u ≠ 0 := by
        intro h
        exact hk (by rw [← huv, h, zero_mul])
      have q : ringQuotient (pairK a x y) u = v := by
        rw [← huv, ringQuotient_mul hu]
      refine ⟨u, ⟨⟨v, huv.symm⟩, ?_⟩, ?_⟩
      · rw [q]
        exact ⟨hd, z, hs⟩
      · rw [q, hs, ringQuotient_mul (by decide)]
    · rintro ⟨u, ⟨hu, hd, h4⟩, hs⟩
      refine ⟨u, _, ((dvd_iff_ringQuotient ..).1 hu).symm, hd, ?_⟩
      rw [← hs]
      exact (dvd_iff_ringQuotient ..).1 h4

local instance (z a x : R) : Decidable (RootTest z a x) := by
  unfold RootTest
  infer_instance

/-- Generate the parameters for one fixed pivot and three fixed roots. At
least one of the three target lists is used whenever the squares are distinct. -/
def pivotOutputs (a x y t : R) : List R :=
  let A := pairOutputs a x y
  let B := pairOutputs a x t
  let C := pairOutputs a y t
  let candidates := if pairK a x y ≠ 0 then A else if pairK a x t ≠ 0 then B else C
  candidates.filter fun z =>
    decide (a ≠ 0 ∧ x*x ≠ y*y ∧ x*x ≠ t*t ∧ y*y ≠ t*t ∧
      RootTest z a x ∧ RootTest z a y ∧ RootTest z a t ∧
      (pairK a x y = 0 ∨ z ∈ A) ∧ (pairK a x t = 0 ∨ z ∈ B) ∧ (pairK a y t = 0 ∨ z ∈ C))

theorem mem_pivotOutputs (z a x y t : R) :
    z ∈ pivotOutputs a x y t ↔ DivisorData z a x y t := by
  simp only [pivotOutputs, List.mem_filter, decide_eq_true_eq, ← pairTest_iff_mem, DivisorData]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨_, hxy, hxt, hyt, _, _, _, hA, hB, hC⟩ := h
    split
    · rename_i h
      exact ((pairTest_iff_mem ..).1 hA).resolve_left h
    · rename_i hx
      split
      · rename_i h
        exact ((pairTest_iff_mem ..).1 hB).resolve_left h
      · rename_i ht
        have h := ((one_pairK_ne_zero (a := a) hxy hxt hyt).resolve_left hx).resolve_left ht
        exact ((pairTest_iff_mem ..).1 hC).resolve_left h

/-- Finite output list for three roots. Different choices of factors may
give duplicate parameters. -/
def generate (x y t : R) : List R :=
  let common := (divisorList (x*x-y*y)).filter fun a => decide (a ∣ x*x-t*t)
  common.flatMap fun a => pivotOutputs a x y t

theorem mem_generate (z x y t : R) :
    z ∈ generate x y t ↔ ∃ a, DivisorData z a x y t := by
  simp only [generate, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, mem_pivotOutputs]
  constructor
  · rintro ⟨a, _, h⟩
    exact ⟨a, h⟩
  · rintro ⟨a, h⟩
    exact ⟨a, ⟨(mem_divisorList (sub_ne_zero.mpr h.2.1)).2 h.common.1, h.common.2⟩, h⟩

/-- The unbounded quantifiers in this parametrization range only over the
three input roots. For each fixed triple, membership is a finite list test. -/
theorem exists_quad_iff_generate (z : R) :
    (∃ a b c d, Quad z a b c d) ↔ ∃ x y t, z ∈ generate x y t := by
  simp only [mem_generate, exists_quad_iff_divisorData]

end D18

end

/-! ## Candidates -/
section

/-! # Exact finite solution lists for the possible collisions
in the two-regular-triples construction. -/
namespace D18

-- A fixed number of bisections gives a cheap kernel computation on
-- the table. The two comparisons certify the result. For larger inputs
-- use Nat.sqrt if the trial value fails either test.
private def trial (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let t := trial n k
    let x := t + 2^(15-k)
    if x*x ≤ n then x else t

private def quickRoot (n : ℕ) : ℕ :=
  let t := trial n 16
  if t*t ≤ n ∧ n < (t+1)*(t+1) then t else n.sqrt

private theorem quickRoot_eq (n : ℕ) : quickRoot n = n.sqrt := by
  unfold quickRoot
  dsimp only
  split
  · rename_i h
    exact le_antisymm (Nat.le_sqrt.mpr h.1) (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h.2))
  · rfl

private def allRoots (w : R) :=
  let k : ℤ := quickRoot (norm w).natAbs
  if k*k = norm w then
    let u : ℤ := quickRoot ((k + w.re) / 2).natAbs
    let v : ℤ := quickRoot ((k - w.re) / 4).natAbs
    ([⟨u, v⟩, ⟨u, -v⟩, ⟨-u, v⟩, ⟨-u, -v⟩] : List R).filter fun r => decide (r*r = w)
  else []

private theorem allRoots_mem {r w : R} (e : r*r = w) : r ∈ allRoots w := by
  subst w
  have hn : 0 ≤ norm r := by
    unfold norm
    linarith [sq_nonneg r.re, sq_nonneg r.im]
  have he : (↑(quickRoot (norm (r*r)).natAbs) : ℤ) = norm r := by
    rw [quickRoot_eq, norm_mul, Int.natAbs_mul, Nat.sqrt_eq, Int.natAbs_of_nonneg hn]
  unfold allRoots
  rw [he]
  dsimp only
  rw [if_pos (norm_mul r r).symm]
  simp only [quickRoot_eq, List.mem_filter, decide_eq_true_eq]
  exact ⟨mem_rootCandidates r, True.intro⟩

private def solveLinear (u v : R) : List R :=
  let q := ringQuotient v u
  if u*q = v then [q] else []

private theorem solveLinear_mem {u v n : R} (hu : u ≠ 0) (e : u*n = v) :
    n ∈ solveLinear u v := by
  subst v
  simp [solveLinear, ringQuotient_mul hu]

def collisions (p a : R) : List R :=
  solveLinear 3 (-(p*p)) ++
  (allRoots (4*p*p*(4*p*p+9*a*a))).flatMap (fun t => solveLinear 9 (t+5*p*p)) ++
  [a,-a].flatMap (fun e =>
    [p*p-2*p*e] ++ solveLinear 3 (3*p*p-2*p*e) ++
      solveLinear 9 (p*p-2*p*e) ++ solveLinear 9 (p*p-6*p*e))

theorem mem_collisions {p a n : R}
    (h : p*p+3*n = 0 ∨ (9*n-5*p*p)*(9*n-5*p*p) = 4*p*p*(4*p*p+9*a*a) ∨
      ∃ e : R, (e=a ∨ e= -a) ∧ (p*p-n=2*p*e ∨ 3*(p*p-n)=2*p*e ∨
        p*p-9*n=2*p*e ∨ p*p-9*n=6*p*e)) :
    n ∈ collisions p a := by
  simp only [collisions, List.mem_append, List.mem_flatMap]
  rcases h with h | h | ⟨e,he,eq⟩
  · exact .inl (.inl (solveLinear_mem (by decide : (3:R) ≠ 0) (by linear_combination h)))
  · exact .inl (.inr ⟨_,allRoots_mem h,
      solveLinear_mem (by decide : (9:R) ≠ 0) (by ring)⟩)
  · refine .inr ⟨e, by simpa using he, ?_⟩
    rcases eq with h | h | h | h
    · left; left; left
      apply List.mem_singleton.mpr
      linear_combination -h
    · left; left; right
      exact solveLinear_mem (by decide : (3:R) ≠ 0) (by linear_combination -h)
    · left; right
      exact solveLinear_mem (by decide : (9:R) ≠ 0) (by linear_combination -h)
    · right
      exact solveLinear_mem (by decide : (9:R) ≠ 0) (by linear_combination -h)

end D18

end

/-! ## Squares -/
section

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

end

/-! ## Fallback -/
section

/-!
# Certified witnesses at the exceptional values of the fixed table

Each leaf records (n,a,b,r,h) in real and √(-2) coordinates. The two
regular triples determine c and d. The check at each leaf proves the
two remaining square equations and all distinctness and nonzero tests.
The lookup only selects an already certified parameter. Its result is
compared with the input so that no completeness assumption is needed.
-/

namespace D18

private structure Entry where
  n : R
  sound : ∃ a b c d, Quad n a b c d

private def verified (n a b r h : R)
    (ok : r*r = a*b+n ∧ h*h = a*(a+4*b+4*r)+n ∧ Valid a b (a+b+2*r) (a+4*b+4*r) := by
      unfold Valid
      decide +kernel) : Entry := by
  refine ⟨n, ?_⟩
  obtain ⟨hr, hh, hv⟩ := ok
  refine ⟨a, b, a+b+2*r, a+4*b+4*r, hv, ⟨r, hr⟩, ⟨a+r, ?_⟩,
    ⟨h, hh⟩, ⟨b+r, ?_⟩, ⟨2*b+r, ?_⟩, ⟨a+2*b+3*r, ?_⟩⟩
  all_goals linear_combination hr

-- The witnesses come from the 11 × 9 table and the seven supplemental
-- choices with their conjugates. Branch first on the imaginary coordinate,
-- then on the real coordinate to keep kernel evaluation logarithmic.

private def neg24 (u : ℤ) : Entry :=
  if u < 12 then
    verified ⟨-18,-24⟩ ⟨4,0⟩ ⟨80,-64⟩ ⟨-20,7⟩ ⟨36,-13⟩
  else
    if u < 36 then
      verified ⟨12,-24⟩ ⟨2,0⟩ ⟨-79,-24⟩ ⟨4,-9⟩ ⟨-8,18⟩
    else
      verified ⟨36,-24⟩ ⟨0,2⟩ ⟨-128,10⟩ ⟨14,-10⟩ ⟨-26,18⟩

private def neg20 (_u : ℤ) : Entry :=
  verified ⟨-4,-20⟩ ⟨-2,1⟩ ⟨48,14⟩ ⟨0,-8⟩ ⟨4,15⟩

private def neg16 (u : ℤ) : Entry :=
  if u < -8 then
    verified ⟨-20,-16⟩ ⟨2,0⟩ ⟨6,56⟩ ⟨-8,-6⟩ ⟨16,12⟩
  else
    if u < 4 then
      verified ⟨-8,-16⟩ ⟨1,0⟩ ⟨-55,52⟩ ⟨-3,-6⟩ ⟨7,12⟩
    else
      verified ⟨4,-16⟩ ⟨4,0⟩ ⟨-19,4⟩ ⟨0,-6⟩ ⟨-2,12⟩

private def neg12 (u : ℤ) : Entry :=
  if u < 12 then
    if u < -6 then
      if u < -18 then
        verified ⟨-30,-12⟩ ⟨4,0⟩ ⟨-16,10⟩ ⟨2,7⟩ ⟨-10,-13⟩
      else
        if u < -12 then
          verified ⟨-18,-12⟩ ⟨2,0⟩ ⟨10,-64⟩ ⟨-10,7⟩ ⟨18,-13⟩
        else
          verified ⟨-12,-12⟩ ⟨0,1⟩ ⟨52,11⟩ ⟨-4,-5⟩ ⟨10,9⟩
    else
      if u < 0 then
        verified ⟨-6,-12⟩ ⟨0,2⟩ ⟨18,-1⟩ ⟨-4,-3⟩ ⟨10,5⟩
      else
        if u < 6 then
          verified ⟨0,-12⟩ ⟨1,0⟩ ⟨7,18⟩ ⟨-3,-1⟩ ⟨7,4⟩
        else
          verified ⟨6,-12⟩ ⟨2,0⟩ ⟨43,26⟩ ⟨-10,-2⟩ ⟨18,5⟩
  else
    if u < 36 then
      if u < 18 then
        verified ⟨12,-12⟩ ⟨-2,1⟩ ⟨14,1⟩ ⟨0,-3⟩ ⟨4,7⟩
      else
        if u < 24 then
          verified ⟨18,-12⟩ ⟨4,0⟩ ⟨-17,3⟩ ⟨0,-5⟩ ⟨-2,11⟩
        else
          verified ⟨24,-12⟩ ⟨1,0⟩ ⟨-56,12⟩ ⟨0,-4⟩ ⟨1,10⟩
    else
      if u < 48 then
        verified ⟨36,-12⟩ ⟨0,1⟩ ⟨-128,-55⟩ ⟨14,-5⟩ ⟨-26,9⟩
      else
        if u < 60 then
          verified ⟨48,-12⟩ ⟨1,0⟩ ⟨-137,-30⟩ ⟨3,-7⟩ ⟨-5,16⟩
        else
          verified ⟨60,-12⟩ ⟨-2,1⟩ ⟨30,63⟩ ⟨6,-9⟩ ⟨-8,19⟩

private def neg10 (u : ℤ) : Entry :=
  if u < 7 then
    verified ⟨2,-10⟩ ⟨1,-1⟩ ⟨14,24⟩ ⟨-8,0⟩ ⟨15,2⟩
  else
    verified ⟨7,-10⟩ ⟨0,2⟩ ⟨20,12⟩ ⟨-3,-5⟩ ⟨7,9⟩

private def neg8 (u : ℤ) : Entry :=
  if u < -1 then
    if u < -16 then
      if u < -18 then
        verified ⟨-20,-8⟩ ⟨2,0⟩ ⟨33,28⟩ ⟨-8,-3⟩ ⟨16,6⟩
      else
        verified ⟨-18,-8⟩ ⟨4,0⟩ ⟨-4,-26⟩ ⟨-8,7⟩ ⟨12,-13⟩
    else
      if u < -8 then
        verified ⟨-16,-8⟩ ⟨1,0⟩ ⟨34,44⟩ ⟨-6,-3⟩ ⟨13,6⟩
      else
        if u < -2 then
          verified ⟨-8,-8⟩ ⟨1,0⟩ ⟨-1,26⟩ ⟨-3,-3⟩ ⟨7,6⟩
        else
          verified ⟨-2,-8⟩ ⟨0,1⟩ ⟨16,1⟩ ⟨-2,-2⟩ ⟨6,4⟩
  else
    if u < 8 then
      if u < 0 then
        verified ⟨-1,-8⟩ ⟨1,0⟩ ⟨-70,20⟩ ⟨-1,-6⟩ ⟨2,12⟩
      else
        if u < 4 then
          verified ⟨0,-8⟩ ⟨1,0⟩ ⟨-18,8⟩ ⟨0,-3⟩ ⟨1,6⟩
        else
          verified ⟨4,-8⟩ ⟨2,0⟩ ⟨-1,6⟩ ⟨-2,-1⟩ ⟨4,4⟩
    else
      if u < 10 then
        verified ⟨8,-8⟩ ⟨1,0⟩ ⟨-17,-10⟩ ⟨3,-3⟩ ⟨-5,6⟩
      else
        if u < 36 then
          verified ⟨10,-8⟩ ⟨0,1⟩ ⟨56,3⟩ ⟨-6,-4⟩ ⟨12,8⟩
        else
          verified ⟨36,-8⟩ ⟨0,2⟩ ⟨-52,-32⟩ ⟨14,-4⟩ ⟨-26,6⟩

private def neg6 (u : ℤ) : Entry :=
  if u < -6 then
    if u < -18 then
      verified ⟨-30,-6⟩ ⟨1,1⟩ ⟨39,17⟩ ⟨5,5⟩ ⟨-13,-10⟩
    else
      if u < -9 then
        verified ⟨-18,-6⟩ ⟨1,0⟩ ⟨-55,-64⟩ ⟨-5,7⟩ ⟨9,-13⟩
      else
        verified ⟨-9,-6⟩ ⟨0,-4⟩ ⟨0,-1⟩ ⟨-1,3⟩ ⟨5,1⟩
  else
    if u < 3 then
      if u < -3 then
        verified ⟨-6,-6⟩ ⟨1,-1⟩ ⟨1,7⟩ ⟨-3,0⟩ ⟨7,2⟩
      else
        verified ⟨-3,-6⟩ ⟨1,1⟩ ⟨15,-1⟩ ⟨-4,-1⟩ ⟨8,2⟩
    else
      if u < 6 then
        verified ⟨3,-6⟩ ⟨2,0⟩ ⟨-1,9⟩ ⟨-3,-2⟩ ⟨5,5⟩
      else
        verified ⟨6,-6⟩ ⟨1,0⟩ ⟨11,26⟩ ⟨-5,-2⟩ ⟨9,5⟩

private def neg4 (u : ℤ) : Entry :=
  if u < 1 then
    if u < -6 then
      if u < -14 then
        if u < -20 then
          verified ⟨-22,-4⟩ ⟨2,1⟩ ⟨-50,-5⟩ ⟨-4,8⟩ ⟨6,-16⟩
        else
          if u < -18 then
            verified ⟨-20,-4⟩ ⟨2,1⟩ ⟨10,-1⟩ ⟨-2,-1⟩ ⟨8,1⟩
          else
            verified ⟨-18,-4⟩ ⟨2,0⟩ ⟨-32,-26⟩ ⟨-4,7⟩ ⟨6,-13⟩
      else
        if u < -10 then
          verified ⟨-14,-4⟩ ⟨4,0⟩ ⟨-1,1⟩ ⟨0,3⟩ ⟨-6,-5⟩
        else
          if u < -8 then
            verified ⟨-10,-4⟩ ⟨2,0⟩ ⟨-3,-14⟩ ⟨-4,4⟩ ⟨6,-7⟩
          else
            verified ⟨-8,-4⟩ ⟨1,0⟩ ⟨10,0⟩ ⟨-2,1⟩ ⟨5,0⟩
    else
      if u < -2 then
        if u < -5 then
          verified ⟨-6,-4⟩ ⟨0,2⟩ ⟨2,-1⟩ ⟨0,1⟩ ⟨-2,-3⟩
        else
          if u < -4 then
            verified ⟨-5,-4⟩ ⟨1,0⟩ ⟨3,28⟩ ⟨-4,-3⟩ ⟨8,6⟩
          else
            verified ⟨-4,-4⟩ ⟨-2,1⟩ ⟨0,-2⟩ ⟨0,0⟩ ⟨4,1⟩
      else
        if u < -1 then
          verified ⟨-2,-4⟩ ⟨2,-2⟩ ⟨1,-1⟩ ⟨-2,2⟩ ⟨2,1⟩
        else
          if u < 0 then
            verified ⟨-1,-4⟩ ⟨1,0⟩ ⟨-16,10⟩ ⟨-1,-3⟩ ⟨2,6⟩
          else
            verified ⟨0,-4⟩ ⟨1,0⟩ ⟨1,4⟩ ⟨-1,0⟩ ⟨3,2⟩
  else
    if u < 12 then
      if u < 7 then
        if u < 4 then
          verified ⟨1,-4⟩ ⟨1,0⟩ ⟨1,8⟩ ⟨-2,-1⟩ ⟨4,3⟩
        else
          if u < 6 then
            verified ⟨4,-4⟩ ⟨0,1⟩ ⟨4,3⟩ ⟨0,-1⟩ ⟨2,3⟩
          else
            verified ⟨6,-4⟩ ⟨2,0⟩ ⟨1,10⟩ ⟨-4,-2⟩ ⟨6,5⟩
      else
        if u < 8 then
          verified ⟨7,-4⟩ ⟨1,0⟩ ⟨0,-26⟩ ⟨5,-3⟩ ⟨-10,6⟩
        else
          if u < 10 then
            verified ⟨8,-4⟩ ⟨1,0⟩ ⟨-10,4⟩ ⟨0,-1⟩ ⟨1,4⟩
          else
            verified ⟨10,-4⟩ ⟨0,2⟩ ⟨6,-1⟩ ⟨-4,-1⟩ ⟨6,1⟩
    else
      if u < 32 then
        if u < 14 then
          verified ⟨12,-4⟩ ⟨-2,1⟩ ⟨4,4⟩ ⟨2,-2⟩ ⟨0,5⟩
        else
          if u < 28 then
            verified ⟨14,-4⟩ ⟨2,0⟩ ⟨-24,22⟩ ⟨-4,-5⟩ ⟨6,11⟩
          else
            verified ⟨28,-4⟩ ⟨2,1⟩ ⟨0,10⟩ ⟨4,2⟩ ⟨-8,-7⟩
      else
        if u < 40 then
          if u < 36 then
            verified ⟨32,-4⟩ ⟨1,-1⟩ ⟨50,30⟩ ⟨12,-1⟩ ⟨-23,3⟩
          else
            verified ⟨36,-4⟩ ⟨0,1⟩ ⟨-52,-76⟩ ⟨14,-2⟩ ⟨-26,3⟩
        else
          if u < 44 then
            verified ⟨40,-4⟩ ⟨1,0⟩ ⟨-74,-36⟩ ⟨4,-5⟩ ⟨-7,12⟩
          else
            verified ⟨44,-4⟩ ⟨2,1⟩ ⟨48,-54⟩ ⟨16,-2⟩ ⟨-32,3⟩

private def neg2 (u : ℤ) : Entry :=
  if u < -3 then
    if u < -7 then
      if u < -18 then
        verified ⟨-22,-2⟩ ⟨1,1⟩ ⟨-54,24⟩ ⟨-2,8⟩ ⟨3,-16⟩
      else
        if u < -14 then
          verified ⟨-18,-2⟩ ⟨1,0⟩ ⟨-76,-26⟩ ⟨-2,7⟩ ⟨3,-13⟩
        else
          verified ⟨-14,-2⟩ ⟨1,1⟩ ⟨10,0⟩ ⟨2,2⟩ ⟨-7,-4⟩
    else
      if u < -6 then
        verified ⟨-7,-2⟩ ⟨0,1⟩ ⟨22,-12⟩ ⟨-5,-2⟩ ⟨11,3⟩
      else
        if u < -5 then
          verified ⟨-6,-2⟩ ⟨1,-1⟩ ⟨-2,0⟩ ⟨0,2⟩ ⟨-3,-2⟩
        else
          verified ⟨-5,-2⟩ ⟨2,0⟩ ⟨-1,3⟩ ⟨-1,-2⟩ ⟨1,3⟩
  else
    if u < 3 then
      if u < -2 then
        verified ⟨-3,-2⟩ ⟨1,-1⟩ ⟨3,1⟩ ⟨-2,1⟩ ⟨4,0⟩
      else
        if u < 2 then
          verified ⟨-2,-2⟩ ⟨1,0⟩ ⟨3,2⟩ ⟨-1,0⟩ ⟨3,1⟩
        else
          verified ⟨2,-2⟩ ⟨1,-1⟩ ⟨-2,0⟩ ⟨0,0⟩ ⟨1,2⟩
    else
      if u < 7 then
        if u < 5 then
          verified ⟨3,-2⟩ ⟨2,0⟩ ⟨-2,2⟩ ⟨-1,-1⟩ ⟨1,3⟩
        else
          verified ⟨5,-2⟩ ⟨1,1⟩ ⟨-3,5⟩ ⟨0,-2⟩ ⟨0,4⟩
      else
        if u < 10 then
          verified ⟨7,-2⟩ ⟨4,0⟩ ⟨-2,1⟩ ⟨1,1⟩ ⟨-5,-3⟩
        else
          verified ⟨10,-2⟩ ⟨1,1⟩ ⟨-1,5⟩ ⟨-1,-1⟩ ⟨1,4⟩

private def pos0 (u : ℤ) : Entry :=
  if u < 5 then
    if u < -10 then
      if u < -22 then
        if u < -30 then
          verified ⟨-42,0⟩ ⟨0,2⟩ ⟨0,102⟩ ⟨0,15⟩ ⟨0,-31⟩
        else
          if u < -26 then
            verified ⟨-30,0⟩ ⟨0,1⟩ ⟨0,106⟩ ⟨0,11⟩ ⟨0,-22⟩
          else
            verified ⟨-26,0⟩ ⟨0,2⟩ ⟨0,34⟩ ⟨0,9⟩ ⟨0,-19⟩
      else
        if u < -14 then
          verified ⟨-22,0⟩ ⟨0,1⟩ ⟨0,53⟩ ⟨0,8⟩ ⟨0,-16⟩
        else
          if u < -12 then
            verified ⟨-14,0⟩ ⟨0,1⟩ ⟨0,18⟩ ⟨0,5⟩ ⟨0,-10⟩
          else
            verified ⟨-12,0⟩ ⟨2,2⟩ ⟨-1,1⟩ ⟨0,-3⟩ ⟨4,-2⟩
    else
      if u < -6 then
        if u < -9 then
          verified ⟨-10,0⟩ ⟨0,1⟩ ⟨4,-6⟩ ⟨2,1⟩ ⟨-6,-2⟩
        else
          if u < -7 then
            verified ⟨-9,0⟩ ⟨1,0⟩ ⟨58,0⟩ ⟨-7,0⟩ ⟨14,0⟩
          else
            verified ⟨-7,0⟩ ⟨1,0⟩ ⟨3,-8⟩ ⟨-2,2⟩ ⟨4,-3⟩
      else
        if u < 2 then
          if u < -4 then
            verified ⟨-6,0⟩ ⟨-2,2⟩ ⟨-3,1⟩ ⟨2,-2⟩ ⟨4,-1⟩
          else
            verified ⟨-4,0⟩ ⟨0,2⟩ ⟨0,-1⟩ ⟨0,0⟩ ⟨2,0⟩
        else
          if u < 3 then
            verified ⟨2,0⟩ ⟨2,0⟩ ⟨1,0⟩ ⟨-2,0⟩ ⟨0,1⟩
          else
            verified ⟨3,0⟩ ⟨1,0⟩ ⟨-3,0⟩ ⟨0,0⟩ ⟨0,2⟩
  else
    if u < 32 then
      if u < 20 then
        if u < 8 then
          verified ⟨5,0⟩ ⟨1,0⟩ ⟨-6,-2⟩ ⟨1,-1⟩ ⟨-2,3⟩
        else
          if u < 12 then
            verified ⟨8,0⟩ ⟨4,0⟩ ⟨-2,0⟩ ⟨0,0⟩ ⟨0,2⟩
          else
            verified ⟨12,0⟩ ⟨2,2⟩ ⟨-3,1⟩ ⟨2,-1⟩ ⟨0,0⟩
      else
        if u < 24 then
          verified ⟨20,0⟩ ⟨2,0⟩ ⟨-12,-4⟩ ⟨2,-2⟩ ⟨-4,6⟩
        else
          if u < 28 then
            verified ⟨24,0⟩ ⟨1,0⟩ ⟨57,0⟩ ⟨9,0⟩ ⟨-17,0⟩
          else
            verified ⟨28,0⟩ ⟨2,0⟩ ⟨36,0⟩ ⟨10,0⟩ ⟨-20,0⟩
    else
      if u < 48 then
        if u < 40 then
          verified ⟨32,0⟩ ⟨1,0⟩ ⟨112,0⟩ ⟨12,0⟩ ⟨-23,0⟩
        else
          if u < 44 then
            verified ⟨40,0⟩ ⟨1,0⟩ ⟨185,0⟩ ⟨15,0⟩ ⟨-29,0⟩
          else
            verified ⟨44,0⟩ ⟨2,0⟩ ⟨106,0⟩ ⟨16,0⟩ ⟨-32,0⟩
      else
        if u < 60 then
          if u < 52 then
            verified ⟨48,0⟩ ⟨1,0⟩ ⟨276,0⟩ ⟨18,0⟩ ⟨-35,0⟩
          else
            verified ⟨52,0⟩ ⟨4,0⟩ ⟨68,0⟩ ⟨18,0⟩ ⟨-38,0⟩
        else
          if u < 84 then
            verified ⟨60,0⟩ ⟨2,0⟩ ⟨212,0⟩ ⟨22,0⟩ ⟨-44,0⟩
          else
            verified ⟨84,0⟩ ⟨4,0⟩ ⟨204,0⟩ ⟨30,0⟩ ⟨-62,0⟩

private def pos2 (u : ℤ) : Entry :=
  if u < -3 then
    if u < -7 then
      if u < -18 then
        verified ⟨-22,2⟩ ⟨1,-1⟩ ⟨-57,-41⟩ ⟨1,9⟩ ⟨-3,-16⟩
      else
        if u < -14 then
          verified ⟨-18,2⟩ ⟨1,0⟩ ⟨-79,12⟩ ⟨1,7⟩ ⟨-3,-13⟩
        else
          verified ⟨-14,2⟩ ⟨1,-1⟩ ⟨15,-5⟩ ⟨-3,3⟩ ⟨7,-4⟩
    else
      if u < -6 then
        verified ⟨-7,2⟩ ⟨0,1⟩ ⟨-12,-15⟩ ⟨-5,1⟩ ⟨11,-3⟩
      else
        if u < -5 then
          verified ⟨-6,2⟩ ⟨1,1⟩ ⟨1,-3⟩ ⟨1,0⟩ ⟨-5,0⟩
        else
          verified ⟨-5,2⟩ ⟨2,0⟩ ⟨-1,-3⟩ ⟨-1,2⟩ ⟨1,-3⟩
  else
    if u < 3 then
      if u < -2 then
        verified ⟨-3,2⟩ ⟨1,1⟩ ⟨-1,-1⟩ ⟨0,1⟩ ⟨0,-2⟩
      else
        if u < 2 then
          verified ⟨-2,2⟩ ⟨1,0⟩ ⟨2,-2⟩ ⟨0,0⟩ ⟨-3,1⟩
        else
          verified ⟨2,2⟩ ⟨1,1⟩ ⟨-1,1⟩ ⟨-1,-1⟩ ⟨-1,2⟩
    else
      if u < 7 then
        if u < 5 then
          verified ⟨3,2⟩ ⟨2,0⟩ ⟨-1,-1⟩ ⟨1,0⟩ ⟨-3,1⟩
        else
          verified ⟨5,2⟩ ⟨1,1⟩ ⟨-5,-1⟩ ⟨2,-1⟩ ⟨-4,2⟩
      else
        if u < 10 then
          verified ⟨7,2⟩ ⟨4,0⟩ ⟨-2,-1⟩ ⟨1,-1⟩ ⟨-5,3⟩
        else
          verified ⟨10,2⟩ ⟨1,-1⟩ ⟨-2,-4⟩ ⟨0,0⟩ ⟨-1,4⟩

private def pos4 (u : ℤ) : Entry :=
  if u < 1 then
    if u < -6 then
      if u < -14 then
        if u < -20 then
          verified ⟨-22,4⟩ ⟨-2,1⟩ ⟨50,-5⟩ ⟨4,8⟩ ⟨-6,-16⟩
        else
          if u < -18 then
            verified ⟨-20,4⟩ ⟨-2,1⟩ ⟨-8,-2⟩ ⟨0,0⟩ ⟨8,-1⟩
          else
            verified ⟨-18,4⟩ ⟨2,0⟩ ⟨-38,12⟩ ⟨2,7⟩ ⟨-6,-13⟩
      else
        if u < -10 then
          verified ⟨-14,4⟩ ⟨4,0⟩ ⟨3,-7⟩ ⟨-4,3⟩ ⟨6,-5⟩
        else
          if u < -8 then
            verified ⟨-10,4⟩ ⟨2,0⟩ ⟨-9,6⟩ ⟨2,4⟩ ⟨-6,-7⟩
          else
            verified ⟨-8,4⟩ ⟨1,0⟩ ⟨10,0⟩ ⟨-2,-1⟩ ⟨5,0⟩
    else
      if u < -2 then
        if u < -5 then
          verified ⟨-6,4⟩ ⟨0,2⟩ ⟨-4,-2⟩ ⟨2,-1⟩ ⟨-6,1⟩
        else
          if u < -4 then
            verified ⟨-5,4⟩ ⟨1,0⟩ ⟨3,-28⟩ ⟨-4,3⟩ ⟨8,-6⟩
          else
            verified ⟨-4,4⟩ ⟨2,1⟩ ⟨2,-1⟩ ⟨-2,-1⟩ ⟨4,-1⟩
      else
        if u < -1 then
          verified ⟨-2,4⟩ ⟨2,2⟩ ⟨1,1⟩ ⟨-2,-2⟩ ⟨2,-1⟩
        else
          if u < 0 then
            verified ⟨-1,4⟩ ⟨1,0⟩ ⟨-16,-10⟩ ⟨-1,3⟩ ⟨2,-6⟩
          else
            verified ⟨0,4⟩ ⟨1,0⟩ ⟨-1,-2⟩ ⟨1,1⟩ ⟨-1,0⟩
  else
    if u < 12 then
      if u < 7 then
        if u < 4 then
          verified ⟨1,4⟩ ⟨1,0⟩ ⟨1,-8⟩ ⟨-2,1⟩ ⟨4,-3⟩
        else
          if u < 6 then
            verified ⟨4,4⟩ ⟨0,1⟩ ⟨-4,2⟩ ⟨0,0⟩ ⟨2,-3⟩
          else
            verified ⟨6,4⟩ ⟨2,0⟩ ⟨-5,-6⟩ ⟨2,-2⟩ ⟨-6,5⟩
      else
        if u < 8 then
          verified ⟨7,4⟩ ⟨1,0⟩ ⟨0,26⟩ ⟨5,3⟩ ⟨-10,-6⟩
        else
          if u < 10 then
            verified ⟨8,4⟩ ⟨1,0⟩ ⟨-4,-4⟩ ⟨2,0⟩ ⟨-3,2⟩
          else
            verified ⟨10,4⟩ ⟨0,2⟩ ⟨-6,-1⟩ ⟨4,-1⟩ ⟨-6,1⟩
    else
      if u < 32 then
        if u < 14 then
          verified ⟨12,4⟩ ⟨2,1⟩ ⟨-6,-1⟩ ⟨2,-1⟩ ⟨-4,3⟩
        else
          if u < 28 then
            verified ⟨14,4⟩ ⟨2,0⟩ ⟨-30,-12⟩ ⟨2,-5⟩ ⟨-6,11⟩
          else
            verified ⟨28,4⟩ ⟨-2,1⟩ ⟨-10,15⟩ ⟨6,-3⟩ ⟨-8,7⟩
      else
        if u < 40 then
          if u < 36 then
            verified ⟨32,4⟩ ⟨1,1⟩ ⟨50,-30⟩ ⟨12,1⟩ ⟨-23,-3⟩
          else
            verified ⟨36,4⟩ ⟨0,1⟩ ⟨24,-79⟩ ⟨14,1⟩ ⟨-26,-3⟩
        else
          if u < 44 then
            verified ⟨40,4⟩ ⟨1,0⟩ ⟨-36,-52⟩ ⟨6,-4⟩ ⟨-11,10⟩
          else
            verified ⟨44,4⟩ ⟨-2,1⟩ ⟨-82,-57⟩ ⟨18,1⟩ ⟨-32,-3⟩

private def pos6 (u : ℤ) : Entry :=
  if u < -6 then
    if u < -18 then
      verified ⟨-30,6⟩ ⟨1,1⟩ ⟨46,-20⟩ ⟨8,2⟩ ⟨-19,-4⟩
    else
      if u < -9 then
        verified ⟨-18,6⟩ ⟨1,0⟩ ⟨-64,50⟩ ⟨4,7⟩ ⟨-9,-13⟩
      else
        verified ⟨-9,6⟩ ⟨0,4⟩ ⟨0,1⟩ ⟨-1,-3⟩ ⟨5,-1⟩
  else
    if u < 3 then
      if u < -3 then
        verified ⟨-6,6⟩ ⟨1,1⟩ ⟨-4,-6⟩ ⟨2,-1⟩ ⟨-7,2⟩
      else
        verified ⟨-3,6⟩ ⟨1,-1⟩ ⟨15,1⟩ ⟨-4,1⟩ ⟨8,-2⟩
    else
      if u < 6 then
        verified ⟨3,6⟩ ⟨2,0⟩ ⟨-1,-9⟩ ⟨-3,2⟩ ⟨5,-5⟩
      else
        verified ⟨6,6⟩ ⟨1,0⟩ ⟨2,-22⟩ ⟨4,-2⟩ ⟨-9,5⟩

private def pos8 (u : ℤ) : Entry :=
  if u < -1 then
    if u < -16 then
      if u < -18 then
        verified ⟨-20,8⟩ ⟨2,0⟩ ⟨33,-28⟩ ⟨-8,3⟩ ⟨16,-6⟩
      else
        verified ⟨-18,8⟩ ⟨4,0⟩ ⟨-16,12⟩ ⟨4,7⟩ ⟨-12,-13⟩
    else
      if u < -8 then
        verified ⟨-16,8⟩ ⟨1,0⟩ ⟨34,-44⟩ ⟨-6,3⟩ ⟨13,-6⟩
      else
        if u < -2 then
          verified ⟨-8,8⟩ ⟨1,0⟩ ⟨-1,-26⟩ ⟨-3,3⟩ ⟨7,-6⟩
        else
          verified ⟨-2,8⟩ ⟨0,1⟩ ⟨-16,1⟩ ⟨2,-2⟩ ⟨-6,4⟩
  else
    if u < 8 then
      if u < 0 then
        verified ⟨-1,8⟩ ⟨1,0⟩ ⟨-70,-20⟩ ⟨-1,6⟩ ⟨2,-12⟩
      else
        if u < 4 then
          verified ⟨0,8⟩ ⟨1,0⟩ ⟨-18,-8⟩ ⟨0,3⟩ ⟨1,-6⟩
        else
          verified ⟨4,8⟩ ⟨2,0⟩ ⟨-1,-2⟩ ⟨2,1⟩ ⟨-4,0⟩
    else
      if u < 10 then
        verified ⟨8,8⟩ ⟨1,0⟩ ⟨-17,10⟩ ⟨3,3⟩ ⟨-5,-6⟩
      else
        if u < 36 then
          verified ⟨10,8⟩ ⟨0,1⟩ ⟨-56,3⟩ ⟨6,-4⟩ ⟨-12,8⟩
        else
          verified ⟨36,8⟩ ⟨0,2⟩ ⟨24,-38⟩ ⟨14,2⟩ ⟨-26,-6⟩

private def pos10 (u : ℤ) : Entry :=
  if u < 7 then
    verified ⟨2,10⟩ ⟨1,1⟩ ⟨-1,-23⟩ ⟨7,-1⟩ ⟨-15,2⟩
  else
    verified ⟨7,10⟩ ⟨0,2⟩ ⟨-14,4⟩ ⟨-3,3⟩ ⟨7,-9⟩

private def pos12 (u : ℤ) : Entry :=
  if u < 12 then
    if u < -6 then
      if u < -18 then
        verified ⟨-30,12⟩ ⟨4,0⟩ ⟨23,1⟩ ⟨8,1⟩ ⟨-22,-1⟩
      else
        if u < -12 then
          verified ⟨-18,12⟩ ⟨2,0⟩ ⟨-8,50⟩ ⟨8,7⟩ ⟨-18,-13⟩
        else
          verified ⟨-12,12⟩ ⟨0,1⟩ ⟨-44,2⟩ ⟨-4,4⟩ ⟨10,-9⟩
    else
      if u < 0 then
        verified ⟨-6,12⟩ ⟨0,2⟩ ⟨-18,-1⟩ ⟨4,-3⟩ ⟨-10,5⟩
      else
        if u < 6 then
          verified ⟨0,12⟩ ⟨1,0⟩ ⟨7,-18⟩ ⟨-3,1⟩ ⟨7,-4⟩
        else
          verified ⟨6,12⟩ ⟨2,0⟩ ⟨25,-22⟩ ⟨8,-2⟩ ⟨-18,5⟩
  else
    if u < 36 then
      if u < 18 then
        verified ⟨12,12⟩ ⟨2,1⟩ ⟨-12,-4⟩ ⟨-2,2⟩ ⟨4,-7⟩
      else
        if u < 24 then
          verified ⟨18,12⟩ ⟨4,0⟩ ⟨-13,7⟩ ⟨-4,-5⟩ ⟨2,11⟩
        else
          verified ⟨24,12⟩ ⟨1,0⟩ ⟨10,-24⟩ ⟨6,-1⟩ ⟨-11,4⟩
    else
      if u < 48 then
        verified ⟨36,12⟩ ⟨0,1⟩ ⟨100,-64⟩ ⟨14,4⟩ ⟨-26,-9⟩
      else
        if u < 60 then
          verified ⟨48,12⟩ ⟨1,0⟩ ⟨1,-84⟩ ⟨9,-4⟩ ⟨-17,10⟩
        else
          verified ⟨60,12⟩ ⟨-2,1⟩ ⟨-56,50⟩ ⟨12,-6⟩ ⟨-20,13⟩

private def pos16 (u : ℤ) : Entry :=
  if u < -8 then
    verified ⟨-20,16⟩ ⟨2,0⟩ ⟨6,-56⟩ ⟨-8,6⟩ ⟨16,-12⟩
  else
    if u < 4 then
      verified ⟨-8,16⟩ ⟨1,0⟩ ⟨-55,-52⟩ ⟨-3,6⟩ ⟨7,-12⟩
    else
      verified ⟨4,16⟩ ⟨4,0⟩ ⟨-19,-4⟩ ⟨0,6⟩ ⟨-2,-12⟩

private def pos20 (_u : ℤ) : Entry :=
  verified ⟨-4,20⟩ ⟨2,1⟩ ⟨-46,-1⟩ ⟨-2,7⟩ ⟨4,-15⟩

private def pos24 (u : ℤ) : Entry :=
  if u < 12 then
    verified ⟨-18,24⟩ ⟨4,0⟩ ⟨44,50⟩ ⟨16,7⟩ ⟨-36,-13⟩
  else
    if u < 36 then
      verified ⟨12,24⟩ ⟨2,0⟩ ⟨-79,24⟩ ⟨4,9⟩ ⟨-8,-18⟩
    else
      verified ⟨36,24⟩ ⟨0,2⟩ ⟨100,-8⟩ ⟨14,8⟩ ⟨-26,-18⟩

private def lookupEntry (n : R) : Entry :=
  if n.im < 0 then
    if n.im < -10 then
      if n.im < -16 then
        if n.im < -20 then
          neg24 n.re
        else
          neg20 n.re
      else
        if n.im < -12 then
          neg16 n.re
        else
          neg12 n.re
    else
      if n.im < -6 then
        if n.im < -8 then
          neg10 n.re
        else
          neg8 n.re
      else
        if n.im < -4 then
          neg6 n.re
        else
          if n.im < -2 then
            neg4 n.re
          else
            neg2 n.re
  else
    if n.im < 10 then
      if n.im < 4 then
        if n.im < 2 then
          pos0 n.re
        else
          pos2 n.re
      else
        if n.im < 6 then
          pos4 n.re
        else
          if n.im < 8 then
            pos6 n.re
          else
            pos8 n.re
    else
      if n.im < 16 then
        if n.im < 12 then
          pos10 n.re
        else
          pos12 n.re
      else
        if n.im < 20 then
          pos16 n.re
        else
          if n.im < 24 then
            pos20 n.re
          else
            pos24 n.re

/-- A positive test for the precomputed parameters and for all squares. -/
def fallback (n : R) : Bool := decide ((lookupEntry n).n = n) || squareB n

theorem fallback_sound {n : R} (h : fallback n = true) : ∃ a b c d, Quad n a b c d := by
  simp only [fallback, Bool.or_eq_true, decide_eq_true_eq, squareB_iff] at h
  rcases h with he | hs
  · rw [← he]
    exact (lookupEntry n).sound
  · exact square_exists hs

end D18

end

/-! ## Regular -/
section

/-!
# Two regular triples and their possible collisions

Write `q = a + 2*r`. The construction gives `2*p*q = p*p + 3*n` and
`a*d = q*q - 4*n`. Clearing denominators factors every equality between
two constructed members into the tests in `Collision`.
-/

namespace D18

/-- Necessary conditions for coincident members, expressed in the inputs. -/
def Collision (p a n : R) : Prop :=
  p*p+3*n = 0 ∨
  (9*n-5*p*p)*(9*n-5*p*p) = 4*p*p*(4*p*p+9*a*a) ∨
  ∃ e : R, (e = a ∨ e = -a) ∧
    (p*p-n = 2*p*e ∨ 3*(p*p-n) = 2*p*e ∨ p*p-9*n = 2*p*e ∨ p*p-9*n = 6*p*e)

/-- The four cross collisions are handled by factoring quadratics in `2*p*a`.
The other two collisions give `p*p+3*n = 0` or the displayed quadratic in `n`. -/
private theorem valid_of_not_collision {n p a b c d : R}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hq : 2*p*(c-b) = p*p+3*n) (hs : a+d = 2*(b+c))
    (hm : (p*p-n)*(p*p-9*n) = 2*p*a*(2*p*d)) (hnc : ¬ Collision p a n) :
    Valid a b c d := by
  refine ⟨ha, hb, hc, hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have h : (2*p*a+(p*p-n))*(6*p*a-(p*p-9*n)) = 0 := by
      linear_combination -hm - 4*p*a*hq - 4*p*p*a*hs + 16*p*p*a*e
    apply hnc
    right; right
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨-a, Or.inr rfl, Or.inl (by linear_combination h)⟩
    · exact ⟨a, Or.inl rfl, Or.inr (Or.inr (Or.inr (by linear_combination -h)))⟩
  · intro e
    have h : (2*p*a-(p*p-n))*(6*p*a+(p*p-9*n)) = 0 := by
      linear_combination -hm + 4*p*a*hq - 4*p*p*a*hs + 16*p*p*a*e
    apply hnc
    right; right
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨a, Or.inl rfl, Or.inl (by linear_combination -h)⟩
    · exact ⟨-a, Or.inr rfl, Or.inr (Or.inr (Or.inr (by linear_combination h)))⟩
  · intro e
    apply hnc
    right; left
    linear_combination 9*hm - 36*p*p*a*e
  · intro e
    apply hnc
    left
    linear_combination -hq - 2*p*e
  · intro e
    have h : (2*p*a-3*(p*p-n))*(2*p*a+(p*p-9*n)) = 0 := by
      linear_combination -3*hm + 4*p*a*hq + 4*p*p*a*hs + 16*p*p*a*e
    apply hnc
    right; right
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨a, Or.inl rfl, Or.inr (Or.inl (by linear_combination -h))⟩
    · exact ⟨-a, Or.inr rfl, Or.inr (Or.inr (Or.inl (by linear_combination h)))⟩
  · intro e
    have h : (2*p*a+3*(p*p-n))*(2*p*a-(p*p-9*n)) = 0 := by
      linear_combination -3*hm - 4*p*a*hq + 4*p*p*a*hs + 16*p*p*a*e
    apply hnc
    right; right
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨-a, Or.inr rfl, Or.inr (Or.inl (by linear_combination h))⟩
    · exact ⟨a, Or.inl rfl, Or.inr (Or.inr (Or.inl (by linear_combination -h)))⟩

/-- With integral `r` and `b`, a nonsquare parameter produces a quadruple
unless the inputs satisfy one of the explicit collision equations. -/
theorem regular_or_collision {n p a r b : R} (hp : p ≠ 0) (ha : a ≠ 0)
    (hr : 4*p*r = p*p+3*n-2*a*p) (hb : r*r = a*b+n) (hn : ¬ Square n) :
    Quad n a b (a+b+2*r) (a+4*b+4*r) ∨ Collision p a n := by
  by_cases hnc : Collision p a n
  · exact Or.inr hnc
  have hac : (a+r)*(a+r) = a*(a+b+2*r)+n := by linear_combination hb
  have hm : (p*p-n)*(p*p-9*n) = 2*p*a*(2*p*(a+4*b+4*r)) := by
    linear_combination -(2*p*(a+2*r)+(p*p+3*n))*hr + 16*p*p*hb
  have had : (p-a-2*r)*(p-a-2*r) = a*(a+4*b+4*r)+n := by
    have hh : 2*p*(p-a-2*r) = p*p-3*n := by linear_combination -hr
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (show (2 : R) ≠ 0 by decide) hp))
    linear_combination (2*p*(p-a-2*r)+(p*p-3*n))*hh + hm
  have nz {t u : R} (h : u*u = a*t+n) : t ≠ 0 := by
    intro ht
    exact hn ⟨u, by simpa [ht] using h⟩
  left
  refine ⟨valid_of_not_collision ha (nz hb) (nz hac) (nz had) ?_ ?_ ?_ hnc,
    ⟨r, hb⟩, ⟨a+r, hac⟩, ⟨p-a-2*r, had⟩, ⟨b+r, ?_⟩, ⟨2*b+r, ?_⟩,
    ⟨a+2*b+3*r, ?_⟩⟩
  · linear_combination hr
  · ring
  · exact hm
  all_goals linear_combination hb

end D18

end

/-! ## Table -/
section

/-! The 11 by 9 table for the construction from two regular triples.
Coordinates are in the basis 1, √(-2). -/
namespace D18

def tableP : List R :=
  [⟨1,0⟩, ⟨1,1⟩, ⟨1,-1⟩, ⟨0,1⟩, ⟨-2,1⟩, ⟨2,1⟩, ⟨0,3⟩,
   ⟨2,0⟩, ⟨2,2⟩, ⟨2,-2⟩, ⟨6,0⟩]

def tableA : List R :=
  [⟨1,0⟩, ⟨0,1⟩, ⟨2,0⟩, ⟨0,2⟩, ⟨4,0⟩, ⟨1,1⟩, ⟨1,-1⟩, ⟨-2,1⟩, ⟨2,1⟩]

def table : List (R × R) := tableP.product tableA

theorem table_ne {p a : R} (h : (p,a) ∈ table) : p ≠ 0 ∧ a ≠ 0 := by
  have H : ∀ q ∈ table, q.1 ≠ 0 ∧ q.2 ≠ 0 := by decide
  exact H _ h

end D18

end

/-! ## Obstructions -/
section

/-! Local conditions on D(n)-quadruples and on the exceptional conic.
The colorings below are verified over the small residue rings by kernel reduction. -/
namespace D18

/-- The seven allowed residue classes modulo 4. -/
def Admissible (n : R) : Prop :=
  n.im % 2 = 0 ∧ ¬ (n.re % 4 = 0 ∧ n.im % 4 = 2)

/-- A square congruence, expressed by divisibility in the coordinate ring. -/
def SquareMod (m x : R) : Prop := ∃ u : R, m ∣ x - u*u

/-- Distinct nonzero entries in the ring, allowed to coincide modulo m.
Each of the six square congruences may have its own root. -/
def QuadMod (n m a b c d : R) : Prop :=
  Valid a b c d ∧ SquareMod m (a*b+n) ∧ SquareMod m (a*c+n) ∧
  SquareMod m (a*d+n) ∧ SquareMod m (b*c+n) ∧ SquareMod m (b*d+n) ∧
  SquareMod m (c*d+n)

theorem Quad.modulo {n a b c d : R} (hq : Quad n a b c d) (m : R) :
    QuadMod n m a b c d := by
  have sm {x : R} (h : Square x) : SquareMod m x := by
    obtain ⟨t, rfl⟩ := h
    exact ⟨t, by rw [sub_self]; exact dvd_zero _⟩
  obtain ⟨hv, ab, ac, ad, bc, bd, cd⟩ := hq
  exact ⟨hv, sm ab, sm ac, sm ad, sm bc, sm bd, sm cd⟩

private def z {k : ℕ} (i : Fin k) : ℤ := i.val

private def res (k : ℕ) [NeZero k] (x : ℤ) : Fin k :=
  ⟨(x % k).toNat, by
    have h := NeZero.ne k
    have : 0 < (k : ℤ) := by omega
    have := Int.emod_lt_of_pos x this
    omega⟩

private theorem red (k : ℕ) [NeZero k] (x : ℤ) :
    x ≡ z (res k x) [ZMOD k] := by
  have h := NeZero.ne k
  unfold Int.ModEq z res
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg x (by omega : (k : ℤ) ≠ 0)),
    Int.emod_emod]

private abbrev Sq4 (r i : ℤ) :=
  i % 4 = 0 ∧ r % 4 ≠ 3 ∨ i % 4 = 2 ∧ r % 4 = 3

private theorem sq4_table : ∀ u v : Fin 4,
    Sq4 (z u * z u - 2 * z v * z v) (z u * z v + z v * z u) := by decide

private theorem square_mod_four {x : R} {r i : ℤ} (hs : Square x)
    (hr : x.re ≡ r [ZMOD 4]) (hi : x.im ≡ i [ZMOD 4]) : Sq4 r i := by
  obtain ⟨t, rfl⟩ := hs
  have U := red 4 t.re
  have V := red 4 t.im
  have h₁ := hr.symm.trans ((U.mul U).sub (((Int.ModEq.refl 2).mul V).mul V))
  have h₂ := hi.symm.trans ((U.mul V).add (V.mul U))
  unfold Sq4
  rw [h₁.eq, h₂.eq]
  exact sq4_table _ _

private theorem residues_mod_four {x : R} {r i : ℤ} (hs : SquareMod 4 x)
    (hr : x.re ≡ r [ZMOD 4]) (hi : x.im ≡ i [ZMOD 4]) : Sq4 r i := by
  obtain ⟨t, w, hw⟩ := hs
  have hw₁ := congrArg R.re hw
  have hw₂ := congrArg R.im hw
  norm_num at hw₁ hw₂
  apply square_mod_four (x := t*t) ⟨t, rfl⟩
  · apply Int.ModEq.trans _ hr
    rw [R.mul_re]
    unfold Int.ModEq
    omega
  · apply Int.ModEq.trans _ hi
    rw [R.mul_im]
    unfold Int.ModEq
    omega

private theorem no_four_colors : ∀ a b c d : Fin 3,
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by decide

private theorem no_coloring {n a b c d : R} (hq : QuadMod n 4 a b c d)
    (f : R → Fin 3) (edge : ∀ x y, SquareMod 4 (x*y+n) → f x ≠ f y) : False := by
  obtain ⟨_, ab, ac, ad, bc, bd, cd⟩ := hq
  simpa only [edge _ _ ab, edge _ _ ac, edge _ _ ad, edge _ _ bc,
    edge _ _ bd, edge _ _ cd, or_self] using no_four_colors (f a) (f b) (f c) (f d)

-- Modulo 2 the zero vector is isolated, and each nonzero vector has its own color.
private def color2 (u v : Fin 2) : Fin 3 :=
  if u = 0 then 0 else if v = 0 then 1 else 2

private theorem edge2 : ∀ u v s t : Fin 2,
    (z u * z t + z v * z s + 1) % 2 = 0 → color2 u v ≠ color2 s t := by decide

theorem QuadMod.even_im {n a b c d : R} (hq : QuadMod n 4 a b c d) : n.im % 2 = 0 := by
  by_contra h
  have hn : n.im ≡ 1 [ZMOD 2] := by unfold Int.ModEq; omega
  apply no_coloring hq (fun x => color2 (res 2 x.re) (res 2 x.im))
  intro x y hs
  apply edge2
  have hxy := (((red 2 x.re).mul (red 2 y.im)).add
    ((red 2 x.im).mul (red 2 y.re))).add hn
  apply hxy.eq.symm.trans
  change (x*y+n).im % 2 = 0
  have hres := residues_mod_four hs (Int.ModEq.refl _) (Int.ModEq.refl _)
  unfold Sq4 at hres
  omega

-- For n ≡ 2√(-2) modulo 4, reserve color 0 for 2R. For each of the
-- three nonzero parity vectors, a binary linear form on the upper bits
-- gives the remaining two colors.
private def color4 (u v : Fin 4) : Fin 3 :=
  if u.val % 2 = 0 then
    if v.val % 2 = 0 then 0 else if u.val < 2 then 1 else 2
  else if v.val % 2 = 0 then
    if (u.val / 2 + v.val / 2) % 2 = 0 then 1 else 2
  else if v.val < 2 then 1 else 2

private theorem edge4 : ∀ u v s t : Fin 4,
    Sq4 (z u * z s - 2 * z v * z t + 0) (z u * z t + z v * z s + 2) →
    color4 u v ≠ color4 s t := by decide

theorem QuadMod.admissible {n a b c d : R} (hq : QuadMod n 4 a b c d) : Admissible n := by
  refine ⟨hq.even_im, ?_⟩
  rintro ⟨hr, hi⟩
  have hn : n.re ≡ 0 [ZMOD 4] := hr
  have hm : n.im ≡ 2 [ZMOD 4] := hi
  apply no_coloring hq (fun x => color4 (res 4 x.re) (res 4 x.im))
  intro x y hs
  have U := red 4 x.re
  have V := red 4 x.im
  have S := red 4 y.re
  have T := red 4 y.im
  exact edge4 _ _ _ _ (residues_mod_four hs
    (((U.mul S).sub (((Int.ModEq.refl 2).mul V).mul T)).add hn)
    (((U.mul T).add (V.mul S)).add hm))

theorem Quad.admissible {n a b c d : R} (hq : Quad n a b c d) : Admissible n :=
  (hq.modulo 4).admissible

theorem Quad.even_im {n a b c d : R} (hq : Quad n a b c d) : n.im % 2 = 0 :=
  hq.admissible.1

/-- Every admissible parameter is a difference of squares. This does not
impose distinctness on the four entries in any residue ring. -/
theorem admissible_iff_difference (n : R) :
    Admissible n ↔ ∃ u v : R, n = u*u - v*v := by
  constructor
  · obtain ⟨A,B⟩ := n
    simp only [Admissible]
    rintro ⟨hB,h⟩
    by_cases hA : A % 2 = 1
    · let k := (A-1)/2
      let l := B/2
      refine ⟨⟨k+1,l⟩, ⟨k,l⟩, ?_⟩
      apply R.ext <;> simp only [R.sub_re, R.sub_im, R.mul_re, R.mul_im] <;>
        ring_nf <;> simp only [k, l] <;> omega
    by_cases hA' : A % 4 = 2
    · let k := (A-2)/4
      let l := B/2
      refine ⟨⟨l,-k⟩, ⟨l,-k-1⟩, ?_⟩
      apply R.ext <;> simp only [R.sub_re, R.sub_im, R.mul_re, R.mul_im] <;>
        ring_nf <;> simp only [k, l] <;> omega
    · let k := A/4
      let l := B/4
      refine ⟨⟨k+1,l⟩, ⟨k-1,l⟩, ?_⟩
      apply R.ext <;> simp only [R.sub_re, R.sub_im, R.mul_re, R.mul_im] <;>
        ring_nf <;> simp only [k, l] <;> omega
  · rintro ⟨u,v,rfl⟩
    have hu := square_mod_four (x := u*u) ⟨u,rfl⟩ (Int.ModEq.refl _) (Int.ModEq.refl _)
    have hv := square_mod_four (x := v*v) ⟨v,rfl⟩ (Int.ModEq.refl _) (Int.ModEq.refl _)
    unfold Sq4 at hu hv
    unfold Admissible
    rw [R.sub_re, R.sub_im]
    omega

/-- For any nonzero modulus, four distinct nonzero entries can all lift
the same residue v. The six products plus n then share the square root u
modulo that modulus. The equalities here are taken modulo m. -/
theorem Admissible.lifts {n : R} (hn : Admissible n) (m : R) (hm : m ≠ 0) :
    ∃ a b c d u : R, Valid a b c d ∧
      m ∣ a*b+n-u*u ∧ m ∣ a*c+n-u*u ∧ m ∣ a*d+n-u*u ∧
      m ∣ b*c+n-u*u ∧ m ∣ b*d+n-u*u ∧ m ∣ c*d+n-u*u := by
  obtain ⟨u,v,rfl⟩ := (admissible_iff_difference n).mp hn
  let t : R := ⟨m.re,-m.im⟩
  have ht : 1 ≤ (m*t).re := by
    have h : m.re ≠ 0 ∨ m.im ≠ 0 := by
      by_contra! h
      exact hm (R.ext h.1 h.2)
    simp [t]
    rcases h with h | h <;> nlinarith [sq_nonneg m.re, sq_nonneg m.im, sq_pos_of_ne_zero h]
  let q : R := ((|v.re| + 1 : ℤ) : R)
  let f (i : R) := v + (q + i)*(m*t)
  have he (i j : R) : m ∣ f i*f j+(u*u-v*v)-u*u := by
    refine ⟨(q+i)*t*f j + v*(q+j)*t, ?_⟩
    dsimp [f]
    ring
  refine ⟨f 0, f 1, f 2, f 3, u, ?_, he _ _, he _ _, he _ _, he _ _, he _ _, he _ _⟩
  have hp : 0 < v.re + (|v.re|+1)*(m*t).re := by
    have h := mul_le_mul_of_nonneg_left ht (by linarith [abs_nonneg v.re] : 0 ≤ |v.re| + 1)
    linarith [neg_le_abs v.re]
  simp [add_mul] at hp ht
  unfold Valid
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> have h' := congrArg R.re h <;>
    simp [f, q, add_mul] at h' <;> omega

/-- The two congruence obstructions are complete for modular tests in
which the four lifts need only be distinct and nonzero in the ring. -/
theorem admissible_iff_modular (n : R) :
    Admissible n ↔ ∀ m : R, m ≠ 0 → ∃ a b c d : R, QuadMod n m a b c d := by
  constructor
  · intro hn m hm
    obtain ⟨a,b,c,d,u,hv,ab,ac,ad,bc,bd,cd⟩ := hn.lifts m hm
    exact ⟨a,b,c,d,hv,⟨u,ab⟩,⟨u,ac⟩,⟨u,ad⟩,⟨u,bc⟩,⟨u,bd⟩,⟨u,cd⟩⟩
  · intro h
    obtain ⟨a,b,c,d,hq⟩ := h 4 (by decide)
    exact hq.admissible

/-- Clearing denominators in the conic forces 4 ∣ n. The quotient is
explicit, without any field division. -/
theorem conic_four_dvd {n a x y : R}
    (h : 4*(x*x+x*y+y*y) = 4*a*a+3*n) : (4 : R) ∣ n := by
  refine ⟨n + a*a - (x*x+x*y+y*y), ?_⟩
  linear_combination h

private theorem sq_bit (t : ℤ) : t*t % 2 = t % 2 := by
  rw [Int.mul_emod]
  rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with ht | ht <;> rw [ht] <;> decide

/-- If both coordinates of m are odd, no integral conic parameters
exist at n = 4m. Only integrality of the second and third entries is needed. -/
theorem conic_odd_odd {m a b c x y : R}
    (hr : m.re % 2 = 1) (hi : m.im % 2 = 1)
    (hq : x*x+x*y+y*y = a*a+3*m) (hx : x*x = a*b+4*m) (hy : y*y = a*c+4*m) :
    False := by
  have qr := congrArg R.re hq
  have qi := congrArg R.im hq
  have bx := congrArg R.re hx
  have cy := congrArg R.re hy
  norm_num at qr qi bx cy
  simp only [mul_assoc] at qr bx cy
  have u := sq_bit x.re
  have v := sq_bit y.re
  have w := sq_bit a.re
  have he : x.re % 2 = 0 ∧ y.re % 2 = 0 := by
    by_cases ha : a.re % 2 = 0
    · have h₁ := Int.mul_emod a.re b.re 2
      have h₂ := Int.mul_emod a.re c.re 2
      rw [ha, zero_mul] at h₁ h₂
      omega
    · have hxy := Int.mul_emod x.re y.re 2
      rcases (show x.re % 2 = 0 ∨ x.re % 2 = 1 by omega) with h | h <;>
        rw [h] at hxy <;> simp only [zero_mul, one_mul, Int.emod_emod] at hxy <;> omega
  have h₁ := Int.mul_emod x.re y.im 2
  have h₂ := Int.mul_emod x.im y.re 2
  rw [he.1, zero_mul] at h₁
  rw [he.2, mul_zero] at h₂
  rw [mul_comm x.im x.re, mul_comm y.im y.re, mul_comm a.im a.re] at qi
  omega

/-- The three residual rows and the five isolated parameters in the height note. -/
def ResidualInput (n : R) : Prop :=
  (n.re % 24 = 5 ∧ n.im % 12 = 6) ∨ (n.re % 24 = 2 ∧ n.im % 12 = 6) ∨
  (n.re % 48 = 44 ∧ n.im % 24 = 12) ∨
  n = -1 ∨ n = -3 ∨ n = 6 ∨ n = ⟨1,2⟩ ∨ n = ⟨1,-2⟩

private abbrev Sq8 (r i : ℤ) :=
  (r % 8 = 0 ∧ i % 8 = 0) ∨ (r % 8 = 1 ∧ (i % 8 = 0 ∨ i % 8 = 4)) ∨
  (r % 8 = 2 ∧ i % 8 = 4) ∨ (r % 8 = 4 ∧ i % 8 = 0) ∨
  (r % 8 = 6 ∧ i % 8 = 0) ∨ (r % 8 = 7 ∧ (i % 8 = 2 ∨ i % 8 = 6))

private theorem sq8_table : ∀ u v : Fin 8,
    Sq8 (z u * z u - 2 * z v * z v) (z u * z v + z v * z u) := by decide

private theorem square_mod_eight {n : R} (h : Square n) : Sq8 n.re n.im := by
  obtain ⟨x, rfl⟩ := h
  have U := red 8 x.re
  have V := red 8 x.im
  have h₁ : (x*x).re ≡ _ [ZMOD 8] := (U.mul U).sub (((Int.ModEq.refl 2).mul V).mul V)
  have h₂ : (x*x).im ≡ _ [ZMOD 8] := (U.mul V).add (V.mul U)
  unfold Sq8
  rw [h₁.eq, h₂.eq]
  exact sq8_table _ _

private theorem six_not_square : ¬ Square 6 := by
  rintro ⟨⟨p,q⟩, h⟩
  have hr := congrArg R.re h
  have hi := congrArg R.im h
  norm_num at hr hi
  have hpq : p*q = 0 := by linarith
  rcases mul_eq_zero.mp hpq with rfl | rfl
  · nlinarith [sq_nonneg q]
  · have hs : p ≤ -3 ∨ (-2 ≤ p ∧ p ≤ 2) ∨ 3 ≤ p := by omega
    rcases hs with h | ⟨h,h'⟩ | h <;> nlinarith

theorem ResidualInput.not_square {n : R} (hn : ResidualInput n) : ¬ Square n := by
  intro hs
  have h := square_mod_eight hs
  unfold Sq8 at h
  rcases hn with hn | hn | hn | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · norm_num at h
  · norm_num at h
  · exact six_not_square hs
  · norm_num at h
  · norm_num at h

private theorem four_cancel {x y : R} (h : 4*x = 4*y) : x = y := by
  have hr := congrArg R.re h
  have hi := congrArg R.im h
  norm_num at hr hi
  exact R.ext (by omega) (by omega)

/-- None of the residual inputs admits even these three conic equations,
regardless of the remaining entries, distinctness or nonvanishing. -/
theorem ResidualInput.no_conic {n a b c x y : R} (hn : ResidualInput n)
    (hq : 4*(x*x+x*y+y*y) = 4*a*a+3*n)
    (hx : x*x = a*b+n) (hy : y*y = a*c+n) : False := by
  obtain ⟨m, rfl⟩ := conic_four_dvd hq
  have hm : m.re % 2 = 1 ∧ m.im % 2 = 1 := by
    norm_num [ResidualInput, R.ext_iff] at hn
    omega
  apply conic_odd_odd hm.1 hm.2 _ hx hy
  apply four_cancel
  rw [hq]
  ring

end D18

end

/-! ## CollisionCheck -/
section

/-! # Handling every algebraic collision in the fixed table

The finite check runs over roots of the collision equations. This avoids
testing every lattice point in a large disk. -/
namespace D18

instance (n : R) : Decidable (Admissible n) := by
  unfold Admissible
  infer_instance

instance (n : R) : Decidable (ResidualInput n) := by
  unfold ResidualInput
  infer_instance

private def covered (n : R) : Bool :=
  if Admissible n then if ResidualInput n then true else fallback n else true

set_option maxHeartbeats 3200000 in
private theorem check_all_collisions :
    (table.all fun pa => (collisions pa.1 pa.2).all covered) = true := by
  decide +kernel

theorem collision_resolved {n p a : R} (ht : (p,a) ∈ table)
    (hc : Collision p a n) (ha : Admissible n) (hn : ¬ ResidualInput n) :
    ∃ a b c d, Quad n a b c d := by
  have h := List.all_eq_true.mp check_all_collisions (p,a) ht
  have ok := List.all_eq_true.mp h n (mem_collisions hc)
  apply fallback_sound
  simpa only [covered, if_pos ha, if_neg hn] using ok

end D18

end

/-! ## Cover -/
section

/-! A certificate for the table coverage modulo 48, and its lift to R. -/
namespace D18

private def quotR (x y : R) : R :=
  ⟨(x.re*y.re + 2*x.im*y.im) / norm y, (x.im*y.re - x.re*y.im) / norm y⟩

private def select (i : Fin 99) : R × R :=
  (tableP.get ⟨i.val / 9, by change i.val / 9 < 11; omega⟩,
   tableA.get ⟨i.val % 9, by change i.val % 9 < 9; omega⟩)

private theorem select_mem (i : Fin 99) : select i ∈ table := by
  simp only [table, List.product, List.mem_flatMap, List.mem_map]
  exact ⟨_, tableP.get_mem _, _, tableA.get_mem _, rfl⟩

private theorem table_div : ∀ q ∈ table, q.1 * quotR 6 q.1 = 6 ∧ q.2 * quotR 12 q.2 = 12 :=
  by decide +kernel

-- For real coordinate A, read the 12 two-digit blocks from the right,
-- in order of even imaginary coordinate B = 0, 2, ..., 22 modulo 24.
-- A block gives the zero-based index 9i+j of a candidate (pᵢ,aⱼ).
-- Outside the target classes the candidate is immaterial.
private def row : ℕ → ℕ
  | 0 | 8 | 16 | 24 | 32 | 40 => 007200630072006300720063
  | 1 | 13 | 25 | 37 => 140914092409140914092409
  | 2 => 416100284140412800614128
  | 3 | 11 | 19 | 27 | 35 | 43 => 110011001100110011001100
  | 4 | 20 | 36 => 006400740064007400640074
  | 5 | 29 => 140900091409140900091409
  | 6 | 14 | 22 | 30 | 38 | 46 => 272927372729273727292737
  | 7 | 15 | 23 | 31 | 39 | 47 => 120013001200130012001300
  | 9 | 21 | 33 | 45 => 240914091409240914091409
  | 10 | 34 => 416241285161412841615128
  | 12 => 007900650079006500890065
  | 17 | 41 => 140901091409140901091409
  | 18 | 42 => 516141284161512841624128
  | 26 => 416100284139412800614128
  | 28 => 008900650079006500790065
  | 44 => 007900650000006500790065
  | _ => 0

private def indexOfRow (A B : Fin 48) : Fin 99 :=
  ⟨row A.val / 100^(B.val/2 % 12) % 100 % 99, by omega⟩

private abbrev eligible (A B : ℤ) :=
  B % 2 = 0 ∧ ¬ (A % 4 = 0 ∧ B % 4 = 2) ∧
  ¬ (A % 24 = 5 ∧ B % 12 = 6) ∧ ¬ (A % 24 = 2 ∧ B % 12 = 6) ∧
  ¬ (A % 48 = 44 ∧ B % 24 = 12)

private def residue (A B : Fin 48) : R := ⟨A.val, B.val⟩

private def root (n p a : R) := quotR (p*p+3*n-2*a*p) (4*p)
private def nextEntry (n p a : R) :=
  quotR (root n p a * root n p a - n) a

private abbrev checks (A B : Fin 48) :=
  let n := residue A B
  let q := select (indexOfRow A B)
  let p := q.1
  let a := q.2
  eligible n.re n.im →
    4*p*root n p a = p*p+3*n-2*a*p ∧
    root n p a * root n p a = a * nextEntry n p a + n

set_option maxHeartbeats 2000000 in
private theorem verify : ∀ A B : Fin 48, checks A B := by
  intro A
  fin_cases A <;> decide +kernel

private def residueIndex (x : ℤ) : Fin 48 := ⟨(x % 48).toNat, by omega⟩

private theorem residue_eq (x : ℤ) : ((residueIndex x).val : ℤ) = x % 48 := by
  simp only [residueIndex, Int.toNat_of_nonneg (by omega : 0 ≤ x % 48)]

private theorem eligible_residue {n : R} (ha : Admissible n) (hr : ¬ ResidualInput n) :
    eligible ((residueIndex n.re).val : ℤ) ((residueIndex n.im).val : ℤ) := by
  rw [residue_eq, residue_eq]
  unfold eligible
  rw [Int.emod_emod_of_dvd _ (by decide : (2:ℤ) ∣ 48),
    Int.emod_emod_of_dvd _ (by decide : (4:ℤ) ∣ 48),
    Int.emod_emod_of_dvd _ (by decide : (4:ℤ) ∣ 48),
    Int.emod_emod_of_dvd _ (by decide : (24:ℤ) ∣ 48),
    Int.emod_emod_of_dvd _ (by decide : (12:ℤ) ∣ 48),
    Int.emod_emod_of_dvd _ (by decide : (24:ℤ) ∣ 48), Int.emod_emod]
  exact ⟨ha.1, ha.2, fun h => hr (.inl h), fun h => hr (.inr (.inl h)),
    fun h => hr (.inr (.inr (.inl h)))⟩

/-- Under z ↦ z + 48k, the first unknown increases by 6uk with pu = 6.
The change in its square minus z is divisible by 12, hence by a. -/
private theorem lift_solution {z p a r b : R} (h : (p,a) ∈ table)
    (h₁ : 4*p*r = p*p+3*z-2*a*p) (h₂ : r*r = a*b+z) (k : R) :
    ∃ r' b' : R, 4*p*r' = p*p+3*(z+48*k)-2*a*p ∧ r'*r' = a*b'+(z+48*k) := by
  let u := quotR 6 p
  let v := quotR 12 a
  obtain ⟨hu,hv⟩ : p*u = 6 ∧ a*v = 12 := table_div (p,a) h
  refine ⟨r+6*u*k, b+v*(r*u*k+3*(u*k)^2-4*k), ?_, ?_⟩
  · linear_combination h₁ + 24*k*hu
  · linear_combination h₂ - (r*u*k+3*(u*k)^2-4*k)*hv

/-- The 99 table pairs cover every admissible parameter outside the
specified residual inputs, as far as the two integrality tests are concerned. -/
theorem table_cover {n : R} (ha : Admissible n) (hr : ¬ ResidualInput n) :
    ∃ p a r b : R, (p,a) ∈ table ∧ 4*p*r = p*p+3*n-2*a*p ∧ r*r = a*b+n := by
  let A := residueIndex n.re
  let B := residueIndex n.im
  let q := select (indexOfRow A B)
  let k : R := ⟨n.re / 48, n.im / 48⟩
  have hn : n = residue A B + 48*k := by
    apply R.ext <;> simp [residue, A, B, k, residue_eq] <;> omega
  have hq : (q.1,q.2) ∈ table := select_mem _
  obtain ⟨h₁,h₂⟩ := verify A B (eligible_residue ha hr)
  obtain ⟨r,b,hr',hb⟩ := lift_solution hq h₁ h₂ k
  rw [hn]
  exact ⟨q.1,q.2,r,b,hq,hr',hb⟩

end D18

end

/-! ## Conic -/
section

/-! Write n = 4m. The integer h models (xy+n/2)/a. A seed requires
integrality but allows coincidences among the four resulting entries. -/
namespace D18

def Seed (m a : R) (p : R × R) : Prop :=
  a ≠ 0 ∧ p ≠ (0,0) ∧ p.1*p.1 + p.1*p.2 + p.2*p.2 = a*a + 3*m ∧
  a ∣ p.1*p.1 - 4*m ∧ a ∣ p.2*p.2 - 4*m ∧ a ∣ p.1*p.2 + 2*m

def ConicWitness (n a b c d : R) : Prop :=
  Valid a b c d ∧ ∃ x y h : R, 4*(x*x+x*y+y*y) = 4*a*a+3*n ∧
    x*x = a*b+n ∧ y*y = a*c+n ∧ (x+y)*(x+y) = a*d+n ∧ 2*a*h = 2*x*y+n

/-- All six squares, with explicitly constructed roots. -/
theorem ConicWitness.quad {n a b c d : R} (h : ConicWitness n a b c d) :
    Quad n a b c d := by
  obtain ⟨hv, x, y, t, hq, hx, hy, hz, ht⟩ := h
  have ha := hv.1
  have hbc : t*t = b*c+n := by
    apply mul_left_cancel₀ (show (4*a*a : R) ≠ 0 from
      mul_ne_zero (mul_ne_zero (by decide) ha) ha)
    calc
      _ = (2*a*t)*(2*a*t) := by ring
      _ = (2*x*y+n)*(2*x*y+n) := by rw [ht]
      _ = 4*(x*x-n)*(y*y-n)+4*a*a*n := by linear_combination n*hq
      _ = _ := by rw [hx, hy]; ring
  have hd : d = b+c+2*t := by
    apply mul_left_cancel₀ ha
    linear_combination hx + hy - hz - ht
  exact ⟨hv, ⟨x,hx⟩, ⟨y,hy⟩, ⟨x+y,hz⟩, ⟨t,hbc⟩,
    ⟨b+t, by rw [hd]; linear_combination hbc⟩,
    ⟨c+t, by rw [hd]; linear_combination hbc⟩⟩

theorem ConicWitness.seed {m a b c d : R} (h : ConicWitness (4*m) a b c d) :
    ∃ p, Seed m a p := by
  obtain ⟨hv, x, y, t, hq, hx, hy, _, ht⟩ := h
  refine ⟨(x,y), hv.1, ?_, ?_, ⟨b, ?_⟩, ⟨c, ?_⟩, ⟨t, ?_⟩⟩
  · intro he
    have eq : x = y := by simpa using (congrArg Prod.fst he).trans (congrArg Prod.snd he).symm
    have hbc : b ≠ c := hv.2.2.2.2.2.2.2.1
    apply hbc
    apply mul_left_cancel₀ hv.1
    rw [eq] at hx
    linear_combination hy - hx
  · apply mul_left_cancel₀ (show (4 : R) ≠ 0 by decide)
    dsimp
    linear_combination hq
  · dsimp; linear_combination hx
  · dsimp; linear_combination hy
  · apply mul_left_cancel₀ (show (2 : R) ≠ 0 by decide)
    dsimp
    linear_combination -ht

theorem Seed.entries {m a x y : R} (hs : Seed m a (x,y)) :
    ∃ b c d h : R, x*x = a*b+4*m ∧ y*y = a*c+4*m ∧
      (x+y)*(x+y) = a*d+4*m ∧ a*h = x*y+2*m := by
  obtain ⟨_,_,_,⟨b,hb⟩,⟨c,hc⟩,⟨t,ht⟩⟩ := hs
  dsimp at hb hc ht
  refine ⟨b,c,b+c+2*t,t,?_,?_,?_,ht.symm⟩
  · linear_combination hb
  · linear_combination hc
  · linear_combination hb + hc + 2*ht

theorem Seed.pivot {m a : R} {p : R × R} (hs : Seed m a p) :
    a ∣ 3*(4*m)*(4*m) := by
  rcases p with ⟨x,y⟩
  obtain ⟨b,c,_,t,hx,hy,_,ht⟩ := hs.entries
  refine ⟨4*(a*t*t-4*t*m-a*b*c-4*m*(b+c)), ?_⟩
  have h : (a*t-2*m)*(a*t-2*m) = (a*b+4*m)*(a*c+4*m) := by
    rw [ht, ← hx, ← hy]
    ring
  linear_combination -4*h

/-- The transformation preserves all three divisibility constraints, even
before passing to a power of its matrix modulo the pivot. -/
theorem Seed.transform {m a x y : R} (hs : Seed m a (x,y))
    (A B C D : R) (h₁ : A*A-A*B+B*B = 1) (h₂ : C*C-C*D+D*D = 1)
    (h₃ : 2*A*C-A*D-B*C+2*B*D = -1)
    (hne : (A*x+B*y,C*x+D*y) ≠ (0,0))
    (hq : (A*x+B*y)*(A*x+B*y)+(A*x+B*y)*(C*x+D*y)+(C*x+D*y)*(C*x+D*y) =
      x*x+x*y+y*y) :
    Seed m a (A*x+B*y,C*x+D*y) := by
  obtain ⟨b,c,_,t,hx,hy,_,ht⟩ := hs.entries
  refine ⟨hs.1, hne, hq.trans hs.2.2.1, ⟨A*A*b+2*A*B*t+B*B*c,?_⟩,
    ⟨C*C*b+2*C*D*t+D*D*c,?_⟩, ⟨A*C*b+(A*D+B*C)*t+B*D*c,?_⟩⟩
  · dsimp; linear_combination A*A*hx + B*B*hy - 2*A*B*ht + 4*m*h₁
  · dsimp; linear_combination C*C*hx + D*D*hy - 2*C*D*ht + 4*m*h₂
  · dsimp; linear_combination A*C*hx + B*D*hy - (A*D+B*C)*ht + 2*m*h₃

end D18

end

/-! ## Reduction -/
section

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

end

/-! ## Degenerate -/
section

/-!
# Degenerate points on the conic

With a fixed pivot and parameter, a sufficiently large solution of the conic
cannot give a zero or repeated member in the three-root construction.
-/

namespace D18

private theorem nonnegNorm (x : R) : 0 ≤ norm x := by
  unfold norm
  linarith [sq_nonneg x.re, sq_nonneg x.im]

private theorem subNorm (x y : R) : norm (x-y) ≤ 2*(norm x + norm y) := by
  simp only [norm, R.sub_re, R.sub_im]
  linarith [sq_nonneg (x.re + y.re), sq_nonneg (x.im + y.im)]

private theorem squareNorm (x : R) : norm x ≤ norm (x*x) := by
  rw [norm_mul]
  have h := nonnegNorm x
  rcases eq_or_lt_of_le h with e | e
  · rw [← e]; decide
  · exact le_mul_of_one_le_right h (by omega)

/-- On the conic, one small squared coordinate bounds both coordinates. -/
private theorem conicNorm {x y L : R} (hq : x*x+x*y+y*y = L) :
    norm x + norm y ≤ 16*(norm L + norm (x*x)) := by
  have e : (2*y+x)*(2*y+x) = 4*L - 3*(x*x) := by rw [← hq]; ring
  have h := squareNorm (2*y+x)
  rw [e] at h
  have h1 := subNorm (4*L) (3*(x*x))
  have h2 := subNorm (2*y+x) x
  rw [norm_mul 4, norm_mul 3, show norm 4 = 16 by decide, show norm 3 = 9 by decide] at h1
  rw [add_sub_cancel_right, norm_mul 2, show norm 2 = 4 by decide] at h2
  linarith [squareNorm x, nonnegNorm (x*x)]

/-- When two squared coordinates coincide the conic takes value `x²` or `3x²`. -/
private theorem collisionNorm {x y L : R} (hq : x*x+x*y+y*y = L)
    (he : x*x = y*y) : norm (x*x) ≤ norm L := by
  have hz : (x-y)*(x+y) = 0 := by linear_combination he
  rcases mul_eq_zero.mp hz with hz | hz
  · have hy : y = x := (sub_eq_zero.mp hz).symm
    have e : L = 3*(x*x) := by rw [← hq, hy]; ring
    rw [e, norm_mul 3, show norm 3 = 9 by decide]
    linarith [nonnegNorm (x*x)]
  · have hy : y = -x := by linear_combination hz
    have e : L = x*x := by rw [← hq, hy]; ring
    rw [e]

/-- Every failure of nonzero, distinct members forces a uniform bound
on the two conic coordinates. -/
theorem degenerate_bound {n a b c d x y L : R} (ha : a ≠ 0)
    (hx : x*x = a*b+n) (hy : y*y = a*c+n) (hz : (x+y)*(x+y) = a*d+n)
    (hq : x*x+x*y+y*y = L) (h : ¬ Valid a b c d) :
    norm x + norm y ≤ 1000*(norm L + norm (a*a+n) + norm n + 1) := by
  have hq' : y*y+y*x+x*x = L := by rw [← hq]; ring
  have hqx : x*x+x*(-(x+y))+(-(x+y))*(-(x+y)) = L := by rw [← hq]; ring
  have hqy : y*y+y*(-(x+y))+(-(x+y))*(-(x+y)) = L := by rw [← hq]; ring
  have hqz : (x+y)*(x+y)+(x+y)*(-x)+(-x)*(-x) = L := by rw [← hq]; ring
  have bx := conicNorm hq
  have by' := conicNorm hq'
  have bz : norm x + norm y ≤ 48*(norm L + norm ((x+y)*(x+y))) := by
    have f := conicNorm hqz
    have e : norm (-x) = norm x := by simp [norm]
    rw [e] at f
    have g := subNorm (x+y) x
    rw [add_sub_cancel_left] at g
    linarith [nonnegNorm (x+y)]
  have l0 := nonnegNorm L
  have n0 := nonnegNorm n
  have a0 := nonnegNorm (a*a+n)
  by_contra hb
  apply h
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    rw [e, mul_zero, zero_add] at hx
    rw [hx] at bx
    omega
  · intro e
    rw [e, mul_zero, zero_add] at hy
    rw [hy] at by'
    omega
  · intro e
    rw [e, mul_zero, zero_add] at hz
    rw [hz] at bz
    omega
  · intro e
    rw [← e] at hx
    rw [hx] at bx
    omega
  · intro e
    rw [← e] at hy
    rw [hy] at by'
    omega
  · intro e
    rw [← e] at hz
    rw [hz] at bz
    omega
  · intro e
    have f := collisionNorm hq (by rw [hx, hy, e])
    omega
  · intro e
    have f := collisionNorm hqx (by rw [neg_mul_neg, hx, hz, e])
    omega
  · intro e
    have f := collisionNorm hqy (by rw [neg_mul_neg, hy, hz, e])
    omega

end D18

end

/-! ## Orbit -/
section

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

end

/-! ## ConicSearch -/
section

/-! # A total decision procedure for the exceptional conic

A finite test using an integral descent and exact arithmetic. Neither
the real-closed-field argument nor the S-unit bounds are used here.
-/
namespace D18

local instance (a m : R) : Decidable (a ∣ m) :=
  decidable_of_iff _ (dvd_iff_ringQuotient a m).symm

local instance (m a : R) (p : R × R) : Decidable (Seed m a p) := by
  unfold Seed
  infer_instance

def HasConic (n : R) : Prop := ∃ a b c d, ConicWitness n a b c d

theorem HasConic.exists_quad {n : R} (h : HasConic n) : ∃ a b c d, Quad n a b c d := by
  obtain ⟨a,b,c,d,hc⟩ := h
  exact ⟨a,b,c,d,hc.quad⟩

theorem HasConic.four_dvd {n : R} (h : HasConic n) : (4 : R) ∣ n := by
  obtain ⟨_,_,_,_,_,_,_,_,hq,_⟩ := h
  exact conic_four_dvd hq

theorem HasConic.unbounded {n : R} (h : HasConic n) (H : ℤ) :
    ∃ a b c d, ConicWitness n a b c d ∧ (H < norm b ∨ H < norm c) := by
  obtain ⟨m,rfl⟩ := h.four_dvd
  obtain ⟨a,b,c,d,hc⟩ := h
  obtain ⟨p,hp⟩ := hc.seed
  exact ⟨a,hp.unbounded H⟩

theorem residual_no_conic {n : R} (hn : ResidualInput n) : ¬ HasConic n := by
  rintro ⟨_,_,_,_,_,_,_,_,hq,hx,hy,_⟩
  exact hn.no_conic hq hx hy

theorem zero_hasConic : HasConic 0 := by
  refine ⟨49,9,25,64,?_,21,35,15,?_⟩
  · unfold Valid
    decide
  · decide

private def limit (m a : R) := (5 * (norm (a*a+3*m)+1)).toNat

/-- Finite search for seeds with fixed parameter n = 4m. -/
def seedSearch (m : R) : Bool :=
  (divisorList (3*(4*m)*(4*m))).any fun a =>
    let pts := disk (limit m a)
    pts.any fun x => pts.any fun y => decide (Seed m a (x,y))

private theorem nnNorm (x : R) : 0 ≤ norm x := by
  unfold norm
  nlinarith [sq_nonneg x.re, sq_nonneg x.im]

theorem seedSearch_iff {m : R} (h : 4*m ≠ 0) :
    seedSearch m = true ↔ HasConic (4*m) := by
  have hn : 3*(4*m)*(4*m) ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) h) h
  simp only [seedSearch, List.any_eq_true, mem_divisorList hn, mem_disk,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a,_,x,_,y,_,hs⟩
    obtain ⟨b,c,d,hc,_⟩ := hs.unbounded 0
    exact ⟨a,b,c,d,hc⟩
  · rintro ⟨a,b,c,d,hc⟩
    obtain ⟨p,hp⟩ := hc.seed
    obtain ⟨x,y,hs,hb⟩ := hp.small
    have := nnNorm x
    have := nnNorm y
    refine ⟨a,hp.pivot,x,?_,y,?_,hs⟩ <;> unfold limit <;> omega

/-- Test the exact exceptional family of the manuscript for any parameter.
Zero has an explicit witness. Odd coordinates after division by 4 allow
a quick rejection. -/
def conicSearch (n : R) : Bool :=
  if n = 0 then true else
  if (4 : R) ∣ n then
    let m := ringQuotient n 4
    if m.re % 2 = 1 ∧ m.im % 2 = 1 then false else seedSearch m
  else false

theorem conicSearch_iff (n : R) : conicSearch n = true ↔ HasConic n := by
  unfold conicSearch
  by_cases hn : n = 0
  · subst n
    simp [zero_hasConic]
  rw [if_neg hn]
  by_cases hd : (4 : R) ∣ n
  · rw [if_pos hd]
    obtain ⟨m,rfl⟩ := hd
    rw [ringQuotient_mul (by decide : (4 : R) ≠ 0)]
    dsimp only
    split
    · rename_i hodd
      refine iff_of_false (by decide) ?_
      rintro ⟨a,b,c,d,hc⟩
      obtain ⟨⟨x,y⟩,hp⟩ := hc.seed
      obtain ⟨_,_,_,_,hx,hy,_⟩ := hp.entries
      exact conic_odd_odd hodd.1 hodd.2 hp.2.2.1 hx hy
    · exact seedSearch_iff hn
  · rw [if_neg hd]
    exact iff_of_false (by decide) (fun hc => hd hc.four_dvd)

end D18

end

/-! ## Bounds -/
section

/-! # The logical interface to the height argument

The three estimates in this file are predicates. They are hypotheses of
the conditional theorem, never axioms. Norm bounds here are squared radii.
-/
namespace D18

def HasQuad (n : R) : Prop := ∃ a b c d, Quad n a b c d

def Sorted (a b c d : R) : Prop :=
  norm a ≤ norm b ∧ norm b ≤ norm c ∧ norm c ≤ norm d

private theorem cmp12 {n a b c d : R} (h : Quad n a b c d) :
    Quad n b a c d := by
  simpa only [Quad, Valid, mul_comm, ne_comm, and_comm, and_left_comm, and_assoc] using h

private theorem cmp23 {n a b c d : R} (h : Quad n a b c d) :
    Quad n a c b d := by
  simpa only [Quad, Valid, mul_comm, ne_comm, and_comm, and_left_comm, and_assoc] using h

private theorem cmp34 {n a b c d : R} (h : Quad n a b c d) :
    Quad n a b d c := by
  simpa only [Quad, Valid, mul_comm, ne_comm, and_comm, and_left_comm, and_assoc] using h

private theorem finishSort {n a b c d : R} (h : Quad n a b c d)
    (ac : norm a ≤ norm c) (bc : norm b ≤ norm c) (cd : norm c ≤ norm d) :
    ∃ a b c d, Quad n a b c d ∧ Sorted a b c d := by
  rcases le_total (norm a) (norm b) with ab|ba
  · exact ⟨a,b,c,d,h,ab,bc,cd⟩
  · exact ⟨b,a,c,d,cmp12 h,ba,ac,cd⟩

private theorem insertThird {n a b c d : R} (h : Quad n a b c d)
    (ab : norm a ≤ norm b) (bd : norm b ≤ norm d) (cd : norm c ≤ norm d) :
    ∃ a b c d, Quad n a b c d ∧ Sorted a b c d := by
  rcases le_total (norm b) (norm c) with bc|cb
  · exact finishSort h (ab.trans bc) bc cd
  · exact finishSort (cmp23 h) ab cb bd

private theorem lastFixed {n a b c d : R} (h : Quad n a b c d)
    (ad : norm a ≤ norm d) (bd : norm b ≤ norm d) (cd : norm c ≤ norm d) :
    ∃ a b c d, Quad n a b c d ∧ Sorted a b c d := by
  rcases le_total (norm a) (norm b) with ab|ba
  · exact insertThird h ab bd cd
  · exact insertThird (cmp12 h) ba ad cd

private theorem firstThree {n a b c d : R} (h : Quad n a b c d)
    (ac : norm a ≤ norm c) (bc : norm b ≤ norm c) :
    ∃ a b c d, Quad n a b c d ∧ Sorted a b c d := by
  rcases le_total (norm c) (norm d) with cd|dc
  · exact lastFixed h (ac.trans cd) (bc.trans cd) cd
  · exact lastFixed (cmp34 h) ac bc dc

private theorem firstTwo {n a b c d : R} (h : Quad n a b c d)
    (ab : norm a ≤ norm b) :
    ∃ a b c d, Quad n a b c d ∧ Sorted a b c d := by
  rcases le_total (norm b) (norm c) with bc|cb
  · exact firstThree h (ab.trans bc) bc
  · exact firstThree (cmp23 h) ab cb

theorem HasQuad.sorted {n : R} (h : HasQuad n) :
    ∃ a b c d, Quad n a b c d ∧ Sorted a b c d := by
  obtain ⟨a,b,c,d,hq⟩ := h
  rcases le_total (norm a) (norm b) with ab|ba
  · exact firstTwo hq ab
  · exact firstTwo (cmp12 hq) ba

/-- Part I, stated for a fixed input with threshold T and exponent M. -/
def PowerBound (n : R) (T M : ℕ) : Prop :=
  ∀ a b c d, Quad n a b c d → Sorted a b c d →
    (T : ℤ) < norm c → norm d ≤ norm c ^ M

/-- Part II, in its specialization to inputs having no conic witness. -/
def DescentBound (n : R) (M H : ℕ) : Prop :=
  ¬ Square n → ¬ HasConic n →
    ∀ a b c d, Quad n a b c d → Sorted a b c d →
      norm d ≤ norm c ^ M → norm c ≤ H

/-- Upper bound for all extensions of the finite list of first triples. -/
def ExtensionBound (n : R) (C N : ℕ) : Prop :=
  ∀ a b c d, Quad n a b c d → Sorted a b c d → norm c ≤ C → norm d ≤ N

theorem assemble_bound {n : R} {T M H N : ℕ}
    (hn : ¬ Square n) (hc : ¬ HasConic n)
    (power : PowerBound n T M) (descent : DescentBound n M H)
    (extend : ExtensionBound n (max T H) N) (hex : HasQuad n) :
    BoundedQuad n N := by
  obtain ⟨a,b,c,d,hq,hs⟩ := hex.sorted
  have hc' : norm c ≤ (↑(max T H) : ℤ) := by
    rcases le_or_gt (norm c) (T : ℤ) with h|h
    · omega
    · have hsmall := descent hn hc a b c d hq hs (power a b c d hq hs h)
      omega
  have hd := extend a b c d hq hs hc'
  obtain ⟨hab,hbc,hcd⟩ := hs
  exact ⟨a,b,c,d,hab.trans (hbc.trans (hcd.trans hd)),hbc.trans (hcd.trans hd),
    hcd.trans hd,hd,hq⟩

theorem residual_search_iff {n : R} {T M H N : ℕ} (h : ResidualInput n)
    (power : PowerBound n T M) (descent : DescentBound n M H)
    (extend : ExtensionBound n (max T H) N) :
    search n N = true ↔ HasQuad n :=
  search_iff_of_bound n N
    (assemble_bound h.not_square (residual_no_conic h) power descent extend)

end D18

end

/-! ## Classification -/
section

/-!
# Unconditional classification outside the residual set

The executable partial classifier reports 'none' for an inconclusive
bounded search. The final theorem makes the additional height hypotheses
required to turn that case into a proof of nonexistence explicit.
-/

namespace D18

theorem HasQuad.admissible {n : R} (h : HasQuad n) : Admissible n := by
  obtain ⟨_,_,_,_,hq⟩ := h
  exact hq.admissible

/-- Global existence is equivalent to the two modular tests away from
the three residual progressions and the five isolated values. -/
theorem outside_residual_iff {n : R} (hr : ¬ ResidualInput n) :
    HasQuad n ↔ Admissible n := by
  refine ⟨HasQuad.admissible, ?_⟩
  intro ha
  by_cases hn : Square n
  · exact square_exists hn
  obtain ⟨p,a,r,b,ht,he,hb⟩ := table_cover ha hr
  obtain ⟨hp,hpa⟩ := table_ne ht
  rcases regular_or_collision hp hpa he hb hn with hq | hc
  · exact ⟨_,_,_,_,hq⟩
  · exact collision_resolved ht hc ha hr

/-- An exact criterion for every input. Only the residual case retains
three unbounded variables. Each individual list is effectively finite. -/
theorem global_iff (n : R) :
    HasQuad n ↔ Admissible n ∧
      (¬ ResidualInput n ∨ ∃ x y t : R, n ∈ generate x y t) := by
  refine ⟨fun h => ⟨h.admissible, Or.inr ((exists_quad_iff_generate n).mp h)⟩, ?_⟩
  rintro ⟨ha, hr | hg⟩
  · exact (outside_residual_iff hr).mpr ha
  · exact (exists_quad_iff_generate n).mpr hg

/-- Three possible results. 'none' certifies only the absence of a witness
inside the supplied norm disk. -/
def classify (n : R) (N : ℕ) : Option Bool :=
  if ¬ Admissible n then some false
  else if ¬ ResidualInput n then some true
  else if search n N then some true else none

theorem classify_yes {n : R} {N : ℕ} (h : classify n N = some true) :
    HasQuad n := by
  unfold classify at h
  split at h
  · contradiction
  · rename_i h₁
    split at h
    · rename_i h₂
      exact (outside_residual_iff h₂).mpr (of_not_not h₁)
    · split at h
      · rename_i h₃
        exact ((search_iff n N).mp h₃).exists_quad
      · contradiction

theorem classify_no {n : R} {N : ℕ} (h : classify n N = some false) :
    ¬ HasQuad n := by
  by_cases ha : Admissible n
  · unfold classify at h
    simp only [not_true_eq_false, ha, if_false] at h
    split at h
    · contradiction
    · split at h <;> contradiction
  exact fun hp => ha hp.admissible

theorem classify_unknown_iff (n : R) (N : ℕ) :
    classify n N = none ↔ Admissible n ∧ ResidualInput n ∧ ¬ BoundedQuad n N := by
  by_cases ha : Admissible n
  · by_cases hr : ResidualInput n
    · simp [classify, ha, hr, search_iff]
    · simp [classify, ha, hr]
  · simp [classify, ha]

/-- For any supplied norm cutoff, its negative result is valid for residual
inputs if the three height statements below have been established. -/
theorem complete_with_estimates (n : R) (T M H N : ℕ)
    (bounds : ResidualInput n →
      PowerBound n T M ∧ DescentBound n M H ∧ ExtensionBound n (max T H) N) :
    classify n N = some true ↔ HasQuad n := by
  refine ⟨classify_yes, fun h => ?_⟩
  have ha := h.admissible
  by_cases hr : ResidualInput n
  · obtain ⟨hp,hd,he⟩ := bounds hr
    have hs := (residual_search_iff hr hp hd he).mpr h
    simp [classify, ha, hr, hs]
  · simp [classify, ha, hr]

end D18

end

/-! ## D18 -/
section

/-! # Problem 1.8 — public interface and checked examples -/
namespace D18

/-- The example printed on page 2, using the three roots at the unit. -/
theorem first_example :
    Quad 8 1 ⟨-183,-100⟩ ⟨-36,160⟩ ⟨209,-60⟩ := by
  have hw : ConicWitness 8 1 ⟨-183,-100⟩ ⟨-36,160⟩ ⟨209,-60⟩ := by
    refine ⟨?_,⟨5,-10⟩,⟨10,8⟩,⟨214,-60⟩,?_⟩
    · unfold Valid
      decide
    · decide
  exact hw.quad

/-- One successful residual input, by explicit witness. -/
theorem residual_example : Quad ⟨5,6⟩ ⟨3,1⟩ ⟨0,-2⟩ ⟨9,-1⟩ ⟨15,-7⟩ := by
  refine ⟨?_, ⟨3,?_⟩, ⟨⟨6,1⟩,?_⟩, ⟨8,?_⟩, ⟨⟨3,-2⟩,?_⟩,
    ⟨⟨3,-4⟩,?_⟩, ⟨⟨12,-3⟩,?_⟩⟩
  · unfold Valid
    decide
  all_goals decide

theorem small_disk_empty : ¬ BoundedQuad 2 3 := by
  rw [← search_iff]
  decide

theorem next_disk_nonempty : BoundedQuad 2 4 := (search_iff _ _).mp (by decide)

end D18

end

/-! ## Window -/
section

/-!
# An effective bound when the three largest entries are comparable

All inequalities use the integral squared norm. The two applications of
discreteness below concern first the regular extension of the last three
entries and then a square root of the product of the outer two entries.
-/

namespace D18.Window

private theorem nonneg (x : R) : 0 ≤ norm x := by
  unfold norm
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by decide) (sq_nonneg _))

private theorem pos {x : R} (hx : x ≠ 0) : 0 < norm x :=
  lt_of_le_of_ne (nonneg x) (Ne.symm (mt (norm_eq_zero_iff x).mp hx))

private theorem nadd (x y : R) : norm (x+y) ≤ 2*norm x+2*norm y := by
  simp only [norm, R.add_re, R.add_im]
  linarith [sq_nonneg (x.re-y.re), sq_nonneg (x.im-y.im)]

private theorem nsub (x y : R) : norm (x-y) ≤ 2*norm x+2*norm y := by
  simp only [norm, R.sub_re, R.sub_im]
  linarith [sq_nonneg (x.re+y.re), sq_nonneg (x.im+y.im)]

private theorem nsum (x y : R) :
    norm (x+y) + norm (x-y) = 2*norm x + 2*norm y := by
  simp only [norm, R.add_re, R.add_im, R.sub_re, R.sub_im]
  ring

private theorem nsq (x : R) : norm (x^2) = norm x ^ 2 := by
  rw [sq, norm_mul, sq]

/-- If two squares differ, at least one of the linear factors has norm
at least that of the first root, and the other has norm at least one. -/
private theorem square_eq {x y : R} (h : norm (x^2-y^2) < norm x) : x^2 = y^2 := by
  by_contra he
  have hp := sub_ne_zero.mpr he
  rw [sq_sub_sq, mul_ne_zero_iff] at hp
  rw [sq_sub_sq, norm_mul] at h
  have hp₁ : 1 ≤ norm (x+y) := pos hp.1
  have hp₂ : 1 ≤ norm (x-y) := pos hp.2
  linarith only [h, nsum x y, nonneg y,
    le_mul_of_one_le_left (nonneg (x-y)) hp₁,
    le_mul_of_one_le_right (nonneg (x+y)) hp₂]

private theorem root_lower {p q n z : R} (hp : 0 < norm p)
    (hq : 4*norm n ≤ norm q) (hz : z^2 = p*q+n) :
    norm p * norm q ≤ 4*norm z ^ 2 := by
  have hl := nsub (z^2) n
  rw [show z^2-n = p*q by rw [hz, add_sub_cancel_right], norm_mul, nsq] at hl
  linarith only [hl, hq, le_mul_of_one_le_left (nonneg q) (show 1 ≤ norm p from hp)]

private theorem defect_upper {b c d n : R} (hbc : norm b ≤ norm c)
    (hcd : norm c ≤ norm d) (hd : 0 < norm d) (hn : norm n ≤ norm d) :
    norm (n^2*((d-b-c)^2-4*b*c-4*n)) ≤ 500 * norm n ^ 2 * norm d ^ 2 := by
  have hs : norm (d-b-c) ≤ 10*norm d := by
    linarith only [nsub (d-b) c, nsub d b, hbc, hcd]
  have hbc' : norm b * norm c ≤ norm d ^ 2 := by
    rw [sq]
    exact mul_le_mul (hbc.trans hcd) hcd (nonneg _) hd.le
  have hn' : norm n ≤ norm d ^ 2 := by
    rw [sq]
    exact hn.trans (le_mul_of_one_le_right hd.le (show 1 ≤ norm d from hd))
  have h₁ := nsub ((d-b-c)^2-4*b*c) (4*n)
  have h₂ := nsub ((d-b-c)^2) (4*b*c)
  rw [norm_mul, show norm 4 = 16 by decide] at h₁
  rw [nsq, norm_mul, norm_mul, show norm 4 = 16 by decide] at h₂
  rw [norm_mul, nsq]
  calc
    _ ≤ norm n ^ 2 * (500 * norm d ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [h₁, h₂, pow_le_pow_left₀ (nonneg _) hs 2, hbc', hn', sq_nonneg (norm d)]
    _ = _ := by ring

private theorem extension_lower {b c d n : R} (hb : 0 < norm b)
    (hbc : norm b ≤ norm c) (hcd : norm c ≤ norm d) (hc : 10*norm n ≤ norm c) :
    norm b * norm c * norm d ≤ norm (n*(b+c+d)+2*b*c*d) := by
  have hs : norm (b+c+d) ≤ 10*norm d := by
    linarith only [nadd (b+c) d, nadd b c, hbc, hcd]
  have hu : norm (n*(b+c+d)) ≤ norm b * norm c * norm d := by
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_left hs (nonneg n),
      mul_le_mul_of_nonneg_right hc (nonneg d),
      mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (nonneg c) (show 1 ≤ norm b from hb)) (nonneg d)]
  have he := nsub (n*(b+c+d)+2*b*c*d) (n*(b+c+d))
  rw [add_sub_cancel_left, norm_mul, norm_mul, norm_mul, show norm 2 = 4 by decide] at he
  linarith only [he, hu]

private theorem regular_tail {n b c d t u v : R} {K : ℤ}
    (hn : n ≠ 0) (hb : 0 < norm b) (hbc : norm b ≤ norm c) (hcd : norm c ≤ norm d)
    (hd : norm d ≤ K * norm b) (hc : 10*norm n ≤ norm c)
    (hl : 500 * K * norm n ^ 2 < norm c)
    (ht : t^2 = b*c+n) (hu : u^2 = b*d+n) (hv : v^2 = c*d+n) :
    ∃ h : R, h^2 = b*c+n ∧ d = b+c+2*h := by
  have hd' := hb.trans_le (hbc.trans hcd)
  have hs : (n*(b+c+d)+2*b*c*d)^2 = (2*t*u*v)^2 := by
    apply square_eq
    rw [sq_sub_sq, extension_product ht hu hv]
    refine lt_of_le_of_lt (defect_upper hbc hcd hd' (by linarith [nonneg n])) ?_
    apply lt_of_lt_of_le _ (extension_lower hb hbc hcd hc)
    linarith only [mul_lt_mul_of_pos_right hl (mul_pos hb hd'),
      mul_le_mul_of_nonneg_left hd (mul_nonneg (sq_nonneg (norm n)) hd'.le)]
  have he : n^2*((d-b-c)^2-4*b*c-4*n) = 0 := by
    rw [← extension_product ht hu hv, ← sq_sub_sq, hs, sub_self]
  have hz := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hn)
  have hf : (d-b-c-2*t)*(d-b-c+2*t) = 0 := by linear_combination hz - 4*ht
  rcases mul_eq_zero.mp hf with h|h
  · exact ⟨t, ht, by linear_combination h⟩
  · exact ⟨-t, by rw [neg_sq, ht], by linear_combination h⟩

/-- Reverse a root if necessary so that the sum is the larger factor. -/
private theorem choose_sign {n a b : R} (h : Square (a*b+n)) (y w : R) :
    ∃ x : R, x^2 = a*b+n ∧ norm w ≤ norm (x*y+w) := by
  obtain ⟨x, hx⟩ := h
  rw [← sq] at hx
  rcases le_or_gt (norm w) (norm (x*y+w)) with he|he
  · exact ⟨x,hx,he⟩
  refine ⟨-x, by rw [neg_sq, hx], ?_⟩
  rw [neg_mul, add_comm, ← sub_eq_add_neg]
  rw [add_comm] at he
  linarith only [he, nsum w (x*y), nonneg (x*y)]

private theorem cross_upper {n a b c x y h : R} (ha : 0 < norm a)
    (hab : norm a ≤ norm b) (hbc : norm b ≤ norm c) (hc : norm n ≤ norm c)
    (hx : x^2 = a*b+n) (hy : y^2 = a*c+n) (hh : h^2 = b*c+n)
    (hs : norm (a*h) ≤ norm (x*y+a*h)) :
    norm (x*y-a*h) * norm h ≤ 22 * norm n * norm c := by
  have he : norm (a*(b+c-a)+n) ≤ 22 * norm a * norm c := by
    have hu : norm (b+c-a) ≤ 10*norm c := by
      linarith only [nsub (b+c) a, nadd b c, hab, hbc]
    have hn := nadd (a*(b+c-a)) n
    rw [norm_mul] at hn
    linarith only [hn, mul_le_mul_of_nonneg_left hu ha.le, hc,
      le_mul_of_one_le_left (nonneg c) (show 1 ≤ norm a from ha)]
  have heq : norm (x*y-a*h) * norm (x*y+a*h) =
      norm n * norm (a*(b+c-a)+n) := by
    rw [← norm_mul, mul_comm, ← sq_sub_sq, mul_pow (a : R), regular_difference hx hy hh, norm_mul]
  have hl := mul_le_mul_of_nonneg_left hs (nonneg (x*y-a*h))
  rw [norm_mul a h] at hl
  apply le_of_mul_le_mul_left _ ha
  linarith only [hl, heq, mul_le_mul_of_nonneg_left he (nonneg n)]

private theorem cross_sq_bound {n a b c x y h : R} {K : ℤ}
    (hb : 0 < norm b) (hbc : norm b ≤ norm c) (hc : 4*norm n ≤ norm c)
    (hk : norm c ≤ K * norm b) (hh : h^2 = b*c+n)
    (hu : norm (x*y-a*h) * norm h ≤ 22 * norm n * norm c) :
    norm (x*y-a*h)^2 ≤ 1936 * K * norm n^2 := by
  have hc' := hb.trans_le hbc
  have hl := root_lower hb hc hh
  have hu' := pow_le_pow_left₀ (mul_nonneg (nonneg _) (nonneg _)) hu 2
  apply le_of_mul_le_mul_right _ (mul_pos hb hc')
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (norm (x*y-a*h))), hu',
    mul_le_mul_of_nonneg_left hk (mul_nonneg (sq_nonneg (norm n)) hc'.le)]

private theorem root_sum {n a b c d x y h z : R} {K : ℤ}
    (ha : 0 < norm a) (hcd : norm c ≤ norm d) (hc : 4*norm n ≤ norm c)
    (hk : 1 ≤ K) (hl : 1000000 * K * norm n^2 < norm c)
    (hd : d = b+c+2*h) (hx : x^2 = a*b+n) (hy : y^2 = a*c+n)
    (hz : z^2 = a*d+n) (hu : norm (x*y-a*h)^2 ≤ 1936 * K * norm n^2) :
    (x+y)^2 = a*d+n := by
  have he : z^2-(x+y)^2 = -(2*(x*y-a*h)+n) := by
    linear_combination hz - hx - hy + a*hd
  have hn : norm (z^2-(x+y)^2) ≤ 8*norm (x*y-a*h)+2*norm n := by
    have hneg (w : R) : norm (-w) = norm w := by simp [norm]
    rw [he, hneg]
    have h' := nadd (2*(x*y-a*h)) n
    rw [norm_mul, show norm 2 = 4 by decide] at h'
    linarith only [h']
  have hlo := root_lower ha (hc.trans hcd) hz
  have hs : norm (z^2-(x+y)^2) < norm z := by
    by_contra! hle
    have h₁ := pow_le_pow_left₀ (nonneg z) (hle.trans hn) 2
    linarith only [hu, hl, h₁, hlo, hcd, sq_nonneg (norm n),
      sq_nonneg (8*norm (x*y-a*h)-2*norm n),
      le_mul_of_one_le_left (sq_nonneg (norm n)) hk,
      le_mul_of_one_le_left (nonneg d) (show 1 ≤ norm a from ha)]
  exact (square_eq hs).symm.trans hz

private theorem conic_of_root_sum {n a b c d x y h : R}
    (hn : n ≠ 0) (hv : Valid a b c d) (hh : h^2 = b*c+n) (hd : d = b+c+2*h)
    (hx : x^2 = a*b+n) (hy : y^2 = a*c+n) (hz : (x+y)^2 = a*d+n) :
    ConicWitness n a b c d := by
  have he : 2*a*h = 2*x*y+n := by linear_combination hx + hy - hz - a*hd
  refine ⟨hv, x, y, h, ?_, by rw [← sq, hx], by rw [← sq, hy], by rw [← sq, hz], he⟩
  have hs : 4*a^2*(b*c+n) = 4*(a*b+n)*(a*c+n) + 4*n*x*y + n^2 := by
    rw [← hh, ← hx, ← hy]
    linear_combination (2*a*h+2*x*y+n)*he
  apply mul_left_cancel₀ hn
  linear_combination -hs + 4*n*hx + 4*n*hy

/-- Above the cutoff the given quadruple itself admits a conic witness.
No nonsquareness hypothesis on the parameter is needed here. -/
theorem conic_of_large {n a b c d : R} {K : ℤ}
    (hn : n ≠ 0) (hq : Quad n a b c d) (hs : Sorted a b c d)
    (hd : norm d ≤ K * norm b) (hl : 1000000 * K * norm n ^ 2 < norm c) :
    ConicWitness n a b c d := by
  obtain ⟨hv, hab', ⟨y,hy⟩, ⟨z,hz⟩, ⟨t,ht⟩, ⟨u,hu⟩, ⟨v,hv'⟩⟩ := hq
  obtain ⟨hab,hbc,hcd⟩ := hs
  rw [← sq] at hy hz ht hu hv'
  have ha := pos hv.1
  have hb := ha.trans_le hab
  have hk : 1 ≤ K := by
    apply le_of_mul_le_mul_right _ hb
    rw [one_mul]
    exact hbc.trans (hcd.trans hd)
  have he : norm n ≤ K * norm n ^ 2 := by
    refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) hk)
    rw [sq]
    exact le_mul_of_one_le_right (nonneg _) (show 1 ≤ norm n from pos hn)
  have hc : 10*norm n ≤ norm c := by linarith only [he, hl, nonneg n]
  have hc' : 4*norm n ≤ norm c := by linarith only [hc, nonneg n]
  obtain ⟨h,hh,hd'⟩ := regular_tail hn hb hbc hcd hd hc
    (by linarith only [he, hl, nonneg n]) ht hu hv'
  obtain ⟨x,hx,hs⟩ := choose_sign hab' y (a*h)
  have hu' := cross_upper ha hab hbc (by linarith only [hc, nonneg n]) hx hy hh hs
  have hs' := cross_sq_bound hb hbc hc' (hcd.trans hd) hh hu'
  exact conic_of_root_sum hn hv hh hd' hx hy (root_sum ha hcd hc' hk hl hd' hx hy hz hs')

/-- Effective cutoff for the bounded-ratio case outside the conic. -/
theorem bound {n a b c d : R} {K : ℤ}
    (hn : n ≠ 0) (hnc : ¬ HasConic n) (hq : Quad n a b c d) (hs : Sorted a b c d)
    (hd : norm d ≤ K * norm b) : norm c ≤ 1000000 * K * norm n ^ 2 := by
  by_contra! hl
  exact hnc ⟨a,b,c,d,conic_of_large hn hq hs hd hl⟩

end D18.Window

end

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

/-! ## Gap -/
section

/-!
# An effective cubic gap

Use the smaller of the two differences of roots for each of the two
smallest entries. Everything is integral, including the error after
the main term is removed. No embeddings or limiting arguments are needed.
-/
namespace D18.Gap
open Power

private theorem not_zero {n : R} (h : ¬ Square n) : n ≠ 0 := by
  rintro rfl
  exact h ⟨0, zero_mul 0⟩

private theorem root_low {p q n z : R} (hp : 0 < norm p)
    (hq : 4*norm n ≤ norm q) (hz : z^2 = p*q+n) :
    norm p * norm q ≤ 4*norm z ^ 2 := by
  have h := sub_norm (z*z) n
  rw [← sq, show z^2-n = p*q by rw [hz, add_sub_cancel_right], norm_mul, sq, norm_mul] at h
  linarith only [h, hq, le_mul_of_one_le_left (nn q) (show 1 ≤ norm p from hp)]

private theorem split_sign (u v : R) :
    ∃ w : R, (w = u ∨ w = -u) ∧ norm v ≤ norm (w+v) := by
  have he : norm (u+v)+norm (-u+v) = 2*norm u + 2*norm v := by
    simp only [norm, R.add_re, R.add_im, R.neg_re, R.neg_im]
    ring
  rcases le_or_gt (norm v) (norm (u+v)) with h|h
  · exact ⟨u,Or.inl rfl,h⟩
  · exact ⟨-u,Or.inr rfl,by linarith [nn u]⟩

private theorem base_estimate {p c d n : R} (hp : 0 < norm p)
    (hpc : norm p ≤ norm c) (hcd : norm c ≤ norm d) (hc : 4*norm n ≤ norm c) :
    norm (p*(c+d-p)+n) ≤ 22*norm p*norm d := by
  have h : norm (c+d-p) ≤ 10*norm d := by
    linarith only [sub_norm (c+d) p, add_norm c d, hpc, hcd]
  have h1 := add_norm (p*(c+d-p)) n
  rw [norm_mul] at h1
  linarith only [h1, mul_le_mul_of_nonneg_left h hp.le, hc, hcd, nn n,
    le_mul_of_one_le_left (nn d) (show 1 ≤ norm p from hp)]

private theorem error_estimate {p c d n s x z : R} (hp : 0 < norm p)
    (hpc : norm p ≤ norm c) (hcd : norm c ≤ norm d) (hc : 4*norm n ≤ norm c)
    (hs : s^2 = p*c+n) (hx : x^2 = p*d+n) (hz : z^2 = c*d+n)
    (hy : norm (p*z) ≤ norm (s*x+p*z)) :
    norm c * norm (s*x-p*z) ^ 2 ≤ 1936 * norm n ^ 2 * norm d := by
  have h1 : norm (s*x-p*z) * norm z ≤ 22*norm n*norm d := by
    have he : (s*x-p*z)*(s*x+p*z) = n*(p*(c+d-p)+n) := by
      rw [mul_comm, ← sq_sub_sq, mul_pow p z]
      exact regular_difference hs hx hz
    have h := mul_le_mul_of_nonneg_left hy (nn (s*x-p*z))
    rw [norm_mul p z, ← norm_mul (s*x-p*z) (s*x+p*z), he, norm_mul] at h
    apply le_of_mul_le_mul_left _ hp
    linarith only [h, mul_le_mul_of_nonneg_left (base_estimate hp hpc hcd hc) (nn n)]
  have h2 := root_low (hp.trans_le hpc) (hc.trans hcd) hz
  have h3 := pow_le_pow_left₀ (mul_nonneg (nn _) (nn _)) h1 2
  apply le_of_mul_le_mul_right _ (hp.trans_le (hpc.trans hcd))
  linarith only [h3, mul_le_mul_of_nonneg_right h2 (sq_nonneg (norm (s*x-p*z)))]

/-- Retain the gap X and the integral error e for the chosen signs. -/
private theorem choose_gap {p c d n z : R} (hp : 0 < norm p)
    (hpc : norm p ≤ norm c) (hcd : norm c ≤ norm d) (hc : 4*norm n ≤ norm c)
    (hs : Square (p*c+n)) (hx : Square (p*d+n)) (hz : z^2 = c*d+n) :
    ∃ X e : R, p*(2*z*X) = p*n*(c+d-p)+n^2-X^2 ∧
      e = 2*z*X - n*(c+d-p) ∧ norm p * norm c * norm e ≤ 3874 * norm n ^ 2 * norm d := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨x,hx⟩ := hx
  rw [← sq] at hs hx
  obtain ⟨w, hw, hw'⟩ := split_sign (s*x) (p*z)
  obtain ⟨t, ht, ht'⟩ : ∃ t : R, t^2 = p*c+n ∧ w = t*x := by
    rcases hw with h | h
    · exact ⟨s,hs,h⟩
    · exact ⟨-s,by rw [neg_sq,hs],by rw [h,neg_mul]⟩
  rw [ht'] at hw'
  let X := t*x-p*z
  let e := 2*z*X-n*(c+d-p)
  have he : p*(2*z*X) = p*n*(c+d-p)+n^2-X^2 := gap_identity ht hx hz
  refine ⟨X,e,he,rfl,?_⟩
  have hpe : p*e = n^2-X^2 := by unfold e; linear_combination he
  have h := sub_norm (n^2) (X^2)
  rw [← hpe, norm_mul, sq, sq, norm_mul, norm_mul] at h
  have hh : norm c * norm X ^ 2 ≤ 1936 * norm n ^ 2 * norm d :=
    error_estimate hp hpc hcd hc ht hx hz hw'
  linarith only [mul_le_mul_of_nonneg_left h (nn c), hh,
    mul_le_mul_of_nonneg_left hcd (sq_nonneg (norm n))]

private theorem distinct {n a b c d X Y z : R} (hn : ¬ Square n) (ha : a ≠ 0)
    (hab : a ≠ b) (hcb : c ≠ b) (hr : Square (a*b+n)) (hs : Square (a*c+n))
    (hy : Square (b*d+n))
    (he : a*(2*z*X) = a*n*(c+d-a)+n^2-X^2)
    (hf : b*(2*z*Y) = b*n*(c+d-b)+n^2-Y^2) : X ≠ Y := by
  rintro rfl
  obtain ⟨r, hr⟩ := hr
  obtain ⟨s, hs⟩ := hs
  obtain ⟨y, hy⟩ := hy
  have hX := gap_coincidence hab he hf
  have hr0 : r = 0 := by
    by_contra hrne
    exact hn (clear_square (u := X) hrne (by rw [← sq, hr, hX]))
  have habn : a*b+n = 0 := by rw [← hr, hr0, zero_mul]
  have hX0 : X = 0 := by
    by_contra hnz
    apply pow_ne_zero 2 hnz
    rw [hX, habn, mul_zero]
  rw [hX0] at he
  have hsum : c+d-a-b = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero ha (not_zero hn))
    rw [mul_zero]
    linear_combination -he - n * habn
  have hsne : s ≠ 0 := by
    intro hs0
    rw [hs0] at hs
    apply mul_ne_zero ha (sub_ne_zero.mpr hcb)
    linear_combination -hs - habn
  apply hn
  apply clear_square (u := a*y) hsne
  rw [← sq, mul_pow, sq y, hs, hy]
  linear_combination (a*d-n) * habn - a*n * hsum

private theorem compare {a b c d n X Y e f z : R} (hab : norm a ≤ norm b)
    (hne : X ≠ Y) (he : e = 2*z*X - n*(c+d-a)) (hf : f = 2*z*Y - n*(c+d-b)) :
    norm z ≤ 2*norm n*norm b + norm e + norm f := by
  have heq : 2*z*(X-Y) = n*(b-a)+(e-f) := by rw [he,hf]; ring
  have h := add_norm (n*(b-a)) (e-f)
  rw [← heq, norm_mul, norm_mul, norm_mul, show norm 2 = 4 by decide] at h
  have hu : norm (b-a) ≤ 4*norm b := by linarith only [sub_norm b a, hab]
  have hx : 1 ≤ norm (X-Y) := pos (sub_ne_zero.mpr hne)
  linarith only [h, sub_norm e f, mul_le_mul_of_nonneg_left hu (nn n),
    le_mul_of_one_le_right (nn z) hx]

private theorem large_root {n a b c d z : R} (hn : ¬ Square n)
    (hq : Quad n a b c d) (hs : Sorted a b c d) (hc : 4*norm n ≤ norm c)
    (hz : z^2 = c*d+n) (hl : 4*norm n*norm b ≤ norm z) :
    norm a ^ 2 * norm c ^ 3 ≤ 1000000000 * norm n ^ 4 * norm d := by
  obtain ⟨hv,hr,hs',hx,ht,hy,_⟩ := hq
  obtain ⟨hab,hbc,hcd⟩ := hs
  have ha := pos hv.1
  have hb := ha.trans_le hab
  have hc' := hb.trans_le hbc
  obtain ⟨X,e,hX,he,h₁⟩ := choose_gap ha (hab.trans hbc) hcd hc hs' hx hz
  obtain ⟨Y,f,hY,hf,h₂⟩ := choose_gap hb hbc hcd hc ht hy hz
  have hne := distinct hn hv.1 hv.2.2.2.2.1 hv.2.2.2.2.2.2.2.1.symm hr hs' hy hX hY
  have hz' : norm z ≤ 2*(norm e + norm f) := by
    linarith only [compare hab hne he hf, hl]
  have hup : norm a * norm c * norm z ≤ 15496 * norm n ^ 2 * norm d := by
    linarith only [mul_le_mul_of_nonneg_left hz' (mul_pos ha hc').le,
      h₁, h₂, mul_le_mul_of_nonneg_right hab (mul_nonneg (nn c) (nn f))]
  have hh := pow_le_pow_left₀ (mul_nonneg (mul_pos ha hc').le (nn z)) hup 2
  have hd := hc'.trans_le hcd
  have hcd' := root_low hc' (hc.trans hcd) hz
  apply le_of_mul_le_mul_right _ hd
  linarith only [hh, mul_le_mul_of_nonneg_left hcd' (sq_nonneg (norm a * norm c)),
    sq_nonneg (norm n ^ 2 * norm d)]

/-- The gap estimate holds for every individual quadruple outside the conic.
No uniform upper bound, descent principle or unit equation theorem is used. -/
theorem cubic_gap {n a b c d : R} (hn : ¬ Square n)
    (hq : Quad n a b c d) (hs : Sorted a b c d)
    (hc : 64000000 * norm n ^ 4 < norm c) :
    ConicWitness n a b c d ∨
      norm a ^ 2 * norm c ^ 3 ≤ 1000000000 * norm n ^ 4 * norm d := by
  obtain ⟨hab,hbc,hcd⟩ := hs
  have hn' := not_zero hn
  have hn1 : 1 ≤ norm n := pos hn'
  have hc' : 4*norm n ≤ norm c := by
    have hu : norm n ≤ norm n ^ 4 := by
      simpa using pow_le_pow_right₀ hn1 (show 1 ≤ (4 : ℕ) by decide)
    linarith only [hu,hc,hn1]
  obtain ⟨z,hz⟩ := hq.2.2.2.2.2.2
  rw [← sq] at hz
  rcases le_total (4*norm n*norm b) (norm z) with hl | hl
  · exact Or.inr (large_root hn hq ⟨hab,hbc,hcd⟩ hc' hz hl)
  left
  have hb := pos hq.1.2.1
  have hd : norm d ≤ 64*norm n^2 * norm b := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [root_low (hb.trans_le hbc) (hc'.trans hcd) hz,
      pow_le_pow_left₀ (nn _) hl 2, mul_le_mul_of_nonneg_right hbc (nn d)]
  exact Window.conic_of_large hn' hq ⟨hab,hbc,hcd⟩ hd (by linarith only [hc])

def coeff (n : R) : ℤ := 1000000000 * norm n ^ 4

theorem coeff_ge_one {n : R} (hn : ¬ Square n) : 1 ≤ coeff n := by
  have hx : 0 < norm n ^ 4 := pow_pos (pos (not_zero hn)) _
  unfold coeff
  omega

/-- All rational exponents strictly less than 3 are covered by this
integer formulation. For k > 0 its hypothesis on d says D^k C ≤ C^(3k). -/
theorem subcubic {n a b c d : R} (hn : ¬ Square n) (hnc : ¬ HasConic n)
    (hq : Quad n a b c d) (hs : Sorted a b c d) {k : ℕ} (hk : 0 < k)
    (hu : norm d ^ k * norm c ≤ (norm c ^ 3) ^ k) :
    norm c ≤ coeff n ^ k := by
  rcases le_or_gt (norm c) (64000000 * norm n ^ 4) with hc|hc
  · have hc' : norm c ≤ coeff n := by unfold coeff; linarith only [hc, pow_nonneg (nn n) 4]
    exact hc'.trans (by simpa using pow_le_pow_right₀ (coeff_ge_one hn) hk)
  rcases cubic_gap hn hq hs hc with hw|hg
  · exact (hnc ⟨a,b,c,d,hw⟩).elim
  have ha : 1 ≤ norm a ^ 2 := pow_pos (pos hq.1.1) _
  have h3 := pow_nonneg (nn c) 3
  have hh : norm c ^ 3 ≤ coeff n * norm d := (le_mul_of_one_le_left h3 ha).trans hg
  have hi := hu.trans (pow_le_pow_left₀ h3 hh k)
  rw [mul_pow, mul_comm (coeff n ^ k)] at hi
  exact le_of_mul_le_mul_left hi (pow_pos (pos hq.1.2.2.2.1) _)

/-- The complete descent predicate at all natural exponents up to two,
with a concrete cutoff computed solely from the parameter. -/
theorem descent_le_two (n : R) {M : ℕ} (hm : M ≤ 2) :
    DescentBound n M (coeff n).toNat := by
  intro hn hnc a b c d hq hs hd
  have hc : 1 ≤ norm c := pos hq.1.2.2.1
  have hh := hd.trans (pow_le_pow_right₀ hc hm)
  have he : norm d ^ 1 * norm c ≤ (norm c ^ 3) ^ 1 := by
    simpa only [pow_one, pow_succ _ 2] using mul_le_mul_of_nonneg_right hh (nn c)
  have hh' := subcubic hn hnc hq hs (by decide : 0 < 1) he
  rw [pow_one] at hh'
  omega

end D18.Gap

end

/-! ## Defect -/
section

/-!
# Size of the regularity defect

For a fourth entry of sufficiently large norm the quadratic term in `d`
dominates the remaining product. This estimate uses no square hypothesis.
-/

namespace D18.Defect

open Power

def delta (n a b c d : R) : R := n*(a+b-c-d)^2 - 4*(a*b+n)*(c*d+n)

/-- All bounds are on squared complex moduli. -/
theorem lower {n a b c d : R} {H : ℤ} (hn : n ≠ 0)
    (ha : norm a ≤ H) (hb : norm b ≤ H) (hc : norm c ≤ H) (hf : norm n ≤ H)
    (hd : 100000 * H ^ 3 ≤ norm d) : norm d ^ 2 ≤ 128 * norm (delta n a b c d) := by
  have hn' : 1 ≤ norm n := pos hn
  have hH := hn'.trans hf
  have hH₀ := (nn n).trans hf
  have hH₂ : H ≤ H^2 := by rw [sq]; exact le_mul_of_one_le_right hH₀ hH
  have hH₃ : H^2 ≤ H^3 := pow_le_pow_right₀ hH (by decide)
  have hd' : 1 ≤ norm d := by linarith
  have hx : norm d ≤ 4 * norm (a+b-c-d) := by
    have hu := sub_norm (a+b-c) (a+b-c-d)
    rw [sub_sub_cancel] at hu
    linarith [sub_norm (a+b) c, add_norm a b]
  have hmain : norm d ^ 2 ≤ 16 * norm (n*(a+b-c-d)^2) := by
    have hv : norm (a+b-c-d)^2 ≤ norm n * norm (a+b-c-d)^2 :=
      le_mul_of_one_le_left (sq_nonneg _) hn'
    rw [norm_mul, sq (a+b-c-d), norm_mul]
    linarith only [hv, mul_self_le_mul_self (nn d) hx]
  have hab : norm (a*b+n) ≤ 4*H^2 := by
    have hu := add_norm (a*b) n
    rw [norm_mul] at hu
    linarith only [hu, hf, hH₂, mul_le_mul ha hb (nn b) hH₀]
  have hcd : norm (c*d+n) ≤ 4*H*norm d := by
    have hu := add_norm (c*d) n
    rw [norm_mul] at hu
    linarith only [hu, hf, mul_le_mul_of_nonneg_right hc (nn d), le_mul_of_one_le_right hH₀ hd']
  have herr : norm (4*(a*b+n)*(c*d+n)) ≤ 256*H^3*norm d := by
    rw [norm_mul, norm_mul, show norm 4 = 16 by decide]
    have hm := mul_le_mul hab hcd (nn _) (mul_nonneg (by decide) (sq_nonneg H))
    linarith only [hm]
  have htri := add_norm (delta n a b c d) (4*(a*b+n)*(c*d+n))
  rw [delta, sub_add_cancel] at htri
  unfold delta
  linarith only [hmain, herr, htri, mul_le_mul_of_nonneg_right hd (nn d), sq_nonneg (norm d)]

end D18.Defect

end

/-! ## Forms -/
section

/-! # A uniform upper bound for the three-term forms in the gap argument

All norms are squared moduli. The estimate holds for every choice of signs
of the five square roots.
-/

namespace D18.Forms

open Power

private theorem root {n a b r : R} {H K : ℤ} (ha : norm a ≤ H) (hb : norm b ≤ K)
    (hf : norm n ≤ H) (hk : 1 ≤ K) (hr : r*r = a*b+n) :
    norm r ^ 2 ≤ 4 * H * K := by
  have hh := (nn a).trans ha
  have hab := mul_le_mul ha hb (nn b) hh
  have h := add_norm (a*b) n
  rw [norm_mul] at h
  rw [sq, ← norm_mul, hr]
  linarith [le_mul_of_one_le_right hh hk]

private theorem product {n a c d s x : R} {H : ℤ}
    (ha : norm a ≤ H) (hc : norm c ≤ H) (hf : norm n ≤ H)
    (h1 : 1 ≤ H) (hd : H ≤ norm d) (hs : s*s = a*c+n) (hx : x*x = a*d+n) :
    norm (s*x) ^ 2 ≤ 16 * H ^ 3 * norm d := by
  have hs' := root ha hc hf h1 hs
  have hx' := root ha le_rfl hf (h1.trans hd) hx
  rw [norm_mul, mul_pow]
  apply (mul_le_mul hs' hx' (sq_nonneg _) ((sq_nonneg _).trans hs')).trans
  exact le_of_eq (by ring)

private theorem third {n a b c d z : R} {H : ℤ}
    (ha : norm a ≤ H) (hb : norm b ≤ H) (hc : norm c ≤ H) (hf : norm n ≤ H)
    (h1 : 1 ≤ H) (hd : H ≤ norm d) (hz : z*z = c*d+n) :
    norm ((b-a)*z) ^ 2 ≤ 64 * H ^ 3 * norm d := by
  have hdif : norm (b-a) ≤ 4 * H := by linarith [sub_norm b a]
  have hdif' := pow_le_pow_left₀ (nn _) hdif 2
  have hz' := root hc le_rfl hf (h1.trans hd) hz
  rw [norm_mul, mul_pow]
  apply (mul_le_mul hdif' hz' (sq_nonneg _) (sq_nonneg _)).trans
  exact le_of_eq (by ring)

private theorem combine {u v w : R} (h : norm w ≤ 2 * (norm u + norm v)) :
    norm w ^ 2 ≤ 8 * (norm u ^ 2 + norm v ^ 2) := by
  apply (pow_le_pow_left₀ (nn w) h 2).trans
  linarith [sq_nonneg (norm u - norm v)]

/-- Bound the fourth power of the absolute value of the linear combination. -/
theorem upper {n a b c d s t x y z : R} {H : ℤ}
    (ha : norm a ≤ H) (hb : norm b ≤ H) (hc : norm c ≤ H) (hf : norm n ≤ H)
    (h1 : 1 ≤ H) (hd : H ≤ norm d)
    (hs : s*s = a*c+n) (ht : t*t = b*c+n)
    (hx : x*x = a*d+n) (hy : y*y = b*d+n) (hz : z*z = c*d+n) :
    norm (s*x - t*y + (b-a)*z) ^ 2 ≤ 10000 * H ^ 3 * norm d := by
  have h₁ := product ha hc hf h1 hd hs hx
  have h₂ := product hb hc hf h1 hd ht hy
  have h₃ := third ha hb hc hf h1 hd hz
  have h₄ := combine (sub_norm (s*x) (t*y))
  apply (combine (add_norm _ _)).trans
  linarith [sq_nonneg (norm (s*x))]

end D18.Forms

end

/-! ## Four -/
section

/-!
# An integral upper estimate via four linear forms

A product of four signed forms is a quadratic polynomial in d with
nonzero leading coefficient. This gives bounds in terms of just one of
the four forms. An arbitrary upper bound on this form is not asserted.
-/
namespace D18.Four
open Power

private theorem product_aux (u v w : R) :
    (u-v+w)*(u-v-w)*(u+v+w)*(u+v-w) =
      (u^2+v^2-w^2)^2-4*u^2*v^2 := by ring

private theorem product_scalar (a b c d n : R) :
    let U := (a*c+n)*(a*d+n)
    let V := (b*c+n)*(b*d+n)
    let W := (b-a)^2*(c*d+n)
    (U+V-W)^2-4*U*V =
      n*(a-b)^2*(n*(a+b-c-d)^2-4*(a*b+n)*(c*d+n)) := by
  dsimp only
  ring

/-- All four choices of signs together eliminate the five roots. -/
theorem product {n a b c d s t x y z : R}
    (hs : s*s = a*c+n) (ht : t*t = b*c+n) (hx : x*x = a*d+n)
    (hy : y*y = b*d+n) (hz : z*z = c*d+n) :
    (s*x-t*y+(b-a)*z)*(s*x-t*y-(b-a)*z)*(s*x+t*y+(b-a)*z)*(s*x+t*y-(b-a)*z)
      = n*(a-b)^2*Defect.delta n a b c d := by
  rw [product_aux, mul_pow, mul_pow, mul_pow, sq s, sq x, sq t, sq y, sq z, hs, hx, ht, hy, hz]
  exact product_scalar a b c d n

/-- The arithmetic input to the upper bound. -/
private theorem collapse {P Q S T H D : ℤ} (hD : 0 < D)
    (hl : D^2 ≤ 128*(P*Q*S*T))
    (hq : Q^2 ≤ 10000*H^3*D) (hs : S^2 ≤ 10000*H^3*D)
    (ht : T^2 ≤ 10000*H^3*D) :
    D ≤ 16384000000000000 * H^9 * P^2 := by
  have hh := pow_le_pow_left₀ (sq_nonneg D) hl 2
  have hp := mul_le_mul hq hs (sq_nonneg _) ((sq_nonneg _).trans hq)
  have he := mul_le_mul hp ht (sq_nonneg _) ((mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans hp)
  apply le_of_mul_le_mul_right _ (pow_pos hD 3)
  linarith only [hh, mul_le_mul_of_nonneg_left he (sq_nonneg P)]

/-- For any signs, the norm of the fourth entry is polynomial in the
norm of a single integral form and the heights of the initial data. -/
theorem upper {n a b c d s t x y z : R} {H G : ℤ}
    (hn : n ≠ 0) (hab : a ≠ b) (ha : norm a ≤ H) (hb : norm b ≤ H) (hc : norm c ≤ H)
    (hf : norm n ≤ H) (hs : s*s = a*c+n) (ht : t*t = b*c+n)
    (hx : x*x = a*d+n) (hy : y*y = b*d+n) (hz : z*z = c*d+n)
    (hg : 1 ≤ G) (hw : norm (s*x - t*y + (b-a)*z) ≤ G) :
    norm d ≤ 16384000000000000 * H^9 * G^2 := by
  have hh : 1 ≤ H := (show 1 ≤ norm n from pos hn).trans hf
  have h0 := (nn n).trans hf
  rcases le_total (norm d) (100000 * H^3) with hd|hd
  · have hg' : 1 ≤ G^2 := one_le_pow₀ hg
    linarith only [hd, pow_le_pow_right₀ hh (show 3 ≤ (9 : ℕ) by decide),
      pow_nonneg h0 9, le_mul_of_one_le_right (pow_nonneg h0 9) hg']
  have hd' : H ≤ norm d := by
    have hu : H ≤ H^3 := by simpa using pow_le_pow_right₀ hh (show 1 ≤ (3 : ℕ) by decide)
    linarith only [hd,hu,hh]
  have hl := Defect.lower hn ha hb hc hf hd
  have he := congrArg norm (product hs ht hx hy hz)
  rw [norm_mul, norm_mul, norm_mul, norm_mul (n*(a-b)^2)] at he
  have hfac : 1 ≤ norm (n*(a-b)^2) := pos (mul_ne_zero hn (pow_ne_zero 2 (sub_ne_zero.mpr hab)))
  have ht' : (-t)*(-t) = b*c+n := by rw [neg_mul_neg, ht]
  have hz' : (-z)*(-z) = c*d+n := by rw [neg_mul_neg, hz]
  have hq := Forms.upper ha hb hc hf hh hd' hs ht hx hy hz'
  have hu := Forms.upper ha hb hc hf hh hd' hs ht' hx hy hz
  have hv := Forms.upper ha hb hc hf hh hd' hs ht' hx hy hz'
  rw [mul_neg, ← sub_eq_add_neg] at hq
  rw [neg_mul, sub_neg_eq_add] at hu
  rw [mul_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg] at hv
  have hmain := hl.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (nn (Defect.delta n a b c d)) hfac) (by decide : (0:ℤ) ≤ 128))
  rw [← he] at hmain
  exact (collapse (lt_of_lt_of_le (by omega : 0 < H) hd') hmain hq hu hv).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn _) hw 2)
      (mul_nonneg (by decide) (pow_nonneg h0 9)))

/-- The uniform estimate on the locus on which some choice of signs
gives a form of norm at most C^k. -/
theorem power_of_form {n a b c d s t x y z : R} {k : ℕ}
    (hn : n ≠ 0) (hq : Quad n a b c d) (ho : Sorted a b c d)
    (hc : 2 ≤ norm c) (hf : norm n ≤ norm c)
    (hs : s*s = a*c+n) (ht : t*t = b*c+n)
    (hx : x*x = a*d+n) (hy : y*y = b*d+n) (hz : z*z = c*d+n)
    (hw : norm (s*x - t*y + (b-a)*z) ≤ norm c ^ k) :
    norm d ≤ norm c ^ (63 + k * 2) := by
  have hh : 1 ≤ norm c := by omega
  have hu := upper hn hq.1.2.2.2.2.1 (ho.1.trans ho.2.1) ho.2.1 le_rfl hf
    hs ht hx hy hz (one_le_pow₀ hh) hw
  have hm : 16384000000000000 ≤ norm c ^ 54 :=
    le_trans (by decide : (16384000000000000:ℤ) ≤ 2 ^ 54)
      (pow_le_pow_left₀ (by decide) hc _)
  rw [show 63 = 54 + 9 by decide, pow_add, pow_add, pow_mul]
  exact hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (pow_nonneg (nn c) 9)) (sq_nonneg _))

/-- The first triple also bounds the parameter, without using the
fourth entry. Two roots differ in square by the nonzero a*(b-c). -/
theorem parameter_bound {n a b c d : R} (hq : Quad n a b c d) (ho : Sorted a b c d) :
    norm n ≤ 34 * norm a ^ 2 * norm c ^ 2 := by
  have hab := ho.1
  have hbc := ho.2.1
  have ha := pos hq.1.1
  have hc := ha.trans_le (hab.trans hbc)
  have he := mul_ne_zero hq.1.1 (sub_ne_zero.mpr hq.1.2.2.2.2.2.2.2.1)
  obtain ⟨x,hx⟩ := hq.2.1
  obtain ⟨y,hy⟩ := hq.2.2.1
  have hlu := (diff_sq (x := x) (y := y) (by rw [hx,hy]; ring) he).1
  rw [norm_mul] at hlu
  have hu : norm x ≤ 4 * (norm a * norm c) := by
    have hu' : norm (b-c) ≤ 4*norm c := by linarith only [sub_norm b c,hbc]
    linarith only [hlu,mul_le_mul_of_nonneg_left hu' ha.le]
  have hl := sub_norm (x*x) (a*b)
  rw [show x*x-a*b = n by rw [hx,add_sub_cancel_left], norm_mul, norm_mul] at hl
  have hac : norm a * norm c ≤ (norm a * norm c)^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (mul_pos ha hc).le (show 1 ≤ _ from mul_pos ha hc)
  linarith only [hl,hac,pow_le_pow_left₀ (nn _) hu 2,mul_le_mul_of_nonneg_left hbc ha.le]

end D18.Four

end

/-! ## Extensions -/
section

/-!
# Reduction of fixed-triple extension to two translated quartic norm equations

Work in four integral coordinates for the formal basis
`1, √(ab), √(ac), √(bc)`. Clearing denominators in the ratio of root
differences gives a vector and its translate by a fixed scalar. Their
quartic norms are fixed, nonzero, and independent of the fourth entry.
The first coordinate alone recovers that entry.

The cutoff theorems use an explicit hypothesis on the norm or divisor equations. No
effective unit-equation estimate is asserted in this file.
-/

namespace D18.Extensions

/-- The product of the four conjugate linear forms. -/
def quartic {K : Type*} [CommRing K] (a b c p q r s : K) : K :=
  (p^2 + b*c*s^2 - a*b*q^2 - a*c*r^2)^2 - 4*b*c*(p*s-a*q*r)^2

/-- Factorization in any commutative ring with compatible square roots.
One may take `u = √a √b`, `v = √a √c` and `w = √b √c`. -/
theorem quartic_factors {K : Type*} [CommRing K] {a b c u v w : K}
    (hu : u^2 = a*b) (hv : v^2 = a*c) (hw : w^2 = b*c) (huv : u*v = a*w)
    (p q r s : K) :
    quartic a b c p q r s =
      (p+q*u+r*v+s*w)*(p-q*u-r*v+s*w)*(p+q*u-r*v-s*w)*(p-q*u+r*v-s*w) := by
  let L := p^2 + b*c*s^2 - a*b*q^2 - a*c*r^2
  have h₁ : (p+q*u+r*v+s*w)*(p-q*u-r*v+s*w) = L + 2*w*(p*s-a*q*r) := by
    unfold L
    linear_combination -q^2 * hu - r^2 * hv + s^2 * hw - 2*q*r * huv
  have h₂ : (p+q*u-r*v-s*w)*(p-q*u+r*v-s*w) = L - 2*w*(p*s-a*q*r) := by
    unfold L
    linear_combination -q^2 * hu - r^2 * hv + s^2 * hw + 2*q*r * huv
  rw [mul_assoc ((p+q*u+r*v+s*w)*(p-q*u-r*v+s*w)), h₁, h₂, ← sq_sub_sq]
  unfold L quartic
  rw [mul_pow, mul_pow, hw]
  ring

private theorem flip (a b c p q r s : R) :
    quartic a b c p q r s = quartic c b a p s r q := by
  unfold quartic
  ring

private theorem product_norm (a b c x y z : R) :
    quartic a b c (b*c*(x*x)) (-(c*x*y)) (b*x*z) (-(a*y*z)) =
      ((b*c*(x*x)-a*c*(y*y))*(b*c*(x*x)-a*b*(z*z)))^2 := by
  unfold quartic
  rw [show b*c*(x*x)*-(a*y*z)-a*-(c*x*y)*(b*x*z) = 0 by ring]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
  congr 1
  ring

/-- The single translation and the two norm values attached to a triple. -/
def shift (n a b c : R) := b*n*(c-a)
def target (n a b c : R) := (c*n*(b-a)*shift n a b c)^2

/-- The two translated norm equations involve no fourth entry. -/
def Fiber (a b c D E F p q r s : R) : Prop :=
  quartic a b c p q r s = E ∧ quartic a b c (p-D) q r s = F

/-- A fourth entry gives a point in the prescribed fiber. All sign choices
work, and any of the three shifted roots may vanish. -/
theorem fiber_of_roots {a b c d n x y z : R} (hx : x*x = a*d+n)
    (hy : y*y = b*d+n) (hz : z*z = c*d+n) :
    Fiber a b c (shift n a b c) (target n a b c) (target n c b a)
      (b*c*(x*x)) (-(c*x*y)) (b*x*z) (-(a*y*z)) := by
  constructor
  · rw [product_norm, hx, hy, hz]
    unfold target shift
    congr 1
    ring
  · have h : b*c*(x*x)-shift n a b c = a*b*(z*z) := by
      unfold shift
      rw [hx, hz]
      ring
    rw [h, flip, show a*b*(z*z) = b*a*(z*z) by ring,
      show a*y*z = a*z*y by ring, show b*x*z = b*z*x by ring,
      show c*x*y = c*y*x by ring, product_norm, hx, hy, hz]
    unfold target shift
    congr 1
    ring

/-- A nonzero parameter and distinct nonzero entries rule out singular
right-hand sides and a zero shift. -/
theorem fiber_nondegenerate {n a b c : R} (hn : n ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    shift n a b c ≠ 0 ∧ target n a b c ≠ 0 ∧ target n c b a ≠ 0 := by
  have h₁ : shift n a b c ≠ 0 := mul_ne_zero (mul_ne_zero hb hn) (sub_ne_zero.mpr hac.symm)
  have h₂ : shift n c b a ≠ 0 := mul_ne_zero (mul_ne_zero hb hn) (sub_ne_zero.mpr hac)
  exact ⟨h₁,
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hn) (sub_ne_zero.mpr hab.symm)) h₁),
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hn) (sub_ne_zero.mpr hbc)) h₂)⟩

/-- A bound for the constant coordinate of the translated quartic norm
equations. It is needed only for distinct square classes and nonzero data. -/
def NormBound (f : R → R → R → R → R → R → ℕ) : Prop :=
  ∀ a b c D E F p q r s : R,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → ¬ Square (a*b) → ¬ Square (a*c) → ¬ Square (b*c) →
    D ≠ 0 → E ≠ 0 → F ≠ 0 → Fiber a b c D E F p q r s → norm p ≤ f a b c D E F

/-- Conversion of the bound on a first coordinate to a bound on the fourth
entry. The other term covers all square products without the norm estimate. -/
def tripleCutoff (f : R → R → R → R → R → R → ℕ) (n a b c : R) : ℕ :=
  let B := f a b c (shift n a b c) (target n a b c) (target n c b a)
  max (32*(norm n).natAbs^6 + 2*(norm n).natAbs) (2*(B + (norm (b*c*n)).natAbs))

/-- The extension is recovered without adjoining any square roots. -/
theorem recover_entry {a b c d n x : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : x*x = a*d+n) :
    ringQuotient (b*c*(x*x)-b*c*n) (a*b*c) = d := by
  rw [hx, show b*c*(a*d+n)-b*c*n = a*b*c*d by ring]
  exact ringQuotient_mul (mul_ne_zero (mul_ne_zero ha hb) hc) d

theorem triple_bound {f : R → R → R → R → R → R → ℕ} (hf : NormBound f)
    {n a b c d : R} (hn : n ≠ 0) (hq : Quad n a b c d) :
    norm d ≤ tripleCutoff f n a b c := by
  by_cases he : Power.SquareEdge a b c d
  · have h := Power.square_edge_bound hn hq he
    unfold tripleCutoff
    simp only [Nat.cast_max, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Int.natAbs_of_nonneg (Power.nn n)]
    exact le_max_of_le_left h
  obtain ⟨⟨ha,hb,hc,_,hab,hac,_,hbc,_,_⟩,_,_,⟨x,hx⟩,_,⟨y,hy⟩,⟨z,hz⟩⟩ := hq
  simp only [Power.SquareEdge, Power.fracSquare_iff, not_or] at he
  obtain ⟨hD,hE,hF⟩ := fiber_nondegenerate hn ha hb hc hab hac hbc
  have hp := hf _ _ _ _ _ _ _ _ _ _ ha hb hc he.1 he.2.1 he.2.2.2.1
    hD hE hF (fiber_of_roots hx hy hz)
  have hu := Power.sub_norm (b*c*(x*x)) (b*c*n)
  rw [show b*c*(x*x)-b*c*n = a*b*c*d by rw [hx]; ring, norm_mul (a*b*c)] at hu
  have hm : 1 ≤ norm (a*b*c) := Power.pos (mul_ne_zero (mul_ne_zero ha hb) hc)
  apply (le_mul_of_one_le_left (Power.nn d) hm).trans
  unfold tripleCutoff
  simp only [Nat.cast_max, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    Int.natAbs_of_nonneg (Power.nn (b*c*n))]
  exact le_max_of_le_right (hu.trans (by linarith only [hp]))

/-- Maximum over a finite norm disk, returning zero for an empty list. -/
private def diskMax (C : ℕ) (g : R → ℕ) : ℕ :=
  (disk C).foldr (fun x m => max (g x) m) 0

private theorem le_diskMax {C : ℕ} {u : R} (hu : norm u ≤ C) (g : R → ℕ) :
    g u ≤ diskMax C g := by
  have h := (mem_disk u C).2 hu
  unfold diskMax
  generalize disk C = xs at *
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

/-- An explicit finite procedure once supplied with the norm-equation bound. -/
def cutoff (f : R → R → R → R → R → R → ℕ) (n : R) (C : ℕ) : ℕ :=
  diskMax C fun a => diskMax C fun b => diskMax C fun c => tripleCutoff f n a b c

/-- The only estimate used here concerns the integral quartic equations.
The enumeration over all first triples and the conversion to the required
norm cutoff are unconditional. -/
theorem extensionBound_of_quartic {f : R → R → R → R → R → R → ℕ} (hf : NormBound f)
    {n : R} (hn : n ≠ 0) (C : ℕ) : ExtensionBound n C (cutoff f n C) := by
  intro a b c d hq hs hc
  have hb := hs.2.1.trans hc
  have ha := hs.1.trans hb
  apply (triple_bound hf hn hq).trans
  apply Int.ofNat_le.mpr
  unfold cutoff
  apply le_trans _ (le_diskMax ha _)
  apply le_trans _ (le_diskMax hb _)
  exact le_diskMax hc _

/-! ## The corresponding divisor equation in an extension ring

In a ring containing the three compatible roots, each of the four factors
`X` divides `E`, and `X-D` divides `F`. Consequently the equation to be
bounded can also be posed entirely in terms of pairs of divisors separated
by a fixed difference. The ambient ring can depend on the input triple.
-/

def DivisorPair {S : Type*} [CommRing S] (D E F X : S) : Prop :=
  X ∣ E ∧ X-D ∣ F

/-- Clearing an element and its inverse by one prescribed nonzero denominator.
This expresses the unit condition outside the primes of `H` without using
ideal factorization. -/
def ClearedUnit {S K : Type*} [CommRing S] [Field K] (j : S →+* K) (H : S) (t : K) : Prop :=
  j H ≠ 0 ∧ ∃ a b : S, j H*t = j a ∧ j b*t = j H

/-- Both sides of the unit equation have the same explicit denominator
`D*E*F`, also for their inverses. -/
theorem DivisorPair.unit_equation {S K : Type*} [CommRing S] [Field K]
    {D E F X : S} (h : DivisorPair D E F X) (j : S →+* K)
    (hn : j (D*E*F) ≠ 0) :
    ClearedUnit j (D*E*F) (j X/j D) ∧ ClearedUnit j (D*E*F) (1-j X/j D) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  have hd : j D ≠ 0 := by
    intro he
    apply hn
    simp [map_mul, he]
  refine ⟨⟨hn,E*F*X,D*D*F*u,?_,?_⟩,⟨hn,E*F*(D-X),-(D*D*E*v),?_,?_⟩⟩
  · simp only [map_mul]
    field_simp
    ring
  · rw [hu]
    simp only [map_mul]
    field_simp
    ring
  · rw [one_sub_div hd]
    simp only [map_mul, map_sub]
    field_simp
    ring
  · rw [one_sub_div hd, hv]
    simp only [map_mul, map_neg, map_sub]
    field_simp
    ring

private theorem four_divisors {S : Type*} [CommRing S] {x y z w t : S}
    (h : x*y*z*w = t) : x ∣ t ∧ y ∣ t ∧ z ∣ t ∧ w ∣ t := by
  subst t
  exact ⟨⟨y*z*w, by ring⟩, ⟨x*z*w, by ring⟩, ⟨x*y*w, by ring⟩, ⟨x*y*z, mul_comm _ _⟩⟩

/-- The first coordinate is one quarter of a sum of four numerators of
unit-equation solutions with common denominator `D`. The statement is
integral, including at the primes dividing 2. -/
theorem Fiber.divisors {a b c D E F p q r s : R}
    (h : Fiber a b c D E F p q r s) {S : Type*} [CommRing S] (i : R →+* S)
    {u v w : S} (hu : u^2 = i a*i b) (hv : v^2 = i a*i c) (hw : w^2 = i b*i c)
    (huv : u*v = i a*w) :
    ∃ x y z t : S, DivisorPair (i D) (i E) (i F) x ∧ DivisorPair (i D) (i E) (i F) y ∧
      DivisorPair (i D) (i E) (i F) z ∧ DivisorPair (i D) (i E) (i F) t ∧
      x+y+z+t = 4*i p := by
  let x := i p+i q*u+i r*v+i s*w
  let y := i p-i q*u-i r*v+i s*w
  let z := i p+i q*u-i r*v-i s*w
  let t := i p-i q*u+i r*v-i s*w
  have he : x*y*z*t = i E := by
    rw [← h.1]
    unfold x y z t
    rw [← quartic_factors hu hv hw huv]
    simp only [quartic, map_add, map_sub, map_mul, map_pow, map_ofNat]
  have hf : (x-i D)*(y-i D)*(z-i D)*(t-i D) = i F := by
    rw [← h.2]
    have hm : i (quartic a b c (p-D) q r s) =
        quartic (i a) (i b) (i c) (i p-i D) (i q) (i r) (i s) := by
      simp only [quartic, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [hm, quartic_factors hu hv hw huv]
    unfold x y z t
    congr 1
    · congr 1
      · congr 1 <;> ring
      · ring
    · ring
  obtain ⟨ex,ey,ez,et⟩ := four_divisors he
  obtain ⟨fx,fy,fz,ft⟩ := four_divisors hf
  refine ⟨x,y,z,t,⟨ex,fx⟩,⟨ey,fy⟩,⟨ez,fz⟩,⟨et,ft⟩,?_⟩
  unfold x y z t
  ring

/-- A sufficient external estimate on divisor pairs. One may choose the
ring of integers of the field obtained by adjoining the compatible roots.
This predicate does not refer to quadruples or to the quartic form. -/
def DivisorBound (f : R → R → R → R → R → R → ℕ) : Prop :=
  ∀ a b c D E F : R,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → ¬ Square (a*b) → ¬ Square (a*c) → ¬ Square (b*c) →
    D ≠ 0 → E ≠ 0 → F ≠ 0 →
    ∃ (S : Type) (_inst : CommRing S) (i : R →+* S) (u v w : S),
      Function.Injective i ∧ u^2 = i a*i b ∧ v^2 = i a*i c ∧ w^2 = i b*i c ∧ u*v = i a*w ∧
      ∀ (x y z t : S) (p : R),
        DivisorPair (i D) (i E) (i F) x → DivisorPair (i D) (i E) (i F) y →
        DivisorPair (i D) (i E) (i F) z → DivisorPair (i D) (i E) (i F) t →
        x+y+z+t = 4*i p → norm p ≤ f a b c D E F

theorem DivisorBound.normBound {f : R → R → R → R → R → R → ℕ} (hf : DivisorBound f) :
    NormBound f := by
  intro a b c D E F p q r s ha hb hc hab hac hbc hD hE hF h
  obtain ⟨S,inst,i,u,v,w,_,hu,hv,hw,huv,hbnd⟩ := hf a b c D E F ha hb hc hab hac hbc hD hE hF
  obtain ⟨x,y,z,t,hx,hy,hz,ht,hp⟩ := h.divisors i hu hv hw huv
  exact hbnd x y z t p hx hy hz ht hp

theorem extensionBound_of_divisors {f : R → R → R → R → R → R → ℕ} (hf : DivisorBound f)
    {n : R} (hn : n ≠ 0) (C : ℕ) : ExtensionBound n C (cutoff f n C) :=
  extensionBound_of_quartic hf.normBound hn C

/-! ## Unconditional estimates for vanishing factors -/

/-- The vanishing of one shifted product gives a bound without using
the other two shifted products. -/
theorem zero_shift_bound {n a d : R} (ha : a ≠ 0) (h : a*d+n = 0) :
    norm d ≤ norm n := by
  have he : a*d = -n := eq_neg_of_add_eq_zero_left h
  have hn : norm (-n) = norm n := by simp [norm]
  have hl : norm d ≤ norm a * norm d := le_mul_of_one_le_left (Power.nn d) (Power.pos ha)
  rwa [← norm_mul, he, hn] at hl

/-- Uniform in the first two entries. In particular the fourth entry is
bounded whenever it forms a regular triple with any pair in the disk. -/
theorem regular_bound {n a b d : R} {C : ℤ} (ha : norm a ≤ C) (hb : norm b ≤ C)
    (h : (d-a-b)^2 = 4*(a*b+n)) : norm d ≤ 20*C + 12*norm n := by
  have hC := (Power.nn a).trans ha
  have hN := Power.nn n
  have h₁ := Power.add_norm (a*b) n
  rw [norm_mul] at h₁
  have h₂ : norm (d-a-b) ^ 2 = 16 * norm (a*b+n) := by
    have e := congrArg norm h
    rw [sq, norm_mul, norm_mul, show norm 4 = 16 by decide] at e
    simpa only [sq] using e
  have hn₂ : norm n ≤ norm n ^ 2 := by
    rcases eq_or_lt_of_le hN with e|e
    · rw [← e]; decide
    · rw [sq]; exact le_mul_of_one_le_right hN e
  have h₃ : norm (d-a-b) ≤ 6*(C + norm n) := by
    by_contra! h₃
    have hm := mul_self_lt_mul_self (show 0 ≤ 6*(C + norm n) by linarith) h₃
    linarith [mul_le_mul ha hb (Power.nn b) hC, mul_nonneg hC hN,
      sq_nonneg C, sq_nonneg (norm n)]
  have h₄ := Power.add_norm (d-a-b) (a+b)
  rw [show d-a-b+(a+b) = d by ring] at h₄
  linarith [Power.add_norm a b]

/-- If either unnormalized regular extension of the triple `a,b,d`
vanishes, the same cutoff applies, even when the pair products are all
nonsquares. -/
theorem vanishing_factor_bound {n a b d r x y : R} {C : ℤ}
    (hn : n ≠ 0) (ha : norm a ≤ C) (hb : norm b ≤ C)
    (hr : r^2 = a*b+n) (hx : x^2 = a*d+n) (hy : y^2 = b*d+n)
    (hz : n*(a+b+d)+2*a*b*d+2*r*x*y = 0 ∨ n*(a+b+d)+2*a*b*d-2*r*x*y = 0) :
    norm d ≤ 20*C + 12*norm n := by
  have he := extension_product hr hx hy
  rw [mul_eq_zero.mpr hz] at he
  have hd := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 2 hn)
  exact regular_bound ha hb (by linear_combination hd)

end D18.Extensions

end

/-! ## Small -/
section

/-!
# Small first triples

For any squared radius C one can explicitly list all parameters for which a
first triple in the disk can require more than the square-edge bound. This
uses the divisors of a difference of two shifted squares. It does not impose
any search bound on the fourth entry.
-/

namespace D18.Small

/-- Candidates for the shift from a factorization of the fixed difference. -/
def shifts (p q : R) : List R :=
  (divisorList (p-q)).map fun u =>
    let x := ringQuotient (u + ringQuotient (p-q) u) 2
    x*x - p

theorem mem_shifts {p q n : R} (hne : p ≠ q) (hp : Square (p+n)) (hq : Square (q+n)) :
    n ∈ shifts p q := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hq
  have he : p-q = (x+y)*(x-y) := by linear_combination hy - hx
  have h₀ := sub_ne_zero.mpr hne
  have hu : x+y ≠ 0 := (mul_ne_zero_iff.mp (he ▸ h₀ : (x+y)*(x-y) ≠ 0)).1
  refine List.mem_map.mpr ⟨x+y, (mem_divisorList h₀).2 ⟨x-y,he⟩, ?_⟩
  dsimp only
  rw [he, ringQuotient_mul hu, show x+y+(x-y) = 2*x by ring,
    ringQuotient_mul (show (2:R) ≠ 0 by decide), hx, add_sub_cancel_left]

private def pairOK (u v : R) : Bool :=
  decide (u ≠ v ∧ norm u ≤ norm v ∧ (u*v).im % 2 = 0)

private def vertices (C : ℕ) := (disk C).filter fun a => decide (a ≠ 0)

private abbrev Row := R × R × R

private def triples (C : ℕ) : List Row :=
  let vs := vertices C
  vs.flatMap fun a =>
    let bs := vs.filter (pairOK a)
    bs.flatMap fun b =>
      (bs.filter (pairOK b)).map fun c => (a*b,a*c,b*c)

private def rowParams (f : Bool) (t : Row) : List R :=
  let (p,q,r) := t
  if f || !(squareB p || squareB q || squareB r) then
    (shifts p q).filter fun n =>
      decide (¬ (n.re % 4 = 0 ∧ n.im % 4 = 2)) &&
      squareB (p+n) && squareB (q+n) && squareB (r+n)
  else []

/-- Include square products only if requested. Tests on the shift are exact. -/
def parameters (C : ℕ) (includeSquares : Bool) : List R :=
  (triples C).flatMap (rowParams includeSquares)

/-- The first exceptions after square products have been removed. -/
def fiveExceptions : List R := [-3,-1,1,⟨2,-2⟩,⟨2,2⟩]

private theorem check_pair {n u v : R} (hne : u ≠ v) (hle : norm u ≤ norm v)
    (hi : n.im % 2 = 0) (hs : Square (u*v+n)) : pairOK u v = true := by
  obtain ⟨x,hx⟩ := hs
  have he := congrArg R.im hx
  rw [R.mul_im, mul_comm x.im, R.add_im] at he
  exact decide_eq_true ⟨hne,hle,by omega⟩

theorem mem_parameters {n a b c d : R} {C : ℕ} {f : Bool}
    (hq : Quad n a b c d) (hs : Sorted a b c d) (hc : norm c ≤ C)
    (hh : f = true ∨ ¬ Power.SquareEdge a b c d) :
    n ∈ parameters C f := by
  have hi := hq.even_im
  have had := hq.admissible.2
  obtain ⟨⟨ha,hb,hc',_,hab,hac,_,hbc,_,_⟩,sab,sac,_,sbc,_⟩ := hq
  obtain ⟨ab,bc,_⟩ := hs
  have hv {x : R} (hne : x ≠ 0) (hle : norm x ≤ C) : x ∈ vertices C :=
    List.mem_filter.mpr ⟨(mem_disk ..).2 hle, decide_eq_true hne⟩
  have he : (f || !(squareB (a*b) || squareB (a*c) || squareB (b*c))) = true := by
    rcases hh with h|h
    · rw [h]; rfl
    simp only [Power.SquareEdge, Power.fracSquare_iff, not_or] at h
    simp [Bool.eq_false_iff, Bool.or_eq_true, squareB_iff, h.1, h.2.1, h.2.2.2.1]
  refine List.mem_flatMap.mpr ⟨(a*b,a*c,b*c),?_,?_⟩
  · unfold triples
    refine List.mem_flatMap.mpr ⟨a,hv ha (ab.trans (bc.trans hc)),?_⟩
    refine List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr
      ⟨hv hb (bc.trans hc),check_pair hab ab hi sab⟩,?_⟩
    refine List.mem_map.mpr ⟨c,List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨hv hc' hc,check_pair hac (ab.trans bc) hi sac⟩,
        check_pair hbc bc hi sbc⟩,rfl⟩
  dsimp only [rowParams]
  rw [if_pos he]
  exact List.mem_filter.mpr ⟨mem_shifts (fun e => hbc (mul_left_cancel₀ ha e)) sab sac,
    by rw [decide_eq_true had]; simp only [squareB_iff, sab, sac, sbc, Bool.and_eq_true, and_self]⟩

/-- With all products retained, absence from the list excludes the first
triple outright. -/
theorem excluded {n : R} {C : ℕ} (h : n ∉ parameters C true) :
    ExtensionBound n C 0 := by
  intro a b c d hq hs hc
  exact (h (mem_parameters hq hs hc (Or.inl rfl))).elim

/-- For every fixed C this gives an unconditional extension bound away
from an explicitly computable finite list of parameters. -/
theorem extension {n : R} {C : ℕ} (hn : n ≠ 0) (h : n ∉ parameters C false) :
    ExtensionBound n C (32 * (norm n).natAbs ^ 6 + 2 * (norm n).natAbs) := by
  intro a b c d hq hs hc
  have he : Power.SquareEdge a b c d := by
    by_contra he
    exact h (mem_parameters hq hs hc (Or.inr he))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Int.natAbs_of_nonneg (Power.nn n)]
  exact Power.square_edge_bound hn hq he

private def rows3 : List Row := [
  (-3,⟨1,-2⟩,3), (-3,⟨1,2⟩,3), (-3,3,⟨1,-2⟩),
  (-3,3,⟨1,2⟩), (⟨1,-2⟩,-3,3), (⟨1,-2⟩,3,-3),
  (⟨1,2⟩,-3,3), (⟨1,2⟩,3,-3), (3,-3,⟨1,-2⟩),
  (3,-3,⟨1,2⟩), (3,⟨1,-2⟩,-3), (3,⟨1,2⟩,-3)]

private def rows5 : List Row := rows3 ++ [
  (-3,⟨-2,-2⟩,⟨2,-2⟩), (-3,⟨-2,2⟩,⟨2,2⟩), (-3,⟨2,-2⟩,⟨-2,-2⟩),
  (-3,⟨2,2⟩,⟨-2,2⟩), (⟨-2,-2⟩,⟨2,2⟩,-4), (-2,2,-4),
  (⟨-2,2⟩,⟨2,-2⟩,-4), (-1,-2,2), (-1,2,-2),
  (⟨0,-2⟩,⟨0,2⟩,-4), (⟨0,2⟩,⟨0,-2⟩,-4), (⟨1,-2⟩,⟨-2,-2⟩,⟨2,2⟩),
  (⟨1,-2⟩,⟨2,2⟩,⟨-2,-2⟩), (⟨1,2⟩,⟨-2,2⟩,⟨2,-2⟩), (⟨1,2⟩,⟨2,-2⟩,⟨-2,2⟩),
  (⟨2,-2⟩,⟨-2,2⟩,-4), (2,-2,-4), (2,⟨0,-2⟩,⟨0,2⟩),
  (2,⟨0,2⟩,⟨0,-2⟩), (⟨2,2⟩,⟨-2,-2⟩,-4), (3,⟨-2,-2⟩,⟨-2,2⟩),
  (3,⟨-2,2⟩,⟨-2,-2⟩), (3,⟨2,-2⟩,⟨2,2⟩), (3,⟨2,2⟩,⟨2,-2⟩)]

private theorem cover {C : ℕ} {f : Bool} {rows : List Row}
    (h : (triples C).all (fun t => decide (t ∈ rows)) = true)
    {n : R} (hn : n ∈ parameters C f) : n ∈ rows.flatMap (rowParams f) := by
  obtain ⟨t,ht,ht'⟩ := List.mem_flatMap.mp hn
  exact List.mem_flatMap.mpr ⟨t,of_decide_eq_true (List.all_eq_true.mp h t ht),ht'⟩

set_option maxHeartbeats 6000000 in
theorem three_table : parameters 3 true = [] := by
  have he : (triples 3).all (fun t => decide (t ∈ rows3)) = true := by decide +kernel
  have hf : rows3.flatMap (rowParams true) = [] := by decide +kernel
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro n hn
  have h := cover he hn
  rw [hf] at h
  exact List.not_mem_nil h

set_option maxHeartbeats 15000000 in
theorem five_table : (parameters 5 false).all (fun n => decide (n ∈ fiveExceptions)) = true := by
  have he : (triples 5).all (fun t => decide (t ∈ rows5)) = true := by decide +kernel
  have hf : (rows5.flatMap (rowParams false)).all (fun n => decide (n ∈ fiveExceptions)) = true :=
    by decide +kernel
  exact List.all_eq_true.mpr (fun n hn => List.all_eq_true.mp hf n (cover he hn))

theorem three (n : R) : ExtensionBound n 3 0 :=
  excluded (by rw [three_table]; simp)

theorem five {n : R} (hn : n ≠ 0) (he : n ∉ fiveExceptions) :
    ExtensionBound n 5 (32 * (norm n).natAbs ^ 6 + 2 * (norm n).natAbs) := by
  apply extension hn
  exact fun h => he (of_decide_eq_true (List.all_eq_true.mp five_table n h))

/-- For the residual input rows and the isolated parameters other than
−1 and −3, the first five norm levels are covered. -/
theorem residual_five {n : R} (hn : ResidualInput n) (h₁ : n ≠ -1) (h₃ : n ≠ -3) :
    ExtensionBound n 5 (32 * (norm n).natAbs ^ 6 + 2 * (norm n).natAbs) := by
  apply five
  · intro h
    subst n
    exact (by unfold ResidualInput; decide : ¬ ResidualInput 0) hn
  · intro he
    simp only [fiveExceptions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h|h|h|h|h
    · exact h₃ h
    · exact h₁ h
    all_goals subst n; revert hn; unfold ResidualInput; decide

end D18.Small

end

/-! ## Subcubic -/
section

/-!
# An unconditional decision procedure up to every fixed subcubic exponent

For arbitrary n and k ≥ 1 we decide existence of a sorted quadruple with
D^k C ≤ (C³)^k. Here C and D are the third and fourth norms. The square
and conic tests give actual witnesses satisfying the same inequality.
-/
namespace D18.Subcubic
open Power

def ExistsInRange (n : R) (k : ℕ) : Prop :=
  ∃ a b c d, Quad n a b c d ∧ Sorted a b c d ∧ norm d ^ k * norm c ≤ (norm c ^ 3) ^ k

private theorem from_square_height {n a b c d : R} {k : ℕ} (hk : 0 < k)
    (hq : Quad n a b c d) (ho : Sorted a b c d)
    (hd : norm d ≤ norm c ^ 2) : ExistsInRange n k := by
  refine ⟨a,b,c,d,hq,ho,?_⟩
  have hc : 1 ≤ norm c := pos hq.1.2.2.1
  have hc' : norm c ≤ norm c ^ k := by simpa using pow_le_pow_right₀ hc hk
  apply (mul_le_mul (pow_le_pow_left₀ (nn _) hd k) hc' (nn _) (pow_nonneg (sq_nonneg _) k)).trans
  rw [← mul_pow, ← pow_succ]

theorem of_square {n : R} {k : ℕ} (hk : 0 < k) (hn : Square n) : ExistsInRange n k := by
  obtain ⟨t,rfl⟩ := hn
  by_cases ht : t = 0
  · rw [ht,zero_mul]
    exact from_square_height hk quad_zero (by unfold Sorted; decide) (by decide)
  have he : Quad 1 (-1) 1 (-3) 3 := by
    refine ⟨?_,⟨0,?_⟩,⟨2,?_⟩,⟨⟨0,1⟩,?_⟩,⟨⟨0,1⟩,?_⟩,⟨2,?_⟩,⟨⟨0,2⟩,?_⟩⟩
    · unfold Valid
      decide
    all_goals decide
  have h := he.scale ht
  rw [mul_one (t*t)] at h
  apply from_square_height hk h
  · unfold Sorted
    simp only [norm_mul, show norm 1 = 1 by decide, show norm (-1) = 1 by decide,
      show norm 3 = 9 by decide, show norm (-3) = 9 by decide]
    have := nn t
    omega
  · rw [norm_mul, norm_mul, show norm 3 = 9 by decide, show norm (-3) = 9 by decide, sq]
    have := pos ht
    exact le_mul_of_one_le_right (by omega) (by omega)

private theorem bcSwap {n a b c d : R} (hq : Quad n a b c d) : Quad n a c b d := by
  simpa only [Quad, Valid, mul_comm, ne_comm, and_comm, and_left_comm, and_assoc] using hq

private theorem cdSwap {n a b c d : R} (hq : Quad n a b c d) : Quad n a b d c := by
  simpa only [Quad, Valid, mul_comm, ne_comm, and_comm, and_left_comm, and_assoc] using hq

private theorem abSwap {n a b c d : R} (hq : Quad n a b c d) : Quad n b a c d := by
  simpa only [Quad, Valid, mul_comm, ne_comm, and_comm, and_left_comm, and_assoc] using hq

private theorem sorted_tail {n a b c d : R} {k : ℕ} (hk : 0 < k)
    (hq : Quad n a b c d) (hbc : norm b ≤ norm c) (hcd : norm c ≤ norm d)
    (hd : 1000*(norm a + norm n + 1) < norm d) (hr : (d-b-c)^2 = 4*(b*c+n)) :
    ExistsInRange n k := by
  have hu := Extensions.regular_bound hbc le_rfl hr
  have h1 := nn a
  have h2 := nn n
  have had : norm a ≤ norm d := by omega
  have hh : norm d ≤ norm c ^ 2 := by
    have hc : 32 ≤ norm c := by omega
    linarith only [hu, hd, h1, h2, hc, mul_self_le_mul_self (by decide : (0:ℤ) ≤ 32) hc,
      mul_nonneg (sub_nonneg.mpr hc) (nn c)]
  rcases le_total (norm a) (norm b) with hab|hab
  · exact from_square_height hk hq ⟨hab,hbc,hcd⟩ hh
  rcases le_total (norm a) (norm c) with hac|hac
  · exact from_square_height hk (abSwap hq) ⟨hab,hac,hcd⟩ hh
  exact from_square_height hk (bcSwap (abSwap hq)) ⟨hbc,hac,had⟩
    (hh.trans (pow_le_pow_left₀ (nn c) hac 2))

private theorem tail_max {n a b c d : R} {k : ℕ} (hk : 0 < k)
    (hq : Quad n a b c d) (hbd : norm b ≤ norm d) (hcd : norm c ≤ norm d)
    (hd : 1000*(norm a + norm n + 1) < norm d) (hr : (d-b-c)^2 = 4*(b*c+n)) :
    ExistsInRange n k := by
  rcases le_total (norm b) (norm c) with h|h
  · exact sorted_tail hk hq h hcd hd hr
  exact sorted_tail hk (bcSwap hq) h hbd hd (by linear_combination hr)

/-- A sufficiently large member of the conic orbit has D ≤ C²,
even after sorting the four entries. -/
theorem of_conic {n : R} {k : ℕ} (hk : 0 < k) (hn : HasConic n) : ExistsInRange n k := by
  obtain ⟨m,rfl⟩ := hn.four_dvd
  obtain ⟨a,_,_,_,hw⟩ := hn
  obtain ⟨p,hp⟩ := hw.seed
  obtain ⟨b,c,d,hc,hu⟩ := hp.unbounded (1000*(norm a + norm (4*m) + 1))
  have hq := hc.quad
  obtain ⟨hv, x, y, t, hl, hx, hy, hz, ht⟩ := hc
  have he : d = b+c+2*t := by
    apply mul_left_cancel₀ hv.1
    linear_combination hx + hy - hz - ht
  have ht' : t*t = b*c+4*m := by
    apply mul_left_cancel₀ (show (4*a*a : R) ≠ 0 from
      mul_ne_zero (mul_ne_zero (by decide) hv.1) hv.1)
    calc
      _ = (2*a*t)*(2*a*t) := by ring
      _ = (2*x*y+4*m)*(2*x*y+4*m) := by rw [ht]
      _ = 4*(x*x-4*m)*(y*y-4*m)+4*a*a*(4*m) := by linear_combination (4*m)*hl
      _ = _ := by rw [hx, hy]; ring
  have hr : (d-b-c)^2 = 4*(b*c+4*m) := by rw [he]; linear_combination 4*ht'
  rcases le_total (norm b) (norm c) with hbc|hcb
  · rcases le_total (norm c) (norm d) with hcd|hdc
    · exact tail_max hk hq (hbc.trans hcd) hcd (by omega) hr
    exact tail_max hk (cdSwap hq) hbc hdc (by omega) (by linear_combination hr)
  rcases le_total (norm b) (norm d) with hbd|hdb
  · exact tail_max hk hq hbd (hcb.trans hbd) (by omega) hr
  exact tail_max hk (cdSwap (bcSwap hq)) hcb hdb (by omega) (by linear_combination hr)

/-- The subcubic inequality implies a simpler cubic upper bound. -/
private theorem cubic {c d : R} {k : ℕ} (hk : 0 < k) (hc : 1 ≤ norm c)
    (hu : norm d ^ k * norm c ≤ (norm c ^ 3) ^ k) : norm d ≤ norm c ^ 3 := by
  by_contra! h
  have he := pow_lt_pow_left₀ h (pow_nonneg (nn c) 3) hk.ne'
  exact (not_le_of_gt he) ((le_mul_of_one_le_right (pow_nonneg (nn d) k) hc).trans hu)

/-- A finite norm cutoff for all four entries off the square and conic loci. -/
def cutoff (n : R) (k : ℕ) : ℕ := ((Gap.coeff n).toNat ^ k) ^ 3

theorem height {n a b c d : R} {k : ℕ} (hk : 0 < k)
    (hn : ¬ Square n) (hnc : ¬ HasConic n)
    (hq : Quad n a b c d) (ho : Sorted a b c d)
    (hu : norm d ^ k * norm c ≤ (norm c ^ 3) ^ k) : norm d ≤ cutoff n k := by
  have he := Gap.subcubic hn hnc hq ho hk hu
  have hf := Gap.coeff_ge_one hn
  simp only [cutoff, Nat.cast_pow, Int.toNat_of_nonneg (show 0 ≤ Gap.coeff n by omega)]
  exact (cubic hk (pos hq.1.2.2.1) hu).trans (pow_le_pow_left₀ (nn _) he 3)

private def edge (n a b : R) : Bool :=
  decide (a ≠ b ∧ norm a ≤ norm b) && squareB (a*b+n)

private theorem edge_iff (n a b : R) :
    edge n a b = true ↔ (a ≠ b ∧ norm a ≤ norm b) ∧ Square (a*b+n) := by
  simp only [edge, Bool.and_eq_true, decide_eq_true_eq, squareB_iff]

/-- Search sorted common-neighbor lists, testing the exponent at the last step. -/
def scan (n : R) (k N : ℕ) : Bool :=
  let vs := (disk N).filter fun a => decide (a ≠ 0)
  vs.any fun a =>
    let bs := vs.filter (edge n a)
    bs.any fun b =>
      let cs := bs.filter (edge n b)
      cs.any fun c => cs.any fun d =>
        edge n c d && decide (norm d ^ k * norm c ≤ (norm c ^ 3) ^ k)

theorem scan_iff (n : R) (k N : ℕ) :
    scan n k N = true ↔ ∃ a b c d, Quad n a b c d ∧ Sorted a b c d ∧
      norm d ^ k * norm c ≤ (norm c ^ 3) ^ k ∧ norm d ≤ N := by
  simp only [scan, List.any_eq_true, List.mem_filter, mem_disk, decide_eq_true_eq,
    Bool.and_eq_true, edge_iff]
  constructor
  · rintro ⟨a,⟨_,ha⟩,b,⟨⟨_,hb⟩,⟨ab,h₁⟩,r⟩,c,⟨⟨⟨_,hc⟩,⟨ac,_⟩,s⟩,⟨bc,h₂⟩,t⟩,
      d,⟨⟨⟨hd',hd⟩,⟨ad,_⟩,x⟩,⟨bd,_⟩,y⟩,⟨⟨cd,h₃⟩,z⟩,hu⟩
    exact ⟨a,b,c,d,⟨⟨ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩,r,s,x,t,y,z⟩,⟨h₁,h₂,h₃⟩,hu,hd'⟩
  · rintro ⟨a,b,c,d,⟨⟨ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩,r,s,x,t,y,z⟩,⟨h₁,h₂,h₃⟩,hu,hd'⟩
    have hc' := h₃.trans hd'
    have hb' := h₂.trans hc'
    exact ⟨a,⟨h₁.trans hb',ha⟩,b,⟨⟨hb',hb⟩,⟨ab,h₁⟩,r⟩,
      c,⟨⟨⟨hc',hc⟩,⟨ac,h₁.trans h₂⟩,s⟩,⟨bc,h₂⟩,t⟩,
      d,⟨⟨⟨hd',hd⟩,⟨ad,h₁.trans (h₂.trans h₃)⟩,x⟩,⟨bd,h₂.trans h₃⟩,y⟩,⟨⟨cd,h₃⟩,z⟩,hu⟩

/-- A total decision procedure at the exponent 3 - 1/k for k positive.
The cutoff is very large. The search may be impractical. -/
def test (n : R) (k : ℕ) : Bool :=
  squareB n || conicSearch n || scan n k (cutoff n k)

/-- No unproved height estimate occurs in the hypotheses. -/
theorem test_iff (n : R) {k : ℕ} (hk : 0 < k) :
    test n k = true ↔ ExistsInRange n k := by
  simp only [test, Bool.or_eq_true, squareB_iff, conicSearch_iff, scan_iff]
  constructor
  · rintro ((hs|hc)|⟨a,b,c,d,hq,ho,hu,_⟩)
    · exact of_square hk hs
    · exact of_conic hk hc
    · exact ⟨a,b,c,d,hq,ho,hu⟩
  · rintro ⟨a,b,c,d,hq,ho,hu⟩
    by_cases hn : Square n
    · exact Or.inl (Or.inl hn)
    by_cases hc : HasConic n
    · exact Or.inl (Or.inr hc)
    exact Or.inr ⟨a,b,c,d,hq,ho,hu,height hk hn hc hq ho hu⟩

end D18.Subcubic

end

/-! ## Uniform power bound over the quadratic ring

The declarations below use the same D18.R and PowerBound as the classification.
See README.md for the precise scope of the verification. -/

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

section

/-!
# An integral auxiliary family of small height

The two integer equations attached to each coefficient in the triangle
r+s<J are encoded by a rectangle of size J(J+1). The coefficient bound
uses a direct count of box points and their possible images.
-/
namespace D18.AuxLinear
open Finset

section Box
variable {I K : Type*} [Fintype I] [Fintype K]

private def dot {T : ℕ} (a : K → ℤ) (x : K → Fin (T+1)) : ℤ :=
  ∑ j, a j * (x j).val

private theorem dot_bound {T B : ℕ} {a : K → ℤ} (ha : ∀ j, |a j| ≤ (B:ℤ))
    (x : K → Fin (T+1)) : |dot a x| ≤ (↑(Fintype.card K * B * T) : ℤ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : K, (B:ℤ)*T := by
      apply sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      have hh : ((x j).val:ℤ) ≤ T := by exact_mod_cast Nat.le_of_lt_succ (x j).isLt
      exact mul_le_mul (ha j) hh (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    _ = _ := by simp [mul_assoc]

private theorem counts {S E B T : ℕ} (hs : 2*E < S) (ht : 0 < T)
    (ht' : 2*S*B ≤ T) : (2*(S*B*T)+1)^E < (T+1)^S := by
  have hm : 2*(S*B*T)+1 ≤ (T+1)^2 := by
    nlinarith only [Nat.mul_le_mul_right T ht', Nat.zero_le T]
  apply (Nat.pow_le_pow_left hm E).trans_lt
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by omega) hs

/-- A direct pigeonhole lemma for any integer matrix with more than
twice as many columns as rows. -/
theorem small_kernel (A : I → K → ℤ) {B T : ℕ} (ht : 0 < T)
    (ht' : 2*Fintype.card K*B ≤ T) (hs : 2*Fintype.card I < Fintype.card K)
    (ha : ∀ i j, |A i j| ≤ (B:ℤ)) :
    ∃ u : K → ℤ, u ≠ 0 ∧ (∀ i, ∑ j, A i j * u j = 0) ∧ (∀ j, |u j| ≤ (T:ℤ)) := by
  classical
  let L := Fintype.card K * B * T
  let φ : (K → Fin (T+1)) → I → Fin (2*L+1) := fun x i =>
    ⟨(dot (A i) x + L).toNat, by
      have hh : |dot (A i) x| ≤ (L:ℤ) := dot_bound (ha i) x
      rw [abs_le] at hh
      omega⟩
  have hcard : Fintype.card (I → Fin (2*L+1)) < Fintype.card (K → Fin (T+1)) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact counts hs ht ht'
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  refine ⟨fun j => ((x j).val:ℤ) - (y j).val, ?_, ?_, ?_⟩
  · intro hu
    apply hne
    funext j
    apply Fin.ext
    have hh := congrFun hu j
    change ((x j).val:ℤ) - (y j).val = 0 at hh
    omega
  · intro i
    have hx : |dot (A i) x| ≤ (L:ℤ) := dot_bound (ha i) x
    have hy : |dot (A i) y| ≤ (L:ℤ) := dot_bound (ha i) y
    rw [abs_le] at hx hy
    have hh := congrArg Fin.val (congrFun he i)
    change (dot (A i) x + L).toNat = (dot (A i) y + L).toNat at hh
    simp only [mul_sub, sum_sub_distrib]
    change dot (A i) x - dot (A i) y = 0
    omega
  · intro j
    change |((x j).val:ℤ) - (y j).val| ≤ (T:ℤ)
    rw [abs_le]
    omega

end Box

abbrev Half := Fin (10^7/2+1)
abbrev Col (k : ℕ) := Half × Half × Fin (k+1) × Fin (k+1)
abbrev Row (J : ℕ) := Fin 4 × Half × Fin J × Fin (J+1)

def S (k : ℕ) := (10^7/2+1)^2 * (k+1)^2
def E (J : ℕ) := 4 * (10^7/2+1) * J * (J+1)

theorem card_col (k : ℕ) : Fintype.card (Col k) = S k := by
  simp only [Col,Half,Fintype.card_prod,Fintype.card_fin,S,sq,mul_assoc]

theorem card_row (J : ℕ) : Fintype.card (Row J) = E J := by
  simp only [Row,Half,Fintype.card_prod,Fintype.card_fin,E,mul_assoc]

/-- Square coordinates parametrizing the even-total-degree exponent pairs. -/
def powers (u v : Half) : ℕ × ℕ :=
  if v.val ≤ u.val then (u.val+v.val,u.val-v.val)
  else (v.val-1-u.val,v.val+u.val+1)

theorem powers_valid (u v : Half) :
    (powers u v).1 + (powers u v).2 ≤ 10^7 ∧
    ((powers u v).1 + (powers u v).2)%2 = 0 := by
  unfold powers
  split <;> simp only <;> omega

theorem powers_inj {i j k l : Half} (h : powers i j = powers k l) : i=k ∧ j=l := by
  unfold powers at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;>
    constructor <;> apply Fin.ext <;> omega

theorem powers_full {p l : ℕ} (h : p+l ≤ 10^7) (he : (p+l)%2=0) :
    ∃ i j : Half, powers i j = (p,l) := by
  by_cases hp : l ≤ p
  · refine ⟨⟨(p+l)/2,by omega⟩,⟨(p-l)/2,by omega⟩,?_⟩
    unfold powers
    dsimp only
    split <;> simp only [Prod.mk.injEq] <;> omega
  · refine ⟨⟨(l-p)/2-1,by omega⟩,⟨(p+l)/2,by omega⟩,?_⟩
    unfold powers
    dsimp only
    split <;> simp only [Prod.mk.injEq] <;> omega

/-- Input coefficients in the four squarefree coordinates. The two
natural indices are the exponents of P and Q. -/
abbrev Table (k : ℕ) := Fin 4 → Half → ℕ → ℕ → Col k → R

/-- The two triangles in the rectangle give the real and imaginary rows. -/
def rows {k J : ℕ} (A : Table k) (i : Row J) (j : Col k) : ℤ :=
  let r := i.2.2.1.val
  let s := i.2.2.2.val
  if r+s < J then (A i.1 i.2.1 r s j).re
  else (A i.1 i.2.1 (J-1-r) (J-s) j).im

private def coordRe : R →+ ℤ where
  toFun := R.re
  map_zero' := rfl
  map_add' _ _ := rfl

private def coordIm : R →+ ℤ where
  toFun := R.im
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The weighted sum has no coefficients of total degree below J. -/
def HighOrder {k : ℕ} (A : Table k) (u : Col k → ℤ) (J : ℕ) : Prop :=
  ∀ (b : Fin 4) (t : Half) (r s : ℕ), r+s < J →
    ∑ j, A b t r s j * (u j : R) = 0

private theorem weighted_re {I : Type*} [Fintype I] (v : I → R) (u : I → ℤ) :
    (∑ i, v i * (u i : R)).re = ∑ i, (v i).re * u i := by
  change coordRe (∑ i, v i * (u i : R)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change (v i * (u i : R)).re = _
  simp

private theorem weighted_im {I : Type*} [Fintype I] (v : I → R) (u : I → ℤ) :
    (∑ i, v i * (u i : R)).im = ∑ i, (v i).im * u i := by
  change coordIm (∑ i, v i * (u i : R)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change (v i * (u i : R)).im = _
  simp

theorem high_of_rows {k J : ℕ} {A : Table k} {u : Col k → ℤ}
    (h : ∀ i : Row J, ∑ j, rows A i j * u j = 0) : HighOrder A u J := by
  intro b t r s hrs
  apply R.ext
  · have hh := h (b,t,⟨r,by omega⟩,⟨s,by omega⟩)
    rw [weighted_re, R.zero_re]
    simpa only [rows,if_pos hrs] using hh
  · have hh := h (b,t,⟨J-1-r,by omega⟩,⟨J-s,by omega⟩)
    rw [weighted_im, R.zero_im]
    have hn : ¬ (J-1-r)+(J-s) < J := by omega
    simpa only [rows,if_neg hn,show J-1-(J-1-r)=r by omega,show J-(J-s)=s by omega] using hh

/-- A modulus bound controls both integer coefficients of an element
of the ring, without adjoining a real square root. -/
theorem coordinate_bounds {z : R} {B : ℝ} (h : ‖Translate.inc z‖ ≤ B) :
    |z.re| ≤ (⌊B⌋₊:ℤ) ∧ |z.im| ≤ (⌊B⌋₊:ℤ) := by
  have hn := Translate.inc_norm z
  unfold D18.norm at hn
  push_cast at hn
  have hm := mul_self_le_mul_self (norm_nonneg _) h
  have hb := (norm_nonneg _).trans h
  have helper (x : ℤ) (hx : (x:ℝ)^2 ≤ B^2) : |x| ≤ (⌊B⌋₊ : ℤ) := by
    have hu : |(x:ℝ)| ≤ B := by rw [abs_le]; constructor <;> nlinarith
    rw [← Int.natCast_natAbs, Int.ofNat_le]
    apply Nat.le_floor
    rw [← Int.cast_natCast, Int.natCast_natAbs,Int.cast_abs]
    exact hu
  exact ⟨helper _ (by linarith [sq_nonneg (z.im:ℝ)]),
    helper _ (by linarith [sq_nonneg (z.re:ℝ),sq_nonneg (z.im:ℝ)])⟩

theorem row_bound {k J : ℕ} {A : Table k} {B : ℝ}
    (h : ∀ b t r s, r+s < J → ∀ j, ‖Translate.inc (A b t r s j)‖ ≤ B)
    (i : Row J) (j : Col k) : |rows A i j| ≤ (⌊B⌋₊ : ℤ) := by
  unfold rows
  dsimp only
  split
  · exact (coordinate_bounds (h _ _ _ _ (by assumption) j)).1
  · exact (coordinate_bounds (h _ _ _ _ (by omega) j)).2

theorem size_bound {U : ℝ} {k : ℕ} (hU : 1 ≤ U) (hk : (k:ℝ) ≤ U) :
    (S k:ℝ) ≤ Real.exp (10^8*U) := by
  have hh : (5000001:ℝ) ≤ Real.exp (10^7*U) := by
    linarith only [hU,Real.add_one_le_exp (10^7*U)]
  have he : (k:ℝ)+1 ≤ Real.exp U := by linarith only [hk,Real.add_one_le_exp U]
  unfold S
  rw [show (10^7/2+1:ℕ) = 5000001 by decide]
  push_cast
  rw [show (25000010000001:ℝ) = 5000001^2 by norm_num]
  apply (mul_le_mul (pow_le_pow_left₀ (by norm_num) hh 2)
    (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _) (sq_nonneg _)).trans
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith only [hU]

private theorem box_size {U : ℝ} {k B : ℕ} (hU : 1 ≤ U) (hk : (k:ℝ) ≤ U)
    (hb : (B:ℝ) ≤ Real.exp (10^11*U)) :
    (S k : ℝ) * (↑(2*S k*B):ℝ) ≤ Real.exp (10^13*U) := by
  have hs := size_bound hU hk
  have h2 : (2:ℝ) ≤ Real.exp U := by linarith only [hU,Real.add_one_le_exp U]
  push_cast
  have hv := mul_le_mul h2 hs (by positivity) (Real.exp_pos _).le
  have ht := mul_le_mul hv hb (by positivity) (by positivity)
  apply (mul_le_mul hs ht (by positivity) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hU]

private theorem l1 {K : Type*} [Fintype K] {u : K → ℤ} {T : ℕ}
    (hu : ∀ j, |u j| ≤ (T:ℤ)) : (∑ j, |(u j:ℝ)|) ≤ (Fintype.card K:ℝ)*T := by
  calc
    _ ≤ ∑ _j : K, (T:ℝ) := by
      apply sum_le_sum
      intro j _
      exact_mod_cast hu j
    _ = _ := by simp

/-- Under the matrix-entry estimate in Section 3, the auxiliary family
exists, has order J in all four coordinates simultaneously and satisfies
the required bound on the sum of absolute coefficients. -/
theorem auxiliary {k J : ℕ} {U : ℝ} (hj : J = 100*k) (hU : 1 ≤ U) (hk : (k:ℝ) ≤ U)
    (A : Table k)
    (hA : ∀ b t r s, r+s < J → ∀ j, ‖Translate.inc (A b t r s j)‖ ≤ Real.exp (10^11*U)) :
    ∃ u : Col k → ℤ, u ≠ 0 ∧ HighOrder A u J ∧
      (∑ j, |(u j:ℝ)|) ≤ Real.exp (10^13*U) := by
  let B := ⌊Real.exp (10^11*U)⌋₊
  have hb : 1 ≤ B := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_exp_iff.mpr (by linarith only [hU])
  have hd : 124*E J < S k := Uniform.dimension hj
  have hs : 2*Fintype.card (Row J) < Fintype.card (Col k) := by
    rw [card_row,card_col]
    omega
  have ht : 0 < 2*S k*B := by
    have hh : 0 < S k := by omega
    exact Nat.mul_pos (Nat.mul_pos (by decide) hh) hb
  obtain ⟨u,hu,ho,hl⟩ := small_kernel (rows A) ht (by rw [card_col]) hs (row_bound hA)
  refine ⟨u,hu,high_of_rows ho,?_⟩
  have hm := l1 hl
  rw [card_col] at hm
  exact hm.trans (box_size hU hk (Nat.floor_le (Real.exp_pos _).le))

/-- Comparison of the binomial coefficient-sum estimate with the
exponential matrix bound. The index d can be max i j. -/
theorem entry_bound {D z : R} {L U ν : ℝ} {d q : ℕ}
    (hν : 0 ≤ ν) (hn : 1 + ν ≤ Real.exp L) (hL : 1 ≤ L) (hU : L ≤ U)
    (hd : (d:ℝ)*L ≤ 2*U) (hq : q ≤ 10^7)
    (hD : ‖Translate.inc D‖ ≤ Real.exp (10^9*U))
    (hz : ‖Translate.inc z‖ ≤ ‖Translate.inc D‖ * 2^q * (20*(1+ν))^(d*q) * (1+ν)^q) :
    ‖Translate.inc z‖ ≤ Real.exp (10^11*U) := by
  have hp : 0 ≤ L := by linarith only [hL]
  have hu : 0 ≤ U := hp.trans hU
  have h2 : (2:ℝ) ≤ Real.exp L := by linarith only [hL,Real.add_one_le_exp L]
  have h20 : (20:ℝ) ≤ Real.exp (20*L) := by linarith only [hL,Real.add_one_le_exp (20*L)]
  have he : 20*(1+ν) ≤ Real.exp (21*L) := by
    rw [show 21*L = 20*L+L by ring,Real.exp_add]
    exact mul_le_mul h20 hn (by linarith only [hν]) (Real.exp_pos _).le
  have h1 := mul_le_mul hD (pow_le_pow_left₀ (by norm_num) h2 q)
    (by positivity) (Real.exp_pos _).le
  have h3 := mul_le_mul h1 (pow_le_pow_left₀ (by positivity) he (d*q))
    (by positivity) (by positivity)
  have h4 := mul_le_mul h3 (pow_le_pow_left₀ (by positivity) hn q)
    (by positivity) (by positivity)
  apply (hz.trans h4).trans
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have hq' : (q:ℝ) ≤ 10^7 := by exact_mod_cast hq
  linarith only [hu,mul_le_mul_of_nonneg_right hq' hu,
    mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) q)]

/-- Combine the denominator estimate and binomial majorant with the
integer pigeonhole argument, for the exact dimensions of Section 3.
Only coefficients in the lower triangle need the indicated majorant. -/
theorem auxiliary_from_majorant {k J i j : ℕ} {a b c n : R} {m L H : ℝ}
    (hj : J = 100*k) (hm : 1 ≤ m) (hk : (k:ℝ) ≤ m)
    (hi : (i:ℝ) ≤ 2*m) (hj' : (j:ℝ) ≤ 2*m)
    (hH : 0 ≤ H) (hL : 1 ≤ L)
    (ha : ‖Translate.inc a‖ ≤ ‖Translate.inc c‖)
    (hb : ‖Translate.inc b‖ ≤ ‖Translate.inc c‖)
    (hc : ‖Translate.inc c‖ = Real.exp H)
    (hn : 1 + ‖Translate.inc n‖ ≤ Real.exp L)
    (A : Table k)
    (hA : ∀ p t r s, r+s < J → ∀ w,
      ‖Translate.inc (A p t r s w)‖ ≤
        ‖Translate.inc (n^(10000000*(i+j)) * (a*b*c)^10000000)‖ * 2^10000000 *
        (20*(1+‖Translate.inc n‖))^(max i j * 10000000) * (1+‖Translate.inc n‖)^10000000) :
    ∃ u : Col k → ℤ, u ≠ 0 ∧ HighOrder A u J ∧
      (∑ w, |(u w:ℝ)|) ≤ Real.exp (10^13*(m*L+H)) := by
  have hp : 0 ≤ L := by linarith only [hL]
  have hU : L ≤ m*L+H := by linarith only [le_mul_of_one_le_left hp hm,hH]
  have hV : m ≤ m*L+H := by
    linarith only [le_mul_of_one_le_right (by linarith only [hm] : 0 ≤ m) hL,hH]
  have hd : (↑(max i j):ℝ)*L ≤ 2*(m*L+H) := by
    rw [Nat.cast_max]
    linarith only [mul_le_mul_of_nonneg_right (max_le hi hj') hp,hH]
  have hD := Translate.scale_upper ha hb hc
    (by linarith only [hn] : ‖Translate.inc n‖ ≤ Real.exp L) hH hp
    (by linarith only [hi,hj'] : (i:ℝ)+j ≤ 4*m)
  apply auxiliary hj (hL.trans hU) (hk.trans hV)
  intro p t r s hrs w
  exact entry_bound (norm_nonneg _) hn hL hU hd (by decide : 10000000 ≤ 10^7)
    hD (hA p t r s hrs w)

end D18.AuxLinear

end

section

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

end

section

/-!
# Weighted selection of a prime factor

The indices are occurrences in a factor list, so repeated factors count
with their full multiplicities. We multiply the weights of Section 6
by H throughout. The hypotheses bound sums over the entire factor list.
-/
namespace D18.Uniform
open Polynomial LocalMultiplicity

/-- The factor list contains one positive order for which both the
degree and logarithmic height are small per unit order. -/
theorem weighted_selection {ι : Type*} (s : Finset ι) (f r : ι → ℕ) (L : ι → ℝ)
    {H J U : ℝ} (hH : 0 < H) (hJ : 0 < J) (hU : 10^490 * U < J * H)
    (hL : ∀ i ∈ s, 0 ≤ L i)
    (hd : (∑ i ∈ s, (f i : ℝ)) ≤ 10^16 * J)
    (hl : (∑ i ∈ s, L i) ≤ 10^36 * U)
    (hr : J / 200 ≤ ∑ i ∈ s, (r i : ℝ)) :
    ∃ i ∈ s, 0 < r i ∧ f i ≤ 10^21 * r i ∧ 10^229 * L i ≤ r i * H := by
  by_contra hn
  have hw (i : ι) (hi : i ∈ s) :
      10^21 * (r i : ℝ) * H ≤ (f i : ℝ) * H + 10^250 * L i := by
    have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) (f i)) hH.le
    have h₂ := hL i hi
    by_cases hr₀ : 0 < r i
    · by_cases hf : f i ≤ 10^21 * r i
      · have hh : r i * H < 10^229 * L i :=
          lt_of_not_ge (fun he => hn ⟨i,hi,hr₀,hf,he⟩)
        linarith only [hh,h₁]
      · have hh : 10^21 * (r i : ℝ) < f i := by exact_mod_cast lt_of_not_ge hf
        linarith only [mul_lt_mul_of_pos_right hh hH,h₂]
    · rw [Nat.eq_zero_of_not_pos hr₀, Nat.cast_zero, mul_zero, zero_mul]
      linarith only [h₁,h₂]
  have hsum := Finset.sum_le_sum hw
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  linarith only [hsum, mul_le_mul_of_nonneg_right hr hH.le, mul_le_mul_of_nonneg_right hd hH.le,
    hl, hU, mul_pos hJ hH]

/-- The constant term after both translations is the value at the center. -/
theorem translate_constant {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (u v : B) (P : (A[X])[X]) :
    ((translate ψ u v P).coeff 0).coeff 0 =
      (eval₂ (mapRingHom ψ) (C v) P).eval u := by
  unfold translate
  rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C,
    zero_add, eval_map, ← eval₂_map]
  have hc : compRingHom (X+C u) (C v) = C v := by rw [coe_compRingHom_apply, C_comp]
  rw [← hc, eval₂_at_apply, coe_compRingHom_apply, eval_comp, eval_add, eval_X,
    eval_C, zero_add, hc, eval_map]

/-- Apply the weighted selection and the multiplicity resultant together
over ℤ[√-2]. For a list of prime bivariate factors P, f may denote the
total degree, and r is any certified lower bound on the order at (u,v).
A selected factor actually vanishes simply and defines a smooth graph.
The conclusion includes the height and degree bounds for the next step. -/
theorem select_smooth {ι : Type*} (s : Finset ι) (P : ι → (R[X])[X]) (f r : ι → ℕ)
    (hp : ∀ i ∈ s, Prime (P i)) (hf : ∀ i ∈ s, (P i).natDegree ≤ f i)
    {H J U : ℝ} (hH : 10^100 ≤ H) (hJ : 0 < J) (hU : 10^490 * U < J * H)
    {u v : ℂ} (hu : H / 2 ≤ Real.log ‖u‖)
    (hd : (∑ i ∈ s, (f i : ℝ)) ≤ 10^16 * J)
    (hl : (∑ i ∈ s, Real.log (height Translate.inc (P i))) ≤ 10^36 * U)
    (hr : J / 200 ≤ ∑ i ∈ s, (r i : ℝ))
    (ho : ∀ i ∈ s, ∀ j k : ℕ, j + k < r i →
      ((translate Translate.inc u v (P i)).coeff k).coeff j = 0) :
    ∃ i ∈ s, Prime (P i) ∧ r i = 1 ∧ 0 < (P i).natDegree ∧
      (P i).natDegree ≤ f i ∧ f i ≤ 10^21 ∧
      10^229 * Real.log (height Translate.inc (P i)) ≤ H ∧
      (eval₂ (mapRingHom Translate.inc) (C v) (P i)).eval u = 0 ∧
      (eval₂ (mapRingHom Translate.inc) (C v) (P i).derivative).eval u ≠ 0 := by
  have hψ : ∀ a : R, a ≠ 0 → 1 ≤ ‖Translate.inc a‖ := fun _ h => Translate.discrete h
  have hL (i : ι) (hi : i ∈ s) : 0 ≤ Real.log (height Translate.inc (P i)) :=
    Real.log_nonneg (one_le_height Translate.inc hψ (hp i hi).ne_zero)
  obtain ⟨i,hi,hr₀,hdeg,hsmall⟩ :=
    weighted_selection s f r _ (by linarith only [hH] : 0 < H) hJ hU hL hd hl hr
  have hz : (eval₂ (mapRingHom Translate.inc) (C v) (P i)).eval u = 0 :=
    (translate_constant Translate.inc u v (P i)).symm.trans (ho i hi 0 0 hr₀)
  have he : 10^60 * Real.log (height Translate.inc (P i)) ≤ r i * H := by
    linarith only [hsmall, hL i hi]
  have hpos := degree_positive Translate.inc hψ (hp i hi).ne_zero hH hu hr₀ he (ho i hi)
  obtain ⟨hr',hs⟩ := selected_factor Translate.inc hψ (hp i hi) hH hu hr₀
    ((hf i hi).trans hdeg) he (ho i hi) hz
  rw [hr', mul_one] at hdeg
  rw [hr', Nat.cast_one, one_mul] at hsmall
  exact ⟨i,hi,hp i hi,hr',hpos,hf i hi,hdeg,hsmall,hz,hs⟩

private theorem scale_coeff (P : (ℂ[X])[X]) (j : ℕ) :
    (P.comp (C X * X)).coeff j = X^j * P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← mul_assoc, ← C_pow, ← C_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial,
      coeff_monomial, coeff_monomial]
    split <;> first | subst n; ring | simp

private theorem scale_order (P : (ℂ[X])[X]) (r : ℕ) :
    HasOrder X r P ↔ (C X)^r ∣ P.comp (C X * X) := by
  rw [← C_pow, C_dvd_iff_dvd_coeff]
  unfold HasOrder
  apply forall_congr'
  intro j
  rw [scale_coeff]
  rcases le_total r j with h|h
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    exact iff_of_true (one_dvd _) (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  rw [show (X:ℂ[X])^r = X^j * X^(r-j) by rw [← pow_add, Nat.add_sub_of_le h]]
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).symm

private theorem CX_iff (P : (ℂ[X])[X]) :
    C X ∣ P ↔ P.map (evalRingHom 0) = 0 := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp only [coeff_map, coeff_zero, coe_evalRingHom, ← coeff_zero_eq_eval_zero,
    X_dvd_iff]

private theorem lower_prod {ι : Type*} (s : Finset ι) (P : ι → (ℂ[X])[X]) (r : ι → ℕ)
    (h : ∀ i ∈ s, HasOrder X (r i) (P i))
    (h' : ∀ i ∈ s, ¬ HasOrder X (r i + 1) (P i)) :
    ∃ B : (ℂ[X])[X], (∏ i ∈ s, P i).comp (C X * X) = C X ^ (∑ i ∈ s, r i) * B ∧
        ¬ C X ∣ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,by simp,?_⟩
    rw [CX_iff, Polynomial.map_one]
    exact one_ne_zero
  | @insert i s hi ih =>
    obtain ⟨B,hB,hB'⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => h' j (Finset.mem_insert_of_mem hj))
    obtain ⟨A,hA⟩ := (scale_order _ _).mp (h i (Finset.mem_insert_self _ _))
    have hA' : ¬ C X ∣ A := by
      rintro ⟨t,ht⟩
      apply h' i (Finset.mem_insert_self _ _)
      exact (scale_order _ _).mpr ⟨t,by rw [hA, ht, pow_succ, mul_assoc]⟩
    refine ⟨A*B,?_,?_⟩
    · rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_comp, hB, hA, pow_add]
      ring
    · rw [CX_iff, Polynomial.map_mul]
      exact mul_ne_zero (mt (CX_iff _).mpr hA') (mt (CX_iff _).mpr hB')

/-- For a product with certified exact factor orders, any lower bound
on the order of the product is a lower bound on the sum of orders.
This follows by sending Y to XY and factoring the exact power of X. -/
theorem order_sum_bound {ι : Type*} (s : Finset ι) (P : ι → (ℂ[X])[X]) (r : ι → ℕ)
    (h : ∀ i ∈ s, HasOrder X (r i) (P i))
    (h' : ∀ i ∈ s, ¬ HasOrder X (r i + 1) (P i))
    {m : ℕ} (hm : HasOrder X m (∏ i ∈ s, P i)) : m ≤ ∑ i ∈ s, r i := by
  obtain ⟨B,hB,hB'⟩ := lower_prod s P r h h'
  by_contra! hlt
  have hh := (pow_dvd_pow (C X : (ℂ[X])[X]) (show (∑ i ∈ s, r i) + 1 ≤ m from hlt)).trans
    ((scale_order _ _).mp hm)
  rw [hB, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))] at hh
  exact hB' hh

private theorem translated_prod {ι : Type*} (s : Finset ι) (P : ι → (R[X])[X]) (u v : ℂ) :
    translate Translate.inc u v (∏ i ∈ s, P i) =
      ∏ i ∈ s, translate Translate.inc u v (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [translate]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← ih]
    unfold translate
    rw [Polynomial.map_mul, mul_comp]

theorem translated_order_sum {ι : Type*} (s : Finset ι) (P : ι → (R[X])[X])
    (r : ι → ℕ) {u v : ℂ}
    (ho : ∀ i ∈ s, ∀ j k : ℕ, j + k < r i →
      ((translate Translate.inc u v (P i)).coeff k).coeff j = 0)
    (he : ∀ i ∈ s, ∃ j k : ℕ, j + k = r i ∧
      ((translate Translate.inc u v (P i)).coeff k).coeff j ≠ 0)
    {m : ℕ} (hm : ∀ j k : ℕ, j + k < m →
      ((translate Translate.inc u v (∏ i ∈ s, P i)).coeff k).coeff j = 0) :
    m ≤ ∑ i ∈ s, r i := by
  have h := hasOrder_iff_coeff.mpr hm
  rw [translated_prod] at h
  refine order_sum_bound s _ r (fun i hi => hasOrder_iff_coeff.mpr (ho i hi)) ?_ h
  intro i hi h'
  obtain ⟨j,k,hjk,hne⟩ := he i hi
  exact hne (hasOrder_iff_coeff.mp h' j k (by omega))

/-- Product version with degree and order sums obtained inside Lean.
The logarithmic height input is the factor estimate from Mahler
measure, stated separately from the height bound on the product.
The degree in this version is the degree in the second variable. -/
theorem select_product {ι : Type*} (s : Finset ι) (P : ι → (R[X])[X]) (r : ι → ℕ)
    (hp : ∀ i ∈ s, Prime (P i)) {H J U : ℝ} (hH : 10^100 ≤ H) (hJ : 0 < J)
    (hU : 10^490 * U < J * H) (hJU : J ≤ U)
    {u v : ℂ} (hu : H / 2 ≤ Real.log ‖u‖)
    {D : ℝ} (hD : ((∏ i ∈ s, P i).natDegree : ℝ) ≤ D) (hd : D ≤ 10^16 * J)
    (hheight : Real.log (height Translate.inc (∏ i ∈ s, P i)) ≤ 10^35 * U)
    (hfactor : (∑ i ∈ s, Real.log (height Translate.inc (P i))) ≤
        Real.log (height Translate.inc (∏ i ∈ s, P i)) + 2 * D * Real.log 2)
    (ho : ∀ i ∈ s, ∀ j k : ℕ, j + k < r i →
      ((translate Translate.inc u v (P i)).coeff k).coeff j = 0)
    (he : ∀ i ∈ s, ∃ j k : ℕ, j + k = r i ∧
      ((translate Translate.inc u v (P i)).coeff k).coeff j ≠ 0)
    {m : ℕ} (hm : J/200 ≤ m) (horder : ∀ j k : ℕ, j + k < m →
      ((translate Translate.inc u v (∏ i ∈ s, P i)).coeff k).coeff j = 0) :
    ∃ i ∈ s, Prime (P i) ∧ r i = 1 ∧ 0 < (P i).natDegree ∧
      (P i).natDegree ≤ 10^21 ∧ 10^229 * Real.log (height Translate.inc (P i)) ≤ H ∧
      (eval₂ (mapRingHom Translate.inc) (C v) (P i)).eval u = 0 ∧
      (eval₂ (mapRingHom Translate.inc) (C v) (P i).derivative).eval u ≠ 0 := by
  have hsum : (∑ i ∈ s, ((P i).natDegree : ℝ)) ≤ 10^16 * J := by
    have hh := hD.trans hd
    rw [natDegree_prod s P (fun i hi => (hp i hi).ne_zero), Nat.cast_sum] at hh
    exact hh
  have hl : (∑ i ∈ s, Real.log (height Translate.inc (P i))) ≤ 10^36 * U := by
    have hD₀ := (Nat.cast_nonneg _).trans hD
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [hfactor,hheight,mul_le_mul_of_nonneg_left hlog hD₀,hd,hJ,hJU]
  have hr : J/200 ≤ ∑ i ∈ s, (r i : ℝ) := by
    have hh := translated_order_sum s P r ho he horder
    rw [← Nat.cast_sum]
    exact hm.trans (Nat.cast_le.mpr hh)
  obtain ⟨i,hi,hp',hr',hpos,_,hd',hl',hz,hs⟩ :=
    select_smooth s P (fun i => (P i).natDegree) r hp (fun _ _ => le_rfl) hH hJ hU hu
      hsum hl hr ho
  exact ⟨i,hi,hp',hr',hpos,hd',hl',hz,hs⟩

private theorem translate_nonzero {P : (R[X])[X]} (hp : P ≠ 0) (u v : ℂ) :
    translate Translate.inc u v P ≠ 0 := by
  intro h
  have hh := congrArg (fun q : (ℂ[X])[X] => q.comp (X-C (C v))) h
  simp only [translate, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel,
    comp_X, zero_comp] at hh
  apply hp
  apply Polynomial.ext
  intro j
  have hc := congrArg (fun q : (ℂ[X])[X] => q.coeff j) hh
  simp only [coeff_map, coeff_zero, RingHom.comp_apply, coe_compRingHom_apply] at hc
  have ht := congrArg (fun q : ℂ[X] => q.comp (X-C u)) hc
  simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, zero_comp] at ht
  apply Polynomial.ext
  intro k
  have hz := congrArg (fun q : ℂ[X] => q.coeff k) ht
  simp only [coe_mapRingHom, coeff_map, coeff_zero] at hz
  rw [coeff_zero, coeff_zero]
  by_contra hn
  have ha := Translate.discrete hn
  rw [hz, norm_zero] at ha
  exact not_le.mpr zero_lt_one ha

/-- Exact orders required by the product lemma exist for every
nonzero factor, because translation preserves nonvanishing. -/
theorem exists_order {P : (R[X])[X]} (hp : P ≠ 0) (u v : ℂ) :
    ∃ r : ℕ, (∀ j k : ℕ, j + k < r →
      ((translate Translate.inc u v P).coeff k).coeff j = 0) ∧
      ∃ j k : ℕ, j + k = r ∧ ((translate Translate.inc u v P).coeff k).coeff j ≠ 0 := by
  classical
  have h : ∃ r : ℕ, ∃ j k : ℕ, j+k = r ∧
      ((translate Translate.inc u v P).coeff k).coeff j ≠ 0 := by
    by_contra hn
    apply translate_nonzero hp u v
    apply Polynomial.ext
    intro k
    rw [coeff_zero]
    apply Polynomial.ext
    intro j
    rw [coeff_zero]
    exact not_not.mp (fun hne => hn ⟨j+k,j,k,rfl,hne⟩)
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  intro j k hjk
  exact not_not.mp (fun hne => Nat.find_min h hjk ⟨j,k,rfl,hne⟩)

/-- Product selection without any separate order data for the factors. -/
theorem select_auto {ι : Type*} (s : Finset ι) (P : ι → (R[X])[X])
    (hp : ∀ i ∈ s, Prime (P i)) {H J U : ℝ} (hH : 10^100 ≤ H) (hJ : 0 < J)
    (hU : 10^490 * U < J * H) (hJU : J ≤ U)
    {u v : ℂ} (hu : H / 2 ≤ Real.log ‖u‖)
    {D : ℝ} (hD : ((∏ i ∈ s, P i).natDegree : ℝ) ≤ D) (hd : D ≤ 10^16 * J)
    (hheight : Real.log (height Translate.inc (∏ i ∈ s, P i)) ≤ 10^35 * U)
    (hfactor : (∑ i ∈ s, Real.log (height Translate.inc (P i))) ≤
        Real.log (height Translate.inc (∏ i ∈ s, P i)) + 2 * D * Real.log 2)
    {m : ℕ} (hm : J/200 ≤ m) (horder : ∀ j k : ℕ, j + k < m →
      ((translate Translate.inc u v (∏ i ∈ s, P i)).coeff k).coeff j = 0) :
    ∃ i ∈ s, Prime (P i) ∧ 0 < (P i).natDegree ∧
      (P i).natDegree ≤ 10^21 ∧ 10^229 * Real.log (height Translate.inc (P i)) ≤ H ∧
      (eval₂ (mapRingHom Translate.inc) (C v) (P i)).eval u = 0 ∧
      (eval₂ (mapRingHom Translate.inc) (C v) (P i).derivative).eval u ≠ 0 := by
  classical
  have ha (i : ι) (hi : i ∈ s) := exists_order (hp i hi).ne_zero u v
  choose! r ho he using ha
  obtain ⟨i,hi,hp',_,hpos,hd',hl',hz,hs⟩ :=
    select_product s P r hp hH hJ hU hJU hu hD hd hheight hfactor ho he hm horder
  exact ⟨i,hi,hp',hpos,hd',hl',hz,hs⟩

end D18.Uniform

end

section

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

/-- Two strict complex height inequalities give the full counterexample data. -/
theorem regime_of_violation {n a b c d : R} (hn : n ≠ 0)
    (hq : Quad n a b c d) (hs : Sorted a b c d)
    (hc : (3+‖inc n‖)^exponent < ‖inc c‖) (hd : ‖inc c‖^exponent < ‖inc d‖) :
    Nonempty (Regime n) := by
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

/-- A violation produces both centers, indices and small parameters. -/
theorem regime_of_failure {n : R} (hn : n ≠ 0)
    (h : ¬ PowerBound n (threshold n exponent) exponent) : Nonempty (Regime n) := by
  obtain ⟨a,b,c,d,hq,hs,hc,hd⟩ := from_violation h
  exact regime_of_violation hn hq hs hc hd

end D18.Uniform
end

end

section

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

end

section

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

end

section

/-! ## Connecting the two determinants to the decision procedure

This section states the construction interface and the implication
from that interface. The direct proof below excludes its input regime.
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

/-- The links between a bounded kernel vector, the translated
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
The final section supplies the construction argument unconditionally. -/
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

end

/-!
# Direct auxiliary polynomial proof over the complex embedding

We adapt the integer-polynomial argument in the first proof of Problem
1.7(d) in this repository. A separate integer system treats each
coordinate of the coefficient equations. All polynomial norms in the
elimination argument are still computed over the integers. The sign
argument and inversion at the two complex centers are proved below.
-/

/- Lean 4.19 uses several earlier mathlib names. This local notation selects
   the 4.19 spelling or proof term on that release. Both alternatives prove
   the same statement. It is used only inside proofs. -/
local macro "dnCompat% " legacy:term:max modern:term:max : term =>
  if Lean.version.minor == 19 then pure legacy else pure modern

/- In 4.19 clearing denominators can leave a polynomial identity that
   the newer field_simp normalizer already closes. -/
local macro "dnFieldRing" : tactic =>
  if Lean.version.minor == 19 then `(tactic| (field_simp; ring)) else `(tactic| field_simp)

theorem Dn.add_suffix_le {α : Type*} [AddCommMonoid α] [PartialOrder α]
    [IsOrderedAddMonoid α] {a b : α} (h : a ≤ b) (c : α) : a + c ≤ b + c :=
  add_le_add h (le_refl c)

theorem Dn.add_prefix_le {α : Type*} [AddCommMonoid α] [PartialOrder α]
    [IsOrderedAddMonoid α] {a b : α} (h : a ≤ b) (c : α) : c + a ≤ c + b :=
  add_le_add (le_refl c) h

/-! Dn.Sylvester -/
section
/-!
The multiplicity calculation in sections 8, 11 and 18.
The matrix is given in coefficient order 0,1,... with the P block first.
No degree hypotheses on the input polynomials are needed for the divisibility.
For the usual resultant the two size parameters are the respective degrees.

Rather than sorting the row contributions of each determinant term, charge
each column its deficit below a + b and deduct the deficit of its assigned
row.  Each row occurs once, so the resulting lower bound is independent of
the permutation.  This also proves the version for unequal orders.
-/

noncomputable section
namespace Dn.Sylvester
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

/-- On translated bivariate input of order r, all terms below degree
r(r-1) of the univariate determinant vanish. -/
theorem discriminant_coeff_zero {r d : ℕ} {P : (R[X])[X]}
    (hr : r ≤ d) (hp : ∀ i j : ℕ, i + j < r → (P.coeff j).coeff i = 0)
    {k : ℕ} (hk : k < r * (r-1)) :
    (resultant P P.derivative d (d-1)).coeff k = 0 := by
  exact X_pow_dvd_iff.mp
    (power_dvd_resultant_derivative hr (hasOrder_iff_coeff.mpr hp)) k hk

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
  classical
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp [diag]
  · intro σ _ hn
    have hu : ∃ i, (σ i).val < i.val := by
      by_contra h
      have hle : ∀ i ∈ (univ : Finset (Fin k)), i.val ≤ (σ i).val :=
        fun i _ => le_of_not_gt (fun hlt => h ⟨i, hlt⟩)
      have he := (Finset.sum_eq_sum_iff_of_le hle).mp (Equiv.sum_comp σ Fin.val).symm
      exact hn (Equiv.ext fun i => Fin.ext (he i (mem_univ i)).symm)
    obtain ⟨i, hi⟩ := hu
    rw [Finset.prod_eq_zero (f := fun i => T (σ i) i) (mem_univ i) (low _ _ hi), mul_zero]
  · simp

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
  conv_rhs => rw [Polynomial.as_sum_range' _ k hd, Finset.sum_mul, (dnCompat% finset_sum_coeff finsetSum_coeff)]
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
    simp only [matrix, shiftCol, Matrix.of_apply, hi, (dnCompat% if_true ite_true)]
    rw [sum_shiftCol h, mul_comp, pow_comp, X_comp]
  · have h : (X^(i.val-n) * Q).natDegree < n+m :=
      lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X_pow]; omega)
    simp only [matrix, shiftCol, Matrix.of_apply, (dnCompat% if_neg ite_eq_right) hi]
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

/-- An intersection bound at an arbitrary point with the height calculation
kept entirely on the original resultant. -/
theorem order_at_point [Nontrivial S] (f : R →+* S) (u v : S)
    {P Q : (R[X])[X]} {a b m n : ℕ} (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ n)
    (ha : a ≤ m) (hb : b ≤ n) (hP : HasOrder X a (translate f u v P))
    (hQ : HasOrder X b (translate f u v Q)) :
    (X-C u) ^ (a*b) ∣ (resultant P Q m n).map f := by
  have h := power_dvd_resultant ha hb hP hQ
  rw [resultant_translate f u v hp hq] at h
  have h' := _root_.map_dvd (compRingHom (X-C u)) h
  simp only [coe_compRingHom_apply, pow_comp, X_comp, comp_assoc, add_comp,
    C_comp, sub_add_cancel, comp_X] at h'
  exact h'

/-- The order bound at an algebraic center in Section 8, valid even when
the coefficient ring is extended in taking the center. -/
theorem order_at_point_deriv [Nontrivial S] (f : R →+* S) (u v : S)
    {P : (R[X])[X]} {r d : ℕ} (hp : P.natDegree ≤ d) (hr : r ≤ d)
    (h : ∀ i j : ℕ, i + j < r → ((translate f u v P).coeff j).coeff i = 0) :
    (X-C u) ^ (r * (r-1)) ∣ (resultant P P.derivative d (d-1)).map f := by
  have hq := (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hp 1)
  have hP := hasOrder_iff_coeff.mpr h
  apply order_at_point f u v hp hq hr (Nat.sub_le_sub_right hr 1) hP
  rw [translate_derivative]
  exact hP.deriv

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

end Dn.Sylvester
end
end

/-! Dn.Resultant -/
section
/-!
Quantitative determinant estimates and the arithmetic step for the
Sylvester calculation. Coefficient sizes here are ordinary natural numbers.
They are formed before translating the point, and the proof uses the row
sums instead of bounding all determinant terms by a common maximum.
-/
noncomputable section
namespace Dn.Sylvester
open Finset Polynomial
variable {R : Type*} [CommRing R]

/-- Basic inequalities also obeyed by iterated sums of absolute coefficients. -/
structure Size (R : Type*) [CommRing R] where
  val : R → ℕ
  zero : val 0 = 0
  one : val 1 = 1
  neg : ∀ a, val (-a) = val a
  add : ∀ a b, val (a+b) ≤ val a + val b
  mul : ∀ a b, val (a*b) ≤ val a * val b

namespace Size
def int : Size ℤ where
  val := Int.natAbs
  zero := rfl
  one := rfl
  neg := Int.natAbs_neg
  add := Int.natAbs_add_le
  mul := fun a b => (Int.natAbs_mul a b).le

variable (N : Size R)

theorem sum_le {I : Type*} (s : Finset I) (f : I → R) :
    N.val (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (N.add _ _).trans (Nat.add_le_add_left ih _)

theorem prod_le {I : Type*} (s : Finset I) (f : I → R) :
    N.val (∏ i ∈ s, f i) ≤ ∏ i ∈ s, N.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.one]
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (N.mul _ _).trans (Nat.mul_le_mul_left _ ih)

def l1 (p : R[X]) : ℕ := p.sum fun _ a => N.val a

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
    exact (N.l1_add _ _).trans (Nat.add_le_add_left ih _)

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
  let f : (I → I) → ℕ := fun g => ∏ i, N.val (A i (g i))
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
  apply Nat.mul_le_mul
  · rw [show N.l1 P ^ n = ∏ _i : Fin n, N.l1 P by simp]
    apply (dnCompat% Finset.prod_le_prod Finset.prod_le_prod₀) (fun _ _ => Nat.zero_le _)
    intro i _
    simp only [matrix, Matrix.of_apply, (dnCompat% Fin.coe_castAdd Fin.val_castAdd), i.isLt, (dnCompat% if_true ite_true)]
    exact (N.partial_l1_le _ _).trans (N.l1_X_pow_mul_le _ _)
  · rw [show N.l1 Q ^ m = ∏ _i : Fin m, N.l1 Q by simp]
    apply (dnCompat% Finset.prod_le_prod Finset.prod_le_prod₀) (fun _ _ => Nat.zero_le _)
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
    exact Nat.add_le_add_right ih _

theorem l1_derivative_le (P : R[X]) {d : ℕ} (h : P.natDegree ≤ d) :
    N.l1 P.derivative ≤ d*N.l1 P := by
  have hd : P.derivative.natDegree < d+1 :=
    Nat.lt_succ_of_le ((natDegree_derivative_le P).trans (by omega))
  have hz : P.derivative.coeff d = 0 := by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h), zero_mul]
  rw [N.l1_range _ (d+1) hd, N.l1_range P (d+1) (by omega), Finset.sum_range_succ,
    hz, N.zero, add_zero, Finset.sum_range_succ' (fun i => N.val (P.coeff i)) d, mul_add]
  apply le_add_right
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [coeff_derivative, mul_comm d]
  apply (N.mul _ _).trans
  rw [← Nat.cast_succ]
  exact Nat.mul_le_mul_left _ ((N.val_natCast_le (i+1)).trans (mem_range.mp hi))

theorem resultant_derivative_le (P : R[X]) {d : ℕ} (h : P.natDegree ≤ d) :
    N.val (resultant P P.derivative d (d-1)) ≤ N.l1 P ^ (d-1) * (d*N.l1 P)^d := by
  apply (N.resultant_le _ _ _ _).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (N.l1_derivative_le P h) _)

end Size

/-- Bundle the multiplier coefficients in a row relation as a polynomial. -/
private def bundle {k : ℕ} (a : Fin k → R) : R[X] :=
  ∑ i, C (a i) * X^i.val

private theorem bundle_coeff {k : ℕ} (a : Fin k → R) (i : Fin k) :
    (bundle a).coeff i.val = a i := by
  rw [bundle, (dnCompat% finset_sum_coeff finsetSum_coeff), Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have h : j.val ≠ i.val := fun h => hj (Fin.ext h)
    simp [C_mul_X_pow_eq_monomial, coeff_monomial, h]
  · simp

private theorem bundle_high {k i : ℕ} (a : Fin k → R) (hi : k ≤ i) :
    (bundle a).coeff i = 0 := by
  rw [bundle, (dnCompat% finset_sum_coeff finsetSum_coeff)]
  apply Finset.sum_eq_zero
  intro j _
  simp [C_mul_X_pow_eq_monomial, coeff_monomial, (show j.val ≠ i by omega)]

private theorem bundle_mul {k : ℕ} (a : Fin k → R) (p : R[X]) (j : ℕ) :
    (bundle a * p).coeff j = ∑ i, a i * (X^i.val * p).coeff j := by
  rw [bundle, Finset.sum_mul, (dnCompat% finset_sum_coeff finsetSum_coeff)]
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

theorem resultant_ne_zero {P Q : (ℤ[X])[X]} {n : ℕ} (hp : Irreducible P)
    (hq : Q.natDegree ≤ n) (hnd : ¬ P ∣ Q) :
    resultant P Q P.natDegree n ≠ 0 :=
  resultant_ne_zero_of_prime hp.prime hq hnd

theorem resultant_derivative_ne_zero {P : (ℤ[X])[X]} (hp : Irreducible P)
    (hd : P.natDegree ≠ 0) :
    resultant P P.derivative P.natDegree (P.natDegree-1) ≠ 0 :=
  resultant_derivative_ne_zero_of_prime hp.prime hd

end Dn.Sylvester
end
end

/-! Dn.RootBound -/
section
noncomputable section
namespace Dn
open Polynomial
theorem root_power_height {x : ℂ} {B : ℝ} (hx : 1 < ‖x‖) {r : ℕ} {P : ℤ[X]} (hp : P ≠ 0)
    (hd : (X - C x) ^ r ∣ P.map (Int.castRingHom ℂ))
    (h : ∀ i, |(P.coeff i : ℝ)| ≤ B) :
    (‖x‖ - 1) ^ r ≤ B := by
  have hlead : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hn : (Int.castRingHom ℂ) P.leadingCoeff ≠ 0 := by
    change (P.leadingCoeff : ℂ) ≠ 0
    exact_mod_cast hlead
  have he := D18.LocalMultiplicity.leading_bound_of_root_power hx hd (B := B) (fun i => by
    rw [coeff_map]
    simpa using h i)
  rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hn] at he
  have h1 : (1:ℝ) ≤ ‖(Int.castRingHom ℂ) P.leadingCoeff‖ := by
    simp only [Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hlead
  exact (le_mul_of_one_le_left (pow_nonneg (sub_nonneg.mpr hx.le) _) h1).trans he

end Dn
end
end

/-! Dn.Graph -/
section
/-!
The last elimination in §8 in a form that only needs finite jets.
A polynomial v in X stands for the degree < r Taylor polynomial of the graph.
The entries of the matrix W must be formed before any column replacement.
-/
noncomputable section
namespace Dn
open Polynomial Matrix Finset
namespace Sylvester
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Adjugate identity, allowing coefficients that are not rational. -/
theorem dvd_det_mul_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (v : ι → R) (d : R)
    (h : ∀ i, d ∣ (M *ᵥ v) i) (j : ι) : d ∣ M.det * v j := by
  have hh : d ∣ (M.adjugate *ᵥ (M *ᵥ v)) j :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _
  rw [mulVec_mulVec, adjugate_mul, (dnCompat% Matrix.smul_mulVec_assoc Matrix.smul_mulVec), Matrix.one_mulVec] at hh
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
      simp only [matrix, of_apply, (dnCompat% if_pos ite_eq_left) hi]
      rw [eval₂_fin φ v hdeg, eval₂_mul]
      exact dvd_mul_of_dvd_right hp _
    · have hdeg : (X^(i.val-n) * Q).natDegree < n+m := by
        apply lt_of_le_of_lt natDegree_mul_le
        rw [natDegree_X_pow]
        omega
      simp only [matrix, of_apply, (dnCompat% if_neg ite_eq_right) hi]
      rw [eval₂_fin φ v hdeg, eval₂_mul]
      exact dvd_mul_of_dvd_right hq _
  have h := dvd_det_mul_of_mulVec M powers d row ⟨0,hpos⟩
  rw [resultant, φ.map_det]
  simpa only [powers, pow_zero, mul_one] using h

theorem coeff_le_l1 (T : ℤ[X]) (i : ℕ) :
    |(T.coeff i : ℝ)| ≤ (Size.int.l1 T : ℝ) := by
  rw [← Int.cast_abs, ← (dnCompat% Int.cast_natAbs Nat.cast_natAbs)]
  apply Nat.cast_le.mpr
  by_cases h : T.coeff i = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun j => (T.coeff j).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_support_iff.mpr h)

end Sylvester
open Sylvester

theorem coprime_at_nonzero {t : ℂ[X]} {x : ℂ} (ht : t.eval x ≠ 0) :
    IsCoprime (X - C x) t := by
  have hh : X - C x ∣ C (t.eval x) - t := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  obtain ⟨k, hk⟩ := hh
  refine ⟨C (t.eval x)⁻¹ * k, C (t.eval x)⁻¹, ?_⟩
  calc
    _ = C (t.eval x)⁻¹ * ((X - C x) * k + t) := by ring
    _ = 1 := by rw [← hk, sub_add_cancel, ← C.map_mul, inv_mul_cancel₀ ht, map_one]

/-- Transfer the order of the high-order linear combination to the original
determinant. The auxiliary column coefficients may be irrational. -/
theorem order_original_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ[X]) (e : ι → ℂ[X]) (x : ℂ) (r : ℕ)
    (j : ι) (hj : (e j).eval x ≠ 0)
    (hr : ∀ i, (X - C x)^r ∣ ∑ k, M i k * e k) :
    (X - C x)^r ∣ M.det :=
  (coprime_at_nonzero hj).pow_left.dvd_of_dvd_mul_right
    (dvd_det_mul_of_mulVec M e _ hr j)

/-- Coefficient change from integers and substitution of a polynomial graph. -/
def graphHom (v : ℂ[X]) : (ℤ[X])[X] →+* ℂ[X] :=
  eval₂RingHom (mapRingHom (Int.castRingHom ℂ)) v

/-- Finite version of the final contradiction of Theorem 8.
The determinant is taken over integers *before* evaluating on the graph.
The degree parameters can include padding, even when W has degree zero.
A nonzero resultant is incompatible with the indicated small heights. -/
theorem graph_height {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ℤ[X])[X]) (W : Matrix ι ι (ℤ[X])[X])
    (v : ℂ[X]) (e : ι → ℂ[X]) (j : ι)
    {x : ℂ} (hx : 1 < ‖x‖) {r m n : ℕ}
    (hm : F.natDegree ≤ m) (hn : W.det.natDegree ≤ n) (hpos : 0 < n+m)
    (hne : resultant F W.det m n ≠ 0)
    (hj : (e j).eval x ≠ 0)
    (hF : (X - C x)^r ∣ graphHom v F)
    (hW : ∀ i, (X - C x)^r ∣ ∑ k, graphHom v (W i k) * e k) :
    (‖x‖-1)^r ≤ (Size.int.poly.l1 F : ℝ)^n * (Size.int.poly.l1 W.det : ℝ)^m := by
  have hdet : (X - C x)^r ∣ graphHom v W.det := by
    rw [RingHom.map_det]
    exact order_original_det _ e x r j hj hW
  have hd := dvd_resultant_of_eval (mapRingHom (Int.castRingHom ℂ)) v
    ((X - C x)^r) hm hn hpos hF hdet
  have low := root_power_height hx hne hd (coeff_le_l1 _)
  apply low.trans
  have upper : Size.int.l1 (resultant F W.det m n) ≤
      Size.int.poly.l1 F ^ n * Size.int.poly.l1 W.det ^ m :=
    Size.int.poly.resultant_le F W.det m n
  exact_mod_cast upper

end Dn
end
end

/-! Dn.SmallCurve -/
section
/-!
§8, extraction of a simple factor. We use explicit base B for the norm
and D for the degree cost. This proof includes the case where the
degree in the second variable is smaller than the multiplicity.
-/
noncomputable section
namespace Dn
open Polynomial Sylvester Finset

abbrev bheight (P : (ℤ[X])[X]) := Size.int.poly.l1 P

def Vanishes (P : (ℤ[X])[X]) (x y : ℂ) (r : ℕ) : Prop :=
  ∀ i j : ℕ, i + j < r →
    ((translate (Int.castRingHom ℂ) x y P).coeff j).coeff i = 0

theorem leading_height_le (P : (ℤ[X])[X]) :
    Size.int.l1 P.leadingCoeff ≤ bheight P := by
  change Size.int.poly.val P.leadingCoeff ≤ Size.int.poly.l1 P
  rw [Size.l1_range _ P (P.natDegree+1) (by omega), sum_range_succ, coeff_natDegree]
  omega

private theorem top_shift {R : Type*} [CommRing R] [IsDomain R]
    (P : R[X]) (t : R) {d : ℕ} (h : P.natDegree ≤ d) :
    (P.comp (X+C t)).coeff d = P.coeff d := by
  rcases h.eq_or_lt with he|hl
  · subst d
    have hh := coeff_comp_degree_mul_degree (p := P) (q := X + C t)
      (by rw [natDegree_X_add_C]; decide)
    simpa only [natDegree_X_add_C, mul_one, leadingCoeff_X_add_C,
      one_pow, coeff_natDegree] using hh
  · rw [coeff_eq_zero_of_natDegree_lt (show (P.comp (X+C t)).natDegree < d by
          rw [natDegree_comp,natDegree_X_add_C,mul_one]; exact hl),
        coeff_eq_zero_of_natDegree_lt hl]

theorem leading_order {P : (ℤ[X])[X]} {x y : ℂ} {r : ℕ}
    (h : Vanishes P x y r) :
    (X-C x)^(r-P.natDegree) ∣ P.leadingCoeff.map (Int.castRingHom ℂ) := by
  have hh := hasOrder_iff_coeff.mpr h P.natDegree
  unfold translate at hh
  rw [top_shift _ _ natDegree_map_le, coeff_map, coeff_natDegree] at hh
  change X ^ (r-P.natDegree) ∣
    (P.leadingCoeff.map (Int.castRingHom ℂ)).comp (X+C x) at hh
  have ht := _root_.map_dvd (compRingHom (X-C x)) hh
  simpa only [coe_compRingHom_apply, pow_comp, X_comp, comp_assoc, add_comp,
    C_comp, sub_add_cancel, comp_X] using ht

theorem height_le_of_order {P : (ℤ[X])[X]} {x y : ℂ} {r : ℕ}
    (hx : 1 < ‖x‖) (hp : Irreducible P) (h : Vanishes P x y r) :
    (‖x‖-1) ^ (r-P.natDegree) ≤ (bheight P : ℝ) := by
  apply (root_power_height hx (leadingCoeff_ne_zero.mpr hp.ne_zero)
    (leading_order h) (coeff_le_l1 _)).trans
  exact Nat.cast_le.mpr (leading_height_le P)

/-- The determinant and its norm are taken over the integers. Only the
order calculation moves the point to the origin and extends scalars. -/
theorem derivative_height {P : (ℤ[X])[X]} {x y : ℂ} {r : ℕ}
    (hx : 1 < ‖x‖) (hp : Irreducible P)
    (hr : 0 < r) (hd : r ≤ P.natDegree) (h : Vanishes P x y r) :
    (‖x‖-1)^(r*(r-1)) ≤ (bheight P : ℝ)^(P.natDegree-1) *
      (P.natDegree * (bheight P : ℝ))^P.natDegree := by
  have hn := resultant_derivative_ne_zero hp (by omega)
  have ho := order_at_point_deriv (Int.castRingHom ℂ) x y le_rfl hd h
  apply (root_power_height hx hn ho (coeff_le_l1 _)).trans
  have he : Size.int.l1 (resultant P P.derivative P.natDegree (P.natDegree-1))
      ≤ bheight P ^ (P.natDegree-1) * (P.natDegree * bheight P)^P.natDegree :=
    Size.int.poly.resultant_derivative_le P le_rfl
  exact_mod_cast he

private theorem numerical_upper {B H : ℝ} {d D r : ℕ} (hB : 2 ≤ B)
    (hH : 0 ≤ H) (h : H ≤ B^(D*r)) (hd : d ≤ D*r) :
    H^(d-1) * (d*H)^d ≤ B^(3*D^2*r^2) := by
  have hb : 1 ≤ B := by linarith
  have hp : 0 ≤ B := by linarith
  have h1 : (d:ℝ) ≤ B^(D*r) := by
    have hh : (D*r:ℕ) ≤ 2^(D*r) := Nat.lt_two_pow_self.le
    apply le_trans (b := (2:ℝ)^(D*r))
    · exact_mod_cast hd.trans hh
    · exact pow_le_pow_left₀ (by norm_num) hB _
  calc
    _ ≤ (B^(D*r))^(d-1) * (B^(D*r) * B^(D*r))^d := by gcongr
    _ = B^(D*r*(d-1)+(D*r+D*r)*d) := by rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ B^(3*D^2*r^2) := by
      apply pow_le_pow_right₀ hb
      calc
        _ ≤ D*r*(D*r)+(D*r+D*r)*(D*r) := by gcongr; omega
        _ = _ := by ring

private theorem scale_lt {B : ℝ} {x : ℂ} {D k j : ℕ} (hB : 2 ≤ B)
    (hx : B^(32*D^2) < ‖x‖-1) (hk : k ≠ 0) (hj : j ≤ 32*D^2*k) :
    B^j < (‖x‖-1)^k := by
  apply lt_of_le_of_lt (pow_le_pow_right₀ (by linarith : 1 ≤ B) hj)
  rw [pow_mul]
  exact pow_lt_pow_left₀ hx (pow_nonneg (by linarith) _) hk

theorem small_factor_simple {P : (ℤ[X])[X]} {x y : ℂ} {B : ℝ} {D r : ℕ}
    (hD : 1 ≤ D) (hB : 2 ≤ B) (hx : B^(32*D^2) < ‖x‖-1)
    (hp : Irreducible P) (hr : 0 < r) (ho : Vanishes P x y r)
    (hd : P.natDegree ≤ D*r) (hh : (bheight P : ℝ) ≤ B^(D*r)) :
    r = 1 ∧ 0 < P.natDegree := by
  have hx' : 1 < ‖x‖ := by
    have : 0 ≤ B^(32*D^2) := pow_nonneg (by linarith) _
    linarith
  have hhalf : r < 2 * P.natDegree := by
    by_contra! hsmall
    have h1 : D*r ≤ 32*D^2*(r-P.natDegree) := by
      calc
        D*r ≤ D*(2*(r-P.natDegree)) := Nat.mul_le_mul_left _ (by omega)
        _ = (2*D)*(r-P.natDegree) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)
    exact not_le_of_gt (scale_lt hB hx (by omega) h1) ((height_le_of_order hx' hp ho).trans hh)
  refine ⟨?_, by omega⟩
  by_contra hr1
  let s := min P.natDegree r
  have hs : 2 ≤ s := le_min (by omega) (by omega)
  have hs' : r ≤ 2*s := by unfold s; simp only [min_def]; split <;> omega
  have horder : Vanishes P x y s :=
    fun i j hij => ho i j (lt_of_lt_of_le hij (min_le_right _ _))
  have hl := derivative_height hx' hp (by omega) (min_le_left _ _) horder
  have ha : r^2 ≤ 8*(s*(s-1)) := by
    have hle : r^2 ≤ (2*s)^2 := Nat.pow_le_pow_left hs' _
    have ht : s-1+1 = s := by omega
    nlinarith [congrArg (fun z : ℕ => s*z) ht]
  have h2 : 3*D^2*r^2 ≤ 32*D^2*(s*(s-1)) := by
    calc
      _ ≤ 3*D^2*(8*(s*(s-1))) := Nat.mul_le_mul_left _ ha
      _ = 24 * (D^2*(s*(s-1))) := by ring
      _ ≤ 32 * (D^2*(s*(s-1))) := by gcongr; norm_num
      _ = _ := by ring
  exact not_le_of_gt (scale_lt hB hx (Nat.mul_ne_zero (by omega) (by omega)) h2)
    (hl.trans (numerical_upper hB (by positivity) hh hd))

theorem Vanishes.at_center {P : (ℤ[X])[X]} {x y : ℂ} {r : ℕ}
    (ho : Vanishes P x y r) (hr : 0 < r) : (graphHom (C y) P).eval x = 0 := by
  have hh := ho 0 0 hr
  rw [translate, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_comp,
    eval_add, eval_X, eval_C, zero_add, eval_map] at hh
  let ψ := mapRingHom (Int.castRingHom ℂ)
  let χ := compRingHom (X+C x)
  change eval 0 (eval₂ (χ.comp ψ) (C y) P) = 0 at hh
  rw [← eval₂_map] at hh
  have he : χ (C y) = C y := C_comp
  rw [← he, eval₂_at_apply] at hh
  simp only [χ, coe_compRingHom_apply, eval_comp, eval_add, eval_X, eval_C, zero_add] at hh
  change eval x (eval₂ ψ (C y) P) = 0
  rw [eval₂_eq_eval_map]
  exact hh

theorem smooth_factor {P : (ℤ[X])[X]} {x y : ℂ} {B : ℝ} {D : ℕ}
    (hB : 2 ≤ B) (hx : B^(32*D^2) < ‖x‖-1)
    (hp : Irreducible P) (ho : Vanishes P x y 1)
    (hpos : 0 < P.natDegree) (hd : P.natDegree ≤ D) (hh : (bheight P : ℝ) ≤ B^D) :
    (graphHom (C y) P.derivative).eval x ≠ 0 := by
  intro he
  have h0 : X-C x ∣ graphHom (C y) P := dvd_iff_isRoot.mpr (ho.at_center (by decide))
  have h1 : X-C x ∣ graphHom (C y) P.derivative := dvd_iff_isRoot.mpr he
  have hv := dvd_resultant_of_eval (mapRingHom (Int.castRingHom ℂ)) (C y)
    (X-C x) (P := P) (Q := P.derivative) le_rfl (natDegree_derivative_le P) (by omega) h0 h1
  have h2 := resultant_derivative_ne_zero hp hpos.ne'
  have hx' : 1 < ‖x‖ := by
    have := pow_nonneg (by linarith : 0 ≤ B) (32*D^2)
    linarith
  have hl := root_power_height hx' h2 (r := 1) (by rw [pow_one]; exact hv) (coeff_le_l1 _)
  rw [pow_one] at hl
  have upper : Size.int.l1 (resultant P P.derivative P.natDegree (P.natDegree-1))
      ≤ bheight P ^ (P.natDegree-1) * (P.natDegree * bheight P)^P.natDegree :=
    Size.int.poly.resultant_derivative_le P le_rfl
  have up := Nat.cast_le (α := ℝ) |>.mpr upper
  push_cast at up
  have hh' := numerical_upper (r := 1) (d := P.natDegree) (D := D) hB
    (by positivity : 0 ≤ (bheight P : ℝ)) (by simpa using hh) (by simpa using hd)
  exact not_le_of_gt hx (((hl.trans up).trans hh').trans (pow_le_pow_right₀ (by linarith) (by
    simp only [one_pow, mul_one]
    exact Nat.mul_le_mul_right _ (by decide))))

/-- Weighted factor selection. The costs t measure height in units of log B.
The strict budget permits zero-order factors and arbitrary repetitions.
Both parts of the translated graph test are conclusions. -/
theorem select_smooth {ι : Type*} [Fintype ι] (P : ι → (ℤ[X])[X])
    (t r : ι → ℕ) {x y : ℂ} {B : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hB : 2 ≤ B) (hx : B^(32*D^2) < ‖x‖-1)
    (hp : ∀ i, Irreducible (P i)) (ho : ∀ i, Vanishes (P i) x y (r i))
    (hh : ∀ i, (bheight (P i) : ℝ) ≤ B^(t i))
    (budget : ∑ i, ((P i).natDegree + t i) < D * ∑ i, r i) :
    ∃ i, r i = 1 ∧ t i ≤ D ∧ 0 < (P i).natDegree ∧ (P i).natDegree ≤ D ∧
      (bheight (P i) : ℝ) ≤ B^D ∧ (graphHom (C y) (P i)).eval x = 0 ∧
      (graphHom (C y) (P i).derivative).eval x ≠ 0 := by
  rw [Finset.mul_sum] at budget
  obtain ⟨i,_,hi⟩ := Finset.exists_lt_of_sum_lt budget
  have hr : 0 < r i := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hi; omega)
  have hdeg : (P i).natDegree ≤ D*r i := by omega
  have hheight : (bheight (P i) : ℝ) ≤ B^(D*r i) :=
    (hh i).trans (pow_le_pow_right₀ (by linarith) (by omega))
  obtain ⟨hr1,hd⟩ := small_factor_simple hD hB hx (hp i) hr (ho i) hdeg hheight
  have h1 := ho i
  rw [hr1,mul_one] at hdeg hheight
  rw [hr1] at h1
  have hcost : t i ≤ D := by rw [hr1,mul_one] at hi; omega
  exact ⟨i,hr1,hcost,hd,hdeg,hheight,(ho i).at_center hr,
    smooth_factor hB hx (hp i) h1 hd hdeg hheight⟩

end Dn
end
end

/-! Dn.Lift -/
section
/-!
The local graph in §8 in finite order.  A degree < r solution modulo
(X-C x)^r exists by taking one correction of degree k at stage k.
The proof gives a polynomial, with a uniqueness result modulo the
same power, without introducing convergent power series.
-/

noncomputable section
namespace Dn
open Polynomial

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
  obtain ⟨q,hq⟩ := (dnCompat% binomExpansion binom_expansion) F v (t^k*C a)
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

theorem graphHom_as_eval (v : ℂ[X]) (F : (ℤ[X])[X]) :
    graphHom v F = (F.map (mapRingHom (Int.castRingHom ℂ))).eval v :=
  eval₂_eq_eval_map _

/-- Polynomial graph through the given center to any requested finite order. -/
theorem graph_lift (F : (ℤ[X])[X]) {x y : ℂ}
    (hz : (graphHom (C y) F).eval x = 0)
    (hd : (graphHom (C y) F.derivative).eval x ≠ 0) (r : ℕ) :
    ∃ v : ℂ[X], v.eval x = y ∧ (X-C x)^r ∣ graphHom v F := by
  by_cases hr : r = 0
  · exact ⟨C y, eval_C, by simp [hr]⟩
  rw [graphHom_as_eval] at hz
  rw [graphHom_as_eval, ← derivative_map] at hd
  obtain ⟨v,hv,_,hdiv⟩ := hensel_graph hz hd (show 0 < r by omega)
  exact ⟨v,hv,by rw [graphHom_as_eval]; exact hdiv⟩

/-- Two jets through the same smooth center agree to the requested order. -/
theorem graph_lift_unique {F : (ℤ[X])[X]} {x y : ℂ} {v w : ℂ[X]} {r : ℕ}
    (hd : (graphHom (C y) F.derivative).eval x ≠ 0)
    (hv : v.eval x = y) (hw : w.eval x = y)
    (hp : (X-C x)^r ∣ graphHom v F) (hq : (X-C x)^r ∣ graphHom w F) :
    (X-C x)^r ∣ w - v := by
  let G := F.map (mapRingHom (Int.castRingHom ℂ))
  rw [graphHom_as_eval, ← derivative_map] at hd
  rw [graphHom_as_eval] at hp hq
  have hn : (G.derivative.eval v).eval x ≠ 0 := by rw [eval_on_graph hv]; exact hd
  obtain ⟨q, he⟩ := (dnCompat% binomExpansion binom_expansion) G v (w-v)
  rw [add_sub_cancel] at he
  have hdiv : (X-C x)^r ∣ (w - v) * (G.derivative.eval v + q * (w-v)) := by
    rw [show (w - v) * (G.derivative.eval v + q * (w-v)) = G.eval w - G.eval v by
      rw [he]; ring]
    exact dvd_sub hq hp
  have heval : (G.derivative.eval v + q * (w-v)).eval x ≠ 0 := by
    simpa [eval_add, eval_mul, eval_sub, hv, hw] using hn
  exact (coprime_at_nonzero heval).pow_left.dvd_of_dvd_mul_right hdiv

open Sylvester

/-- At a center too large for the derivative resultant, all roots in the
second coordinate are simple. This avoids assuming a local graph. -/
theorem smooth_at_large_center {F : (ℤ[X])[X]} {x y : ℂ}
    (hp : Irreducible F) (hd : F.natDegree ≠ 0) (hx : 1 < ‖x‖)
    (hsize : (Size.int.poly.l1 F : ℝ)^(F.natDegree-1) *
      ((F.natDegree : ℝ) * Size.int.poly.l1 F)^F.natDegree < ‖x‖-1)
    (hz : (graphHom (C y) F).eval x = 0) :
    (graphHom (C y) F.derivative).eval x ≠ 0 := by
  intro hz'
  have hn := resultant_derivative_ne_zero hp hd
  have hdiv := dvd_resultant_of_eval (mapRingHom (Int.castRingHom ℂ)) (C y)
    (X-C x) (le_refl F.natDegree) (natDegree_derivative_le F)
    (by omega) (dvd_iff_isRoot.mpr hz) (dvd_iff_isRoot.mpr hz')
  have hl := root_power_height hx hn (r := 1) (by rw [pow_one]; exact hdiv) (coeff_le_l1 _)
  rw [pow_one] at hl
  have hu : Size.int.l1 (resultant F F.derivative F.natDegree (F.natDegree-1)) ≤
      Size.int.poly.l1 F ^ (F.natDegree-1) *
      (F.natDegree * Size.int.poly.l1 F) ^ F.natDegree :=
    Size.int.poly.resultant_derivative_le F le_rfl
  apply not_le_of_gt hsize
  apply hl.trans
  exact_mod_cast hu

theorem Sylvester.HasOrder.eval_dvd {R : Type*} [CommRing R] {x v : R} {P : R[X]} {r : ℕ}
    (ho : HasOrder x r P) (hv : x ∣ v) : x^r ∣ P.eval v := by
  rw [eval_eq_sum, Polynomial.sum_def]
  apply Finset.dvd_sum
  intro i _
  apply dvd_trans (pow_dvd_pow x (show r ≤ r-i+i by omega))
  rw [pow_add]
  exact mul_dvd_mul (ho _) (pow_dvd_pow_of_dvd hv _)

theorem graph_subst_translation (F : (ℤ[X])[X]) (x y : ℂ) (v : ℂ[X]) :
    (graphHom v F).comp (X+C x) =
    (translate (Int.castRingHom ℂ) x y F).eval (v.comp (X+C x)-C y) := by
  rw [translate, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel, eval_map]
  let ψ := mapRingHom (Int.castRingHom ℂ)
  let χ := compRingHom (X+C x)
  rw [graphHom_as_eval]
  change χ ((F.map ψ).eval v) = eval₂ (χ.comp ψ) (χ v) F
  rw [← eval₂_map, eval₂_at_apply]

/-- Pulling a high total order back along any graph through the center
preserves the lower bound. This applies to every finite lift. -/
theorem graph_order {F : (ℤ[X])[X]} {x y : ℂ} {v : ℂ[X]} {r : ℕ}
    (ho : ∀ i j : ℕ, i + j < r →
      ((translate (Int.castRingHom ℂ) x y F).coeff j).coeff i = 0)
    (hv : v.eval x = y) : (X-C x)^r ∣ graphHom v F := by
  have hh : X ∣ v.comp (X+C x) - C y := by
    simpa [C_0] using
      (dvd_iff_isRoot.mpr (show IsRoot (v.comp (X+C x) - C y) (0:ℂ) by
        simp [IsRoot.def, eval_comp, hv]))
  have he := (hasOrder_iff_coeff.mpr ho).eval_dvd hh
  rw [← graph_subst_translation] at he
  have h' := _root_.map_dvd (compRingHom (X-C x)) he
  simpa only [coe_compRingHom_apply, pow_comp, X_comp, comp_assoc, add_comp,
    C_comp, sub_add_cancel, comp_X] using h'

/-- Orders are lost by at most the number of differentiations. -/
theorem graph_order_derivative {F : (ℤ[X])[X]} {x y : ℂ} {v : ℂ[X]} {r : ℕ}
    (ho : ∀ i j : ℕ, i + j < r →
      ((translate (Int.castRingHom ℂ) x y F).coeff j).coeff i = 0)
    (hv : v.eval x = y) (m : ℕ) :
    (X-C x)^(r-m) ∣ derivative^[m] (graphHom v F) :=
  pow_sub_dvd_iterate_derivative_of_pow_dvd m (graph_order ho hv)

namespace Jet
local notation "R₂" => (ℤ[X])[X]

/-- Partial differentiation in the coefficient variable. -/
def dx (P : R₂) : R₂ := P.sum fun i a => monomial i a.derivative

theorem dx_add (P Q : R₂) : dx (P+Q) = dx P + dx Q := by
  unfold dx
  apply sum_add_index <;> simp

theorem dx_monomial (a : ℤ[X]) (n : ℕ) :
    dx (monomial n a) = monomial n a.derivative := by
  unfold dx
  rw [sum_monomial_index]
  simp

theorem graph_monomial (v : ℂ[X]) (a : ℤ[X]) (n : ℕ) :
    graphHom v (monomial n a) = a.map (Int.castRingHom ℂ) * v^n :=
  eval₂_monomial _ _

/-- Chain rule with the numerators still over the integers. -/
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
def Q (F : R₂) (a b : ℕ) : R₂ := (a : R₂) * X * F.derivative - (b : R₂) * C X * dx F

/-- The nonnegative exponents may include a common shift of the Laurent
supports. This multiplies all columns by the same unit at a torus point. -/
def M (v : ℂ[X]) (a b : ℕ) := X^a * v^b

/-- Cleared numerator recurrence in Section 8. -/
def cleared (F L : R₂) (a b : ℕ) : ℕ → R₂
  | 0 => L
  | s+1 =>
    B F * delta F (cleared F L a b s) +
    (B F * Q F a b - (2*s) * delta F (B F)) * cleared F L a b s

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
  simp only [B, Q, map_mul, map_sub, graph_x, graph_y, map_natCast]
  have h := deriv_power X a
  rw [derivative_X, mul_one] at h
  linear_combination
    v * graphHom v F.derivative * v^b * h +
    X * graphHom v F.derivative * X^a * deriv_power v b

/-- Product-rule identity for the differentiated cleared numerator.
Keeping the error terms is necessary because the graph is a finite jet. -/
private theorem product_step (D W M P q dp db : ℂ[X]) (k : ℕ) :
    D^(k+2)*W.derivative - M * (D*dp + (D*q - k*db)*P) =
    D^2 * (D^k*W - M*P).derivative - k*D*D.derivative*(D^k*W - M*P) +
    D*(D*M.derivative - M*q)*P +
    M*D*(D*P.derivative - dp) -
    k*M*(D*D.derivative - db)*P := by
  rw [derivative_sub, derivative_mul, derivative_mul, pow_add]
  linear_combination -(D*W) * deriv_power D k

private theorem delta_div {F : R₂} {v : ℂ[X]} {t : ℂ[X]} {r : ℕ}
    (ho : t^r ∣ graphHom v F) (P : R₂) :
    t^(r-1) ∣ graphHom v (B F) * (graphHom v P).derivative - graphHom v (delta F P) := by
  rw [delta_error]
  exact dvd_mul_of_dvd_left (pow_sub_one_dvd_derivative_of_pow_dvd ho) _

/-- Cleared derivative on a finite graph. This is the order-r version of
the rational-function identity in §8. Every polynomial in 'cleared' has
integer coefficients, even before restriction to the graph. -/
theorem derivative_cleared {F : R₂} {v : ℂ[X]} {t : ℂ[X]} {r : ℕ}
    (ho : t^r ∣ graphHom v F) (L : R₂) (a b s : ℕ) :
    t^(r-s) ∣ graphHom v (B F)^(2*s) * derivative^[s] (M v a b * graphHom v L) -
      M v a b * graphHom v (cleared F L a b s) := by
  induction s with
  | zero => simp [cleared]
  | succ s ih =>
    have hpr : t^(r-(s+1)) ∣ t^(r-1) := pow_dvd_pow _ (by omega)
    have hD := pow_sub_one_dvd_derivative_of_pow_dvd ih
    rw [show r-s-1 = r-(s+1) by omega] at hD
    have hm : t^(r-1) ∣ graphHom v (B F) * (M v a b).derivative -
        M v a b * graphHom v (Q F a b) := by
      rw [monomial_error]
      exact dvd_mul_of_dvd_left (pow_sub_one_dvd_derivative_of_pow_dvd ho) _
    rw [Function.iterate_succ_apply', Nat.mul_succ, cleared]
    simp only [map_add, map_sub, map_mul, map_natCast, map_ofNat]
    have he := product_step (graphHom v (B F)) (derivative^[s] (M v a b * graphHom v L))
      (M v a b) (graphHom v (cleared F L a b s)) (graphHom v (Q F a b))
      (graphHom v (delta F (cleared F L a b s))) (graphHom v (delta F (B F))) (2*s)
    rw [Nat.cast_mul, Nat.cast_ofNat] at he
    rw [he]
    apply dvd_sub
    · apply dvd_add
      · apply dvd_add
        · apply dvd_sub
          · exact dvd_mul_of_dvd_right hD _
          · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : r-(s+1) ≤ r-s)).trans ih) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hpr.trans hm) _) _
      · exact dvd_mul_of_dvd_right (hpr.trans (delta_div ho _)) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hpr.trans (delta_div ho _)) _) _

open Finset
variable {N : ℕ}

/-- The arithmetic Wronskian polynomial W₁ uses the original columns. -/
def W (F : R₂) (L : Fin N → R₂) (a b : Fin N → ℕ) :
    Matrix (Fin N) (Fin N) R₂ :=
  Matrix.of fun i j => cleared F (L j) (a j) (b j) i.val

def combination (v : ℂ[X]) (L : Fin N → R₂) (a b : Fin N → ℕ)
    (e : Fin N → ℂ) : ℂ[X] :=
  ∑ j, C (e j) * (M v (a j) (b j) * graphHom v (L j))

private theorem iter_deriv_combination (v : ℂ[X]) (L : Fin N → R₂)
    (a b : Fin N → ℕ) (e : Fin N → ℂ) (s : ℕ) :
    derivative^[s] (combination v L a b e) =
      ∑ j, C (e j) * derivative^[s] (M v (a j) (b j) * graphHom v (L j)) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]
    simp only [derivative_C_mul, Function.iterate_succ_apply']

theorem row_vanishing {F : R₂} {v t : ℂ[X]} {q r : ℕ}
    (ho : t^q ∣ graphHom v F) {L : Fin N → R₂} {a b : Fin N → ℕ} {e : Fin N → ℂ}
    (hcomb : t^q ∣ combination v L a b e) (i : Fin N) (hr : r+i.val ≤ q) :
    t^r ∣ ∑ j, graphHom v (W F L a b i j) * (C (e j) * M v (a j) (b j)) := by
  have ht := pow_sub_dvd_iterate_derivative_of_pow_dvd i.val hcomb
  have hpow : t^r ∣ t^(q-i.val) := pow_dvd_pow _ (by omega)
  have hc := dvd_mul_of_dvd_right (hpow.trans ht) (graphHom v (B F)^(2*i.val))
  rw [iter_deriv_combination, Finset.mul_sum] at hc
  suffices hh : t^r ∣
      (∑ j, graphHom v (B F)^(2*i.val) *
        (C (e j) * derivative^[i.val] (M v (a j) (b j) * graphHom v (L j)))) -
      ∑ j, graphHom v (W F L a b i j) * (C (e j) * M v (a j) (b j)) by
    simpa only [sub_sub_cancel] using dvd_sub hc hh
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  have hh := dvd_mul_of_dvd_left
    (hpow.trans (derivative_cleared ho (L j) (a j) (b j) i.val)) (C (e j))
  simp only [W, Matrix.of_apply]
  convert hh using 1
  ring

/-- Finite graph version of the last Wronskian bound. Multipliers e can
be arbitrary reals. The right side uses only the original integer rows.
The condition F ∤ W₁ corresponds to nonzero restriction to the graph. -/
theorem wronskian_height {F : R₂} {v : ℂ[X]} {x : ℂ} {q r : ℕ}
    (hp : Irreducible F) (hd : 0 < F.natDegree) (hx : 1 < ‖x‖) (hy : v.eval x ≠ 0)
    (ho : (X-C x)^q ∣ graphHom v F) {L : Fin N → R₂} {a b : Fin N → ℕ} {e : Fin N → ℂ}
    (hcomb : (X-C x)^q ∣ combination v L a b e) (j : Fin N) (hj : e j ≠ 0)
    (hr : r+N ≤ q+1) (hne : ¬ F ∣ (W F L a b).det) :
    (‖x‖-1)^r ≤ (Size.int.poly.l1 F : ℝ)^(W F L a b).det.natDegree *
      (Size.int.poly.l1 (W F L a b).det : ℝ)^F.natDegree := by
  have hx' : x ≠ 0 := by intro hz; norm_num [hz] at hx
  have hjn := j.isLt
  refine graph_height F (W F L a b) v (fun k => C (e k) * M v (a k) (b k)) j hx
    le_rfl le_rfl (by omega) (resultant_ne_zero hp le_rfl hne) ?_ ?_ ?_
  · simp only [M, eval_mul, eval_C, eval_pow, eval_X]
    exact mul_ne_zero hj (mul_ne_zero (pow_ne_zero _ hx') (pow_ne_zero _ hy))
  · exact (pow_dvd_pow _ (by omega : r ≤ q)).trans ho
  · intro i
    exact row_vanishing ho hcomb i (by omega)

end Jet
end Dn

namespace Dn.Jet
open Polynomial Sylvester Finset
local notation "R₂" => (ℤ[X])[X]
variable {N : ℕ}

/-- The Laurent expansion after multiplication by a common monomial and
translation of the center to the origin. -/
def translatedSum (x y : ℂ) (L : Fin N → R₂) (a b : Fin N → ℕ)
    (e : Fin N → ℂ) : (ℂ[X])[X] :=
  ∑ j, C (C (e j)) * ((C (X+C x))^(a j) * (X+C (C y))^(b j) *
    translate (Int.castRingHom ℂ) x y (L j))

theorem combination_subst (v : ℂ[X]) (x y : ℂ) (L : Fin N → R₂)
    (a b : Fin N → ℕ) (e : Fin N → ℂ) :
    (combination v L a b e).comp (X+C x) =
    (translatedSum x y L a b e).eval (v.comp (X+C x)-C y) := by
  simp only [combination, M, translatedSum, Polynomial.sum_comp, (dnCompat% eval_finset_sum eval_finsetSum),
    mul_comp, pow_comp, C_comp, X_comp, graph_subst_translation _ x y,
    eval_mul, eval_C, eval_pow, eval_add, eval_X, sub_add_cancel]

theorem combination_order {x y : ℂ} {v : ℂ[X]} {r : ℕ} {L : Fin N → R₂}
    {a b : Fin N → ℕ} {e : Fin N → ℂ}
    (ho : HasOrder X r (translatedSum x y L a b e)) (hv : v.eval x = y) :
    (X-C x)^r ∣ combination v L a b e := by
  have hh : X ∣ v.comp (X+C x) - C y := by
    simpa [C_0] using
      (dvd_iff_isRoot.mpr (show IsRoot (v.comp (X+C x) - C y) (0:ℂ) by
        simp [IsRoot.def, eval_comp, hv]))
  have he := ho.eval_dvd hh
  rw [← combination_subst] at he
  have h' := _root_.map_dvd (compRingHom (X-C x)) he
  simpa only [coe_compRingHom_apply, pow_comp, X_comp, comp_assoc, add_comp,
    C_comp, sub_add_cancel, comp_X] using h'

/-- Full finite graph calculation from a smooth center and the total order
of the original sum. No graph, derivative identities, integrality, resultant
nonvanishing or resultant norm estimate have to be supplied by the caller. -/
theorem multiplicity_height {F : R₂} {x y : ℂ} {q r : ℕ}
    (hp : Irreducible F) (hd : 0 < F.natDegree) (hx : 1 < ‖x‖) (hy : y ≠ 0)
    (hz : (graphHom (C y) F).eval x = 0)
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    {L : Fin N → R₂} {a b : Fin N → ℕ} {e : Fin N → ℂ}
    (hcomb : HasOrder X q (translatedSum x y L a b e)) (j : Fin N) (hj : e j ≠ 0)
    (hr : r+N ≤ q+1) (hne : ¬ F ∣ (W F L a b).det) :
    (‖x‖-1)^r ≤ (Size.int.poly.l1 F : ℝ)^(W F L a b).det.natDegree *
      (Size.int.poly.l1 (W F L a b).det : ℝ)^F.natDegree := by
  obtain ⟨v,hv,ho⟩ := graph_lift F hz hs q
  exact wronskian_height hp hd hx (hv ▸ hy) ho (combination_order hcomb hv) j hj hr hne

end Dn.Jet

namespace Dn.Jet
open Polynomial Sylvester Finset
local notation "R₂" => (ℤ[X])[X]

/-- Simultaneous bounds on both partial degrees and the coefficient sum. -/
structure Bound (P : R₂) (d h : ℕ) : Prop where
  outer : P.natDegree ≤ d
  inner : ∀ i, (P.coeff i).natDegree ≤ d
  size : Size.int.poly.l1 P ≤ h

namespace Bound
variable {P F : R₂} {d h k l : ℕ}

theorem mono (hp : Bound P d h) {d' h' : ℕ} (hd : d ≤ d') (hh : h ≤ h') :
    Bound P d' h' :=
  ⟨hp.outer.trans hd, fun i => (hp.inner i).trans hd, hp.size.trans hh⟩

theorem mul (hp : Bound P d h) (hf : Bound F k l) : Bound (P*F) (d+k) (h*l) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.outer hf.outer), ?_,
    (Size.int.poly.l1_mul _ _).trans (Nat.mul_le_mul hp.size hf.size)⟩
  intro i
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _
    (fun p _ => natDegree_mul_le.trans (Nat.add_le_add (hp.inner _) (hf.inner _)))

theorem sub (hp : Bound P d h) (hf : Bound F k l) :
    Bound (P-F) (max d k) (h+l) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le_max hp.outer hf.outer), ?_, ?_⟩
  · intro i
    rw [coeff_sub]
    exact (natDegree_sub_le _ _).trans (max_le_max (hp.inner _) (hf.inner _))
  · rw [sub_eq_add_neg]
    apply (Size.int.poly.l1_add _ _).trans
    rw [show Size.int.poly.l1 (-F) = Size.int.poly.l1 F from Size.int.poly.poly.neg _]
    exact Nat.add_le_add hp.size hf.size

theorem add (hp : Bound P d h) (hf : Bound F k l) :
    Bound (P+F) (max d k) (h+l) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le_max hp.outer hf.outer), ?_,
    (Size.int.poly.l1_add _ _).trans (Nat.add_le_add hp.size hf.size)⟩
  intro i
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le_max (hp.inner _) (hf.inner _))

theorem nat (a : ℕ) : Bound (a : R₂) 0 a := by
  refine ⟨by simp, ?_, Size.int.poly.poly.val_natCast_le a⟩
  intro i
  rw [← C_eq_natCast, coeff_C]
  split <;> simp

theorem x : Bound (C X) 1 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · intro i
    rw [coeff_C]
    split <;> simp
  · rw [Size.l1, sum_C_index (f := fun _ a => Size.int.poly.val a) Size.int.poly.zero]
    change Size.int.l1 X ≤ 1
    rw [Size.l1, sum_X_index (f := fun _ a => Size.int.val a) Size.int.zero, Size.int.one]

theorem y : Bound X 1 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · intro i
    rw [coeff_X]
    split <;> simp
  · rw [Size.l1, sum_X_index (f := fun _ a => Size.int.poly.val a) Size.int.poly.zero,
      Size.int.poly.one]

theorem dy (hp : Bound P d h) : Bound P.derivative d (d*h) := by
  refine ⟨(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hp.outer), ?_,
    (Size.int.poly.l1_derivative_le _ hp.outer).trans (Nat.mul_le_mul_left _ hp.size)⟩
  intro i
  rw [coeff_derivative]
  apply natDegree_mul_le.trans
  rw [← Nat.cast_succ, natDegree_natCast, add_zero]
  exact hp.inner _

theorem coeff_dx (P : R₂) (i : ℕ) : (dx P).coeff i = (P.coeff i).derivative := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [dx_add, coeff_add, coeff_add, hp, hq, derivative_add]
  | monomial n a =>
    rw [dx_monomial, (dnCompat% coeff_monomial coeff_monomial_apply), (dnCompat% coeff_monomial coeff_monomial_apply)]
    split <;> simp

theorem pdx (hp : Bound P d h) : Bound (dx P) d (d*h) := by
  refine ⟨?_, ?_, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_dx, coeff_eq_zero_of_natDegree_lt (hp.outer.trans_lt hi), derivative_zero]
  · intro i
    rw [coeff_dx]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hp.inner _))
  · rw [dx, Polynomial.sum_def]
    apply (Size.int.poly.l1_sum _ _).trans
    apply le_trans _ (Nat.mul_le_mul_left d hp.size)
    rw [Size.l1, Polynomial.sum_def, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Size.l1_monomial]
    exact Size.int.l1_derivative_le _ (hp.inner i)

theorem base (hf : Bound F d h) : Bound (B F) (d+2) (d*h) :=
  ((x.mul y).mul hf.dy).mono (by omega) (by simp)

theorem weight (hf : Bound F d h) (a b : ℕ) :
    Bound (Q F a b) (d+1) ((a+b)*(d*h)) :=
  ((((nat a).mul y).mul hf.dy).sub (((nat b).mul x).mul hf.pdx)).mono
    (by omega) (by apply le_of_eq; ring)

theorem directional (hf : Bound F d h) (hp : Bound P k l) :
    Bound (delta F P) (k+d+2) (2*(d*h)*k*l) :=
  ((x.mul y).mul ((hf.dy.mul hp.pdx).sub (hf.pdx.mul hp.dy))).mono
    (by omega) (by apply le_of_eq; ring)

theorem step (hf : Bound F d h) (hp : Bound P k l) (a b s : ℕ) :
    Bound (B F * delta F P + (B F * Q F a b - (2*s) * delta F (B F)) * P)
      (k+(2*d+4)) ((d*h)^2*(2*k+(a+b)+4*s*(d+2))*l) := by
  have hn : Bound ((2*s) : R₂) 0 (2*s) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using nat (2*s)
  exact ((hf.base.mul (hf.directional hp)).add
    (((hf.base.mul (hf.weight a b)).sub
      (hn.mul (hf.directional hf.base))).mul hp)).mono
    (by omega) (by apply le_of_eq; ring)

end Bound
/-- Uniform per-row cost for N rows, degree d and size h for the
curve, degree k for the coefficients and exponent sum bounded by A. -/
def cost (N d h k A : ℕ) :=
  (d*h)^2*(2*(k+N*(2*d+4))+A+4*N*(d+2))+1

namespace Bound

variable {F L : R₂} {d h k l A N : ℕ}

theorem numerator (hf : Bound F d h) (hl : Bound L k l) {a b : ℕ}
    (hab : a+b ≤ A) {s : ℕ} (hs : s ≤ N) :
    Bound (cleared F L a b s) (k+s*(2*d+4)) (cost N d h k A ^ s * l) := by
  induction s with
  | zero => simpa [cleared] using hl
  | succ s ih =>
    rw [cleared, Nat.succ_mul, ← Nat.add_assoc, pow_succ', Nat.mul_assoc]
    apply (hf.step (ih (by omega)) a b s).mono le_rfl
    apply Nat.mul_le_mul_right
    unfold cost
    apply le_add_right
    have hsn := Nat.le_of_succ_le hs
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsn) _)) hab)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsn)))

private theorem sum_bound {ι : Type*} (p : ι → R₂) (s : Finset ι)
    (hp : ∀ i, Bound (p i) d h) :
    Bound (∑ i ∈ s, p i) d (s.card*h) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp, by simp [Size.l1]⟩
  | @insert i s hi ih =>
    rw [sum_insert hi, (dnCompat% card_insert_of_not_mem card_insert_of_notMem) hi, Nat.succ_mul, add_comm (s.card*h)]
    exact ((hp i).add ih).mono (by simp) le_rfl

private theorem product_bound {ι : Type*} (p : ι → R₂) (s : Finset ι)
    (hp : ∀ i, Bound (p i) d h) :
    Bound (∏ i ∈ s, p i) (s.card*d) (h^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nat 1
  | @insert i s hi ih =>
    rw [prod_insert hi, (dnCompat% card_insert_of_not_mem card_insert_of_notMem) hi, Nat.succ_mul, add_comm (s.card*d), pow_succ']
    exact (hp i).mul ih

theorem determinant {M : Matrix (Fin N) (Fin N) R₂}
    (hm : ∀ i j, Bound (M i j) d h) :
    Bound M.det (N*d) ((N*h)^N) := by
  have hh : Size.int.poly.l1 M.det ≤ (N*h)^N := by
    apply (Size.int.poly.poly.det_le _).trans
    rw [show (N*h)^N = ∏ _i : Fin N, N*h by simp]
    apply (dnCompat% Finset.prod_le_prod Finset.prod_le_prod₀) (fun _ _ => Nat.zero_le _)
    intro i _
    have hl := Finset.sum_le_sum (s := univ) (fun j _ => (hm i j).size)
    change (∑ j, Size.int.poly.l1 (M i j)) ≤ N*h
    simpa using hl
  rw [Matrix.det_apply'] at *
  have ht : ∀ σ : Equiv.Perm (Fin N),
      Bound (((Equiv.Perm.sign σ : ℤ) : R₂) * ∏ j, M (σ j) j) (N*d) (h^N) := by
    intro σ
    have hp : Bound (∏ j, M (σ j) j) (N*d) (h^N) := by
      simpa using product_bound (fun j => M (σ j) j) univ (fun j => hm _ _)
    have hsgn : Bound (((Equiv.Perm.sign σ : ℤ) : R₂)) 0 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he
      · simpa [he] using nat 1
      · simp only [he, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        exact ⟨by simp, fun i => by simpa using (nat 1).inner i, by
          exact (Size.int.poly.poly.neg _).trans_le Size.int.poly.poly.one.le⟩
    exact (hsgn.mul hp).mono (by simp) (by simp)
  have bd := sum_bound _ univ ht
  exact ⟨bd.outer, bd.inner, hh⟩

/-- Uniform bounds for both degrees and the full coefficient sum of W₁.
Only polynomial dependence on A is incurred for fixed N. -/
theorem wronskian (hf : Bound F d h) {p : Fin N → R₂} {a b : Fin N → ℕ}
    (hp : ∀ j, Bound (p j) k l) (hab : ∀ j, a j + b j ≤ A) :
    Bound (W F p a b).det (N*(k+N*(2*d+4))) ((N*(cost N d h k A ^ N * l))^N) := by
  apply determinant
  intro i j
  have hs : i.val ≤ N := i.isLt.le
  exact (hf.numerator (hp j) (hab j) hs).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold cost; omega) hs))

end Bound
end Dn.Jet
end
end

/-! Dn.Multiplicity -/
section
/-!
Finite algebraic core of the multiplicity proof. The columns that vanish
modulo the selected curve are removed only *after* restricting to its jet.
The height and nondivisibility conditions on the surviving matrix are
explicit hypotheses. This module does not construct the Laurent family.
-/
noncomputable section
namespace Dn
open Polynomial Sylvester Jet Finset

/-- A translated monomial sum. Natural exponents suffice after clearing
negative exponents by a common monomial, a unit at the actual center. -/
structure Columns where
  N : ℕ
  L : Fin N → (ℤ[X])[X]
  a : Fin N → ℕ
  b : Fin N → ℕ
  e : Fin N → ℂ

namespace Columns
def value (s : Columns) (x y : ℂ) := translatedSum x y s.L s.a s.b s.e
def onGraph (s : Columns) (v : ℂ[X]) := combination v s.L s.a s.b s.e
def det (s : Columns) (F : (ℤ[X])[X]) := (W F s.L s.a s.b).det

theorem discarded (s : Columns) (v t : ℂ[X]) (F : (ℤ[X])[X])
    (hf : t ∣ graphHom v F) (hl : ∀ i, F ∣ s.L i) :
    t ∣ s.onGraph v := by
  unfold onGraph combination
  apply Finset.dvd_sum
  intro i _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (hf.trans (_root_.map_dvd (graphHom v) (hl i))) _) _

theorem restrict_sum (s z : Columns) {x y : ℂ} {q : ℕ} (v : ℂ[X]) (hv : v.eval x = y)
    (h : HasOrder X q (s.value x y + z.value x y)) :
    (X-C x)^q ∣ s.onGraph v + z.onGraph v := by
  have hh : X ∣ v.comp (X+C x)-C y := by
    simpa [C_0] using
      (dvd_iff_isRoot.mpr (show IsRoot (v.comp (X+C x)-C y) (0:ℂ) by
        simp [IsRoot.def,eval_comp,hv]))
  have he := h.eval_dvd hh
  rw [eval_add,value,value,← combination_subst,← combination_subst,← add_comp] at he
  have hh' := _root_.map_dvd (compRingHom (X-C x)) he
  simpa only [onGraph,coe_compRingHom_apply,pow_comp,X_comp,comp_assoc,
    add_comp,C_comp,sub_add_cancel,comp_X] using hh'

theorem surviving_height (s z : Columns) {F : (ℤ[X])[X]} {x y : ℂ} {q r : ℕ}
    (hp : Irreducible F) (hd : 0 < F.natDegree) (hx : 1 < ‖x‖) (hy : y ≠ 0)
    (hz : (graphHom (C y) F).eval x = 0)
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    (h : HasOrder X q (s.value x y + z.value x y)) (hc : ∀ i, F ∣ z.L i)
    (j : Fin s.N) (hj : s.e j ≠ 0)
    (hr : r+s.N ≤ q+1) (hne : ¬ F ∣ s.det F) :
    (‖x‖-1)^r ≤ (bheight F : ℝ)^(s.det F).natDegree *
      (bheight (s.det F) : ℝ)^F.natDegree := by
  obtain ⟨v,hv,ho⟩ := graph_lift F hz hs q
  have hsum := restrict_sum s z v hv h
  have hzero := discarded z v _ F ho hc
  have hgood : (X-C x)^q ∣ s.onGraph v := by
    simpa only [add_sub_cancel_right] using dvd_sub hsum hzero
  exact wronskian_height (L := s.L) (a := s.a) (b := s.b) (e := s.e)
    hp hd hx (hv ▸ hy) ho hgood j hj hr hne
end Columns

end Dn
end
end
namespace Dn.Box
abbrev Idx (Q : ℕ) := Fin (Q+1) × Fin (Q+1)
abbrev Row (Q : ℕ) := Fin 4 × Fin (2*Q+1)
end Dn.Box
/-! Dn.EulerBase -/
section
/-! The Euler derivative with the monomial weight of a column. -/
noncomputable section
namespace Dn.Euler
open Polynomial Jet
local notation "R₂" => (ℤ[X])[X]

def step (H a b : ℕ) (P : R₂) : R₂ :=
  C X * dx P + (H:R₂)*X*P.derivative + ((a+H*b:ℕ):R₂)*P

def matrix (s : Columns) (H : ℕ) : Matrix (Fin s.N) (Fin s.N) R₂ :=
  Matrix.of fun i j => (step H (s.a j) (s.b j))^[i.val] (s.L j)

end Dn.Euler
end
end

/-! Dn.Change -/
section
/-! Composition in the truncated local ring. In the new coordinates the
two increments have no constant term. The order of the polynomial part
therefore cannot decrease under the change of parameters. -/
noncomputable section
namespace Dn.Sylvester
open Polynomial Finset
variable {R : Type*} [CommRing R] {k l : ℕ} {P Q : (R[X])[X]}

theorem HasOrder.add (h : HasOrder X k P) (h' : HasOrder X k Q) :
    HasOrder X k (P+Q) := by
  intro i
  rw [coeff_add]
  exact dvd_add (h i) (h' i)

theorem HasOrder.weaken (h : HasOrder X k P) (hl : l ≤ k) : HasOrder X l P :=
  fun i => (pow_dvd_pow _ (Nat.sub_le_sub_right hl i)).trans (h i)

theorem HasOrder.mul (h : HasOrder X k P) (h' : HasOrder X l Q) :
    HasOrder X (k+l) (P*Q) := by
  intro i
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro p hp
  have hh := Finset.mem_antidiagonal.mp hp
  apply dvd_trans (pow_dvd_pow X (show k+l-i ≤ k-p.1+(l-p.2) by omega))
  rw [pow_add]
  exact mul_dvd_mul (h _) (h' _)

theorem order_zero (P : (R[X])[X]) : HasOrder X 0 P := by
  intro i
  simp

theorem HasOrder.pow (h : HasOrder X 1 P) (k : ℕ) : HasOrder X k (P^k) := by
  induction k with
  | zero => exact order_zero _
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem HasOrder.mul_left (h : HasOrder X k P) (Q : (R[X])[X]) :
    HasOrder X k (Q*P) := by simpa only [zero_add] using (order_zero Q).mul h

theorem HasOrder.mul_right (h : HasOrder X k P) (Q : (R[X])[X]) :
    HasOrder X k (P*Q) := by simpa only [add_zero] using h.mul (order_zero Q)

theorem HasOrder.substitute (h : HasOrder X k P) (φ : (R[X])[X] →+* (R[X])[X])
    (hx : HasOrder X 1 (φ (C X))) (hy : HasOrder X 1 (φ X)) :
    HasOrder X k (φ P) := by
  rw [← sum_C_mul_X_pow_eq P,Polynomial.sum_def,map_sum]
  intro j
  rw [(dnCompat% finset_sum_coeff finsetSum_coeff)]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨g,hg⟩ := h i
  rw [hg,C_mul,C_pow,map_mul,map_mul,map_pow,map_pow]
  exact (((hx.pow (k-i)).mul_right _).mul (hy.pow i)).weaken (by omega : k ≤ k-i+i) j

end Dn.Sylvester
end
end

section

/-! Dn.DirectBox -/
section
/-! Simultaneous high order vanishing after translating to (1,1).
Each unknown is one coefficient of one bivariate polynomial.
The integer kernel lemma applies to the square of Taylor indices, which contains
the required triangle of total degrees. -/
noncomputable section
namespace Dn.Box
open Polynomial Sylvester Jet Finset Matrix
local notation "R₂" => (ℤ[X])[X]

private abbrev Equations (Q k : ℕ) := (Bool × Row Q) × Fin (100*k) × Fin (100*k)
private abbrev Unknowns (Q k : ℕ) := Idx Q × Idx k

private theorem dimensions {Q k : ℕ} (hQ : 10^8 ≤ Q) (hk : 0 < k) :
    0 < Fintype.card (Equations Q k) ∧
    2 * Fintype.card (Equations Q k) < Fintype.card (Unknowns Q k) := by
  simp only [Equations, Unknowns, Idx, Row, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  refine ⟨by positivity,?_⟩
  have ha : 160000*(2*Q+1) < (Q+1)*(Q+1) := by
    calc
      _ ≤ 320000*(Q+1) := by omega
      _ < (Q+1)*(Q+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  calc
    _ = 160000*(2*Q+1)*(k*k) := by ring
    _ < (Q+1)*(Q+1)*(k*k) := Nat.mul_lt_mul_of_pos_right ha (by positivity)
    _ ≤ _ := by gcongr <;> omega

private theorem siegel {α β : Type} [Fintype α] [Fintype β] {H : ℕ}
    (T : Matrix α β ℤ) (hH : 1 ≤ H) (hT : ∀ i j, (T i j).natAbs ≤ H)
    (hm : 0 < Fintype.card α) (hn : 2*Fintype.card α < Fintype.card β) :
    ∃ u : β → ℤ, u ≠ 0 ∧ T *ᵥ u = 0 ∧ ∀ j, (u j).natAbs ≤ 4 * Fintype.card β * H := by

  have hw : 0 < Fintype.card β := by omega
  have hh : 0 < H := hH
  obtain ⟨u,hu,hz,hb⟩ := D18.AuxLinear.small_kernel (fun i j => T i j) (B := H)
    (T := 4 * Fintype.card β * H) (by positivity)
    (by gcongr; norm_num) hn (fun i j => by
      have h := hT i j
      rw [← Int.ofNat_le, Int.natCast_natAbs] at h
      exact h)
  refine ⟨u,hu,funext hz,fun j => ?_⟩
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  exact hb j

private def term (m : ℤ) (a b : ℕ) : R₂ := C (C m) * ((C X)^a * X^b)

private theorem term_eq (m : ℤ) (a b : ℕ) :
    term m a b = monomial b (monomial a m) := by
  rw [term,← mul_assoc,← map_pow,← map_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial]

private def poly {k : ℕ} (u : Idx k → ℤ) : R₂ := ∑ p, term (u p) p.1 p.2

private theorem poly_coeff {k : ℕ} (u : Idx k → ℤ) (p : Idx k) :
    ((poly u).coeff p.2.val).coeff p.1.val = u p := by
  rw [poly, (dnCompat% finset_sum_coeff finsetSum_coeff), (dnCompat% finset_sum_coeff finsetSum_coeff), sum_eq_single p]
  · simp only [term_eq, (dnCompat% coeff_monomial coeff_monomial_apply), (dnCompat% if_true ite_true)]
  · intro j _ hj
    rw [term_eq,(dnCompat% coeff_monomial coeff_monomial_apply)]
    split_ifs with h
    · rw [(dnCompat% coeff_monomial coeff_monomial_apply), (dnCompat% if_neg ite_eq_right) (fun e => hj (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))]
    · exact coeff_zero _
  · simp

private theorem poly_bound {k H : ℕ} (u : Idx k → ℤ) (hu : ∀ p, (u p).natAbs ≤ H) :
    Bound (poly u) k ((k+1)^2*H) := by
  unfold poly
  refine ⟨?_,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro p _
    rw [term_eq]
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ p.2.isLt)
  · intro i
    rw [(dnCompat% finset_sum_coeff finsetSum_coeff)]
    apply natDegree_sum_le_of_forall_le
    intro p _
    rw [term_eq,(dnCompat% coeff_monomial coeff_monomial_apply)]
    split
    · exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ p.1.isLt)
    · simp
  · apply (Size.int.poly.l1_sum _ _).trans
    rw [show (k+1)^2*H = ∑ _p : Idx k, H by simp [Idx,sq]]
    apply Finset.sum_le_sum
    intro p _
    rw [term_eq,Size.l1_monomial]
    change Size.int.l1 _ ≤ H
    rw [Size.l1_monomial]
    exact hu p

private def shift : R₂ →+* R₂ :=
  (compRingHom (X+C (C 1))).comp
    (mapRingHom ((compRingHom (X+C 1)).comp (mapRingHom (RingHom.id ℤ))))

private theorem shift_C (z : ℤ) : shift (C (C z)) = C (C z) := by simp [shift]

private theorem pow_bound (G : R₂) (n : ℕ) (hg : Size.int.poly.l1 G ≤ 2) :
    Size.int.poly.l1 (G^n) ≤ 2^n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact Size.int.poly.poly.one.le
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (Size.int.poly.l1_mul _ _).trans (Nat.mul_le_mul ih hg)

private theorem shift_bound (m : ℤ) (a b : ℕ) :
    Size.int.poly.l1 (shift (term m a b)) ≤ m.natAbs * 2^(a+b) := by
  have hx : shift (C X) = C X + 1 := by simp [shift]
  have hy : shift X = X + 1 := by simp [shift]
  rw [term,map_mul,shift_C,map_mul,map_pow,map_pow,hx,hy,pow_add]
  apply (Size.int.poly.l1_mul _ _).trans
  apply Nat.mul_le_mul
  · rw [show C (C m) = term m 0 0 by simp [term], term_eq, Size.l1_monomial]
    change Size.int.l1 _ ≤ _
    rw [Size.l1_monomial]
    exact le_rfl
  · have ho : Bound 1 0 1 := by simpa using Bound.nat 1
    exact (Size.int.poly.l1_mul _ _).trans (Nat.mul_le_mul
      (pow_bound _ _ (Bound.x.add ho).size) (pow_bound _ _ (Bound.y.add ho).size))

private theorem coeff_bound {R : Type*} [CommRing R] (N : Size R) (P : R[X]) (i : ℕ) :
    N.val (P.coeff i) ≤ N.l1 P :=
  le_trans (Finset.single_le_sum (f := fun j : Fin (i+1) => N.val (P.coeff j))
    (fun _ _ => Nat.zero_le _) (mem_univ (⟨i,by omega⟩ : Fin (i+1)))) (N.partial_l1_le _ _)

variable {Q k A H : ℕ}

private def entry (a b : Idx Q → ℕ) (M : Idx Q → (Bool × Row Q) → ℤ)
    (j : (Bool × Row Q)) (w : Unknowns Q k) : R₂ :=
  shift (term (M w.1 j) (a w.1 + w.2.1.val) (b w.1 + w.2.2.val))

private def system (k : ℕ) (a b : Idx Q → ℕ) (M : Idx Q → (Bool × Row Q) → ℤ) :
    Matrix (Equations Q k) (Unknowns Q k) ℤ :=
  Matrix.of fun r w => ((entry a b M r.1 w).coeff r.2.2.val).coeff r.2.1.val

private theorem system_bound (a b : Idx Q → ℕ) (ha : ∀ i, a i + b i ≤ A)
    (M : Idx Q → (Bool × Row Q) → ℤ) (hm : ∀ i j, |M i j| ≤ (H:ℤ))
    (r : Equations Q k) (w : Unknowns Q k) :
    (system k a b M r w).natAbs ≤ H * 2^(A+2*k) := by
  apply (coeff_bound Size.int ((entry a b M r.1 w).coeff r.2.2.val) r.2.1.val).trans
  apply (coeff_bound Size.int.poly (entry a b M r.1 w) r.2.2.val).trans
  unfold entry
  apply (shift_bound _ _ _).trans
  apply Nat.mul_le_mul
  · rw [← Int.ofNat_le, Int.natCast_natAbs]
    exact hm _ _
  · apply Nat.pow_le_pow_right (by decide)
    have := ha w.1
    have := w.2.1.isLt
    have := w.2.2.isLt
    omega

private theorem shift_sum (a b : Idx Q → ℕ) (M : Idx Q → (Bool × Row Q) → ℤ)
    (j : (Bool × Row Q)) (u : Unknowns Q k → ℤ) :
    translate (RingHom.id ℤ) 1 1 (∑ i, C (C (M i j)) *
      ((C X)^(a i)*X^(b i)*poly (fun p : Idx k => u (i,p)))) =
    ∑ w, C (C (u w)) * entry a b M j w := by
  change shift (∑ i, _) = _
  rw [map_sum, Fintype.sum_prod_type (fun w : Unknowns Q k => C (C (u w)) * entry a b M j w)]
  apply Finset.sum_congr rfl
  intro i _
  rw [poly,Finset.mul_sum,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [entry,← shift_C (u _),← map_mul]
  apply congrArg shift
  simp only [term,pow_add]
  ac_rfl

private theorem order (a b : Idx Q → ℕ) (M : Idx Q → (Bool × Row Q) → ℤ)
    (u : Unknowns Q k → ℤ) (hz : system k a b M *ᵥ u = 0) (j : (Bool × Row Q)) :
    HasOrder X (100*k) (translate (RingHom.id ℤ) 1 1 (∑ i, C (C (M i j)) *
      ((C X)^(a i)*X^(b i)*poly (fun p : Idx k => u (i,p))))) := by
  rw [shift_sum]
  apply hasOrder_iff_coeff.mpr
  intro p q hpq
  have hh := congrFun hz (j,⟨p,by omega⟩,⟨q,by omega⟩)
  change ∑ w, ((entry a b M j w).coeff q).coeff p * u w = 0 at hh
  simp only [(dnCompat% finset_sum_coeff finsetSum_coeff),coeff_C_mul]
  simpa only [mul_comm] using hh

theorem select (hQ : 10^8 ≤ Q) (hk : 0 < k) (hH : 1 ≤ H)
    (a b : Idx Q → ℕ) (ha : ∀ i, a i + b i ≤ A)
    (M : Idx Q → (Bool × Row Q) → ℤ) (hm : ∀ i j, |M i j| ≤ (H:ℤ)) :
    ∃ L : Idx Q → R₂, (∃ i, L i ≠ 0) ∧
      (∀ i, Bound (L i) k (4 * Fintype.card (Idx Q) * (k+1)^4 * H * 2^(A+2*k))) ∧
      ∀ j, HasOrder X (100*k) (translate (RingHom.id ℤ) 1 1
        (∑ i, C (C (M i j)) * ((C X)^(a i)*X^(b i)*L i))) := by
  obtain ⟨hr,hc⟩ := dimensions hQ hk
  obtain ⟨u,hu,hz,hb⟩ := siegel (system k a b M)
    (show 1 ≤ H * 2^(A+2*k) by exact hH.trans (Nat.le_mul_of_pos_right _ (by positivity))) (system_bound a b ha M hm) hr hc
  refine ⟨fun i => poly (fun p : Idx k => u (i,p)),?_,?_,order a b M u hz⟩
  · obtain ⟨w,hw⟩ := not_forall.mp (show ¬ ∀ w, u w = 0 from fun e => hu (funext e))
    refine ⟨w.1,fun h => hw ?_⟩
    have he := poly_coeff (fun p : Idx k => u (w.1,p)) w.2
    dsimp only at h
    rw [h,coeff_zero,coeff_zero] at he
    exact he.symm
  · intro i
    apply (poly_bound (fun p : Idx k => u (i,p)) (fun p => hb (i,p))).mono le_rfl
    rw [show Fintype.card (Unknowns Q k) = Fintype.card (Idx Q) * (k+1)^2 by
      simp [Unknowns,Idx,sq]]
    apply le_of_eq
    ring

end Dn.Box
end
end

end

section

/-! Estimates at the two conjugate centers over the complex embedding.
For each fixed square root of cd+n, the sign of the square root of ad+n
can be chosen independently. The larger factor then dominates az. -/
noncomputable section
namespace Dn.Anchor
open D18 D18.Translate D18.Uniform

theorem growth {n : R} (p : Regime n) :
    (3+‖inc n‖)^8 < ‖inc p.c‖ ∧ 16 ≤ ‖inc p.c‖ ∧ ‖inc n‖ ≤ ‖inc p.c‖ := by
  have hc : 16 ≤ ‖inc p.c‖ := by
    rw [p.H_eq]
    linarith only [Real.add_one_le_exp p.H, p.H_big]
  have h : (3+‖inc n‖)^8 < ‖inc p.c‖ := by
    apply (Real.log_lt_log_iff (by positivity) (by linarith)).mp
    rw [Real.log_pow, ← p.level, ← p.height]
    norm_num
    linarith only [p.one,p.large]
  exact ⟨h,hc,le_trans (by linarith : ‖inc n‖ ≤ 3+‖inc n‖)
    ((le_self_pow₀ (by linarith [norm_nonneg (inc n)]) (by decide : 8 ≠ 0)).trans h.le)⟩

private lemma choose_sign {n a d : R} (v T : ℂ) (had : Square (a*d+n)) :
    ∃ x : R, x^2 = a*d+n ∧ ‖v-inc x*T‖ ≤ ‖v+inc x*T‖ := by
  obtain ⟨x,hx⟩ := had
  rcases le_total ‖v-inc x*T‖ ‖v+inc x*T‖ with h|h
  · exact ⟨x,by rw [sq,hx],h⟩
  · exact ⟨-x,by rw [neg_sq,sq,hx],by rw [map_neg,neg_mul,sub_neg_eq_add,← sub_eq_add_neg]; exact h⟩

private lemma balance {a c d n x z T : ℂ} (ha : 1 ≤ ‖a‖) (hac : ‖a‖ ≤ ‖c‖)
    (hneq : a ≠ c) (hcd : ‖c‖ ≤ ‖d‖) (hn : n ≠ 0) (hnc : ‖n‖ ≤ ‖c‖) (hc : 16 ≤ ‖c‖)
    (hx : x^2=a*d+n) (hz : z^2=c*d+n) (ht : T^2=a*c)
    (hs : ‖a*z-x*T‖ ≤ ‖a*z+x*T‖) :
    a*z-x*T ≠ 0 ∧ a*z+x*T ≠ 0 ∧ ‖a*z-x*T‖ * ‖a*z+x*T‖ ≤ ‖c‖^4 ∧
    ‖d‖ ≤ ‖a*z+x*T‖^2 ∧ ‖a*z+x*T‖^2 ≤ ‖c‖^5*‖d‖ := by
  have ha0 := norm_pos_iff.mp (zero_lt_one.trans_le ha)
  have he : (a*z-x*T)*(a*z+x*T)=a*(a-c)*n := by
    rw [mul_comm,←sq_sub_sq, mul_pow, mul_pow,hx,hz,ht]
    ring
  have hne : (a*z-x*T)*(a*z+x*T) ≠ 0 :=
    he ▸ mul_ne_zero (mul_ne_zero ha0 (sub_ne_zero.mpr hneq)) hn
  have hprod : ‖a*z-x*T‖ * ‖a*z+x*T‖ ≤ ‖c‖^4 := by
    rw [←_root_.norm_mul,he,_root_.norm_mul,_root_.norm_mul]
    have h : ‖a-c‖ ≤ ‖c‖^2 := by nlinarith [norm_sub_le a c]
    calc
      _ ≤ ‖c‖ * ‖c‖^2 * ‖c‖ := by gcongr
      _ = _ := by ring
  refine ⟨left_ne_zero_of_mul hne,right_ne_zero_of_mul hne,hprod,?_,?_⟩
  · have h := norm_add_le (a*z-x*T) (a*z+x*T)
    rw [show a*z-x*T+(a*z+x*T) = 2*(a*z) by ring,_root_.norm_mul] at h
    norm_num at h
    rw [← _root_.norm_mul a z] at h
    have h' : ‖z‖ ≤ ‖a*z+x*T‖ := by
      apply le_trans (b := ‖a*z‖) _ (by linarith only [h,hs])
      rw [_root_.norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) ha
    apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) h' 2)
    rw [← norm_pow,hz]
    have hb := norm_sub_norm_le (c*d) (-n)
    rw [norm_neg,sub_neg_eq_add,_root_.norm_mul] at hb
    nlinarith only [hb,hcd,hnc,mul_le_mul_of_nonneg_right hc (norm_nonneg d),norm_nonneg d]
  · have hz' : ‖z‖^2 ≤ 2*‖c‖*‖d‖ := by
      rw [← norm_pow,hz]
      apply (norm_add_le _ _).trans
      rw [_root_.norm_mul]
      nlinarith only [hnc,hcd,mul_le_mul_of_nonneg_right hc (norm_nonneg d),norm_nonneg d]
    have hz'' : ‖a*z‖^2 ≤ 2*‖c‖^3*‖d‖ := by
      rw [_root_.norm_mul,mul_pow]
      calc
        _ ≤ ‖c‖^2*(2*‖c‖*‖d‖) := by gcongr
        _ = _ := by ring
    have h := norm_sub_le (2*(a*z)) (a*z-x*T)
    rw [show 2*(a*z)-(a*z-x*T) = a*z+x*T by ring,_root_.norm_mul] at h
    norm_num at h
    rw [← _root_.norm_mul a z] at h
    have hb : ‖a*z+x*T‖^2 ≤ 2*‖a*z‖*‖a*z+x*T‖ + ‖c‖^4 := by
      linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (a*z+x*T)),hprod]
    have hh : ‖c‖^4 ≤ ‖c‖^3*‖d‖ := by rw [pow_succ]; gcongr
    have hp : 10 * (‖c‖^3*‖d‖) ≤ ‖c‖^2 * (‖c‖^3*‖d‖) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith only [hp,hh,hz'',hb,sq_nonneg (‖a*z+x*T‖-2*‖a*z‖)]

private lemma scaled {c d  : ℝ} {t A B : ℂ} {i : ℕ} (hc : 16 ≤ c)
    (ht₁ : c ≤ ‖t‖^2) (ht₂ : ‖t‖^2 ≤ c^6)
    (hi₁ : (‖t‖^2)^i ≤ d) (hi₂ : d < (‖t‖^2)^(i+1))
    (hprod : ‖A‖ * ‖B‖ ≤ c^4) (hl : d ≤ ‖B‖^2) (hu : ‖B‖^2 ≤ c^6*d) :
    t ≠ 0 ∧ ‖t‖ ≤ c^3 ∧ ‖t⁻¹‖ ≤ c^3 ∧ ‖A*t^i‖ ≤ c^8 ∧ ‖B*(t⁻¹)^i‖ ≤ c^8 := by
  have hc' : 1 ≤ c := by linarith
  have hc₀ : 0 < c := by linarith
  have ht : 1 ≤ ‖t‖ := le_of_sq_le_sq (by linarith only [ht₁,hc]) (norm_nonneg _)
  have ht' : 0 < ‖t‖ := by linarith
  have he : ‖t‖^i ≤ ‖B‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    exact hi₁.trans hl
  refine ⟨norm_pos_iff.mp ht',le_of_sq_le_sq (by rw [←pow_mul];exact ht₂) (by positivity),
    ?_,?_,?_⟩
  · rw [norm_inv]
    exact (inv_le_one_of_one_le₀ ht).trans (one_le_pow₀ hc')
  · rw [_root_.norm_mul,norm_pow]
    exact ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans hprod).trans
      (pow_le_pow_right₀ hc' (by decide))
  · rw [_root_.norm_mul,norm_pow,norm_inv,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [pow_succ] at hi₂
    calc
      _ ≤ c^6*(‖t‖^2)^i*‖t‖^2 := by rw [mul_assoc]; exact hu.trans (by gcongr)
      _ ≤ c^6*(‖t‖^2)^i*c^6 := by gcongr
      _ = (c^6*‖t‖^i)^2 := by ring
      _ ≤ (c^8*‖t‖^i)^2 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc' (by decide)) (by positivity)) 2

private lemma ne_inc {x : R} (h : x ≠ 0) : inc x ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (discrete h))

theorem arch {n : R} (p : Regime n) {a z : R} (ha : a ≠ 0)
    (hac : ‖inc a‖ ≤ ‖inc p.c‖) (hneq : a ≠ p.c)
    (had : Square (a*p.d+n)) (hz : z^2=p.c*p.d+n) (w : Center n a p.c p.H p.m) :
    ∃ x : R, x^2=a*p.d+n ∧ ∀ U : ℂ, U^2=inc (a*p.c) →
      let u := (inc w.t+U)^2 / inc n
      u ≠ 0 ∧ ‖u‖ ≤ ‖inc p.c‖^3 ∧ ‖u⁻¹‖ ≤ ‖inc p.c‖^3 ∧ inc a*inc z-inc x*U ≠ 0 ∧
        ‖(inc a*inc z-inc x*U)*u^w.i‖ ≤ ‖inc p.c‖^8 := by
  obtain ⟨x,hx,hs⟩ := choose_sign (inc a*inc z) w.r had
  refine ⟨x,hx,?_⟩
  have hn := ne_inc p.nonzero
  have hne := ne_inc (sub_ne_zero.mpr hneq)
  rw [map_sub] at hne
  obtain ⟨_,hc,hnc⟩ := growth p
  have hcd : ‖inc p.c‖ ≤ ‖inc p.d‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [inc_norm, inc_norm]
    exact_mod_cast p.sorted.2.2
  have ht : w.r^2 = inc (a*p.c) := by rw [sq,w.radical]
  obtain ⟨hA,hB,hprod,hlo,hhi⟩ := balance (discrete ha) hac (sub_ne_zero.mp hne)
    hcd hn hnc hc (by rw [← map_pow,hx,map_add,map_mul]) (by rw [← map_pow,hz,map_add,map_mul])
    (by rw [ht,map_mul]) hs
  have hh : 0 < p.H := by linarith only [p.H_big]
  have hcp : 0 < ‖inc p.c‖ := by linarith
  have hdp : 0 < ‖inc p.d‖ := hcp.trans_le hcd
  have hu : 0 < ‖w.u‖ := zero_lt_one.trans
    ((Real.log_pos_iff (norm_nonneg _)).mp (by linarith only [w.lo,hh]))
  have hl : ‖inc p.c‖ ≤ ‖w.u‖^2 := by
    apply (Real.log_le_log_iff hcp (by positivity)).mp
    rw [Real.log_pow,← p.height]
    norm_num
    linarith only [w.lo]
  have hh' : ‖w.u‖^2 ≤ ‖inc p.c‖^6 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,← p.height]
    norm_num
    linarith only [w.hi]
  have he : p.m*p.H = Real.log ‖inc p.d‖ := by rw [p.ratio,div_mul_cancel₀ _ hh.ne']
  have hi : (‖w.u‖^2)^w.i ≤ ‖inc p.d‖ := by
    apply (Real.log_le_log_iff (by positivity) hdp).mp
    rw [Real.log_pow,Real.log_pow,←he]
    push_cast
    linarith only [w.balance.1]
  have hj : ‖inc p.d‖ < (‖w.u‖^2)^(w.i+1) := by
    apply (Real.log_lt_log_iff hdp (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,←he]
    push_cast
    linarith only [w.balance.2]
  obtain ⟨h₀,hm,hmi,hp,hq⟩ := scaled hc hl hh' hi hj hprod hlo
    (hhi.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (by decide : 5 ≤ 6)) hdp.le))
  have hs' : (inc w.t)^2 = inc (a*p.c)+inc n := by
    rw [sq,← map_mul,w.root,map_add]
  have hinv : (inc w.t+ -w.r)^2 / inc n = w.u⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [w.coord,div_mul_div_comm,←mul_pow,←sub_eq_add_neg,←sq_sub_sq,hs',ht,
      add_sub_cancel_left,sq,div_self (mul_ne_zero hn hn)]
  intro U hU
  dsimp only
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hU.trans ht.symm) with h|h
  · rw [h,←w.coord]
    exact ⟨h₀,hm,hmi,hA,hp⟩
  · rw [h,hinv,inv_inv,mul_neg,sub_neg_eq_add]
    exact ⟨inv_ne_zero h₀,hmi,hm,hB,hq⟩

end Dn.Anchor
end

end

section

namespace Dn
open Jet

/-- Joint finite bound used in the last resultant. -/
def expense (N D h k l A : ℕ) : ℕ :=
  h^(N*(k+N*(2*D+4))) * ((N*(cost N D h k A ^ N * l))^N)^D

namespace Euler
def eulerCost (H A k N : ℕ) := (H+1)*(A+k+N)+1

end Euler

namespace Curve
def degCost (N D k : ℕ) := N*(k+N*(2*D+4))

def spread (d h : ℕ) : ℕ := 2 * ((8*(d+1))*(8*(d+1))*(h+1))

structure Budget (N k A l L B D : ℕ) : Prop where
  positive : 2 ≤ B
  degree : 16*(N+1) < D
  size : N*N ≤ k
  scale : 0 < k
  coeff : 1 ≤ l
  wide : 2 < L
  gap : ∀ m ≤ N, spread D (degCost m D k) ≤ L*k
  height : ∀ m ≤ N, (m*(Euler.eulerCost (A+k+1) A k m ^ m * l))^m ≤ B^((N+1)*k)
  small : ∀ m ≤ N, expense m D (B^D) k (2^(8*k)*l) A < (B^(32*D^2))^k

end Curve
end Dn

end

section

/-! Dn.Independence -/
section
/-!
The omitted-column argument in a differential field. Induct on the
size of a family. A dependence at the next size can be normalized by a
nonzero coordinate. Differentiating gives a homogeneous system one size
smaller, so the normalized coefficients are constants. Cramer's rule
then reduces the question to separation of minor ratios.
-/
noncomputable section
namespace Dn.Curve
open Matrix Finset
variable {K ι : Type*} [Field K]

def firstRows (A : ℕ → ι → K) {n : ℕ} (p : Fin n → ι) :
    Matrix (Fin n) (Fin n) K := Matrix.of fun i j => A i.val (p j)

def derivRows (δ : K → K) (f : ι → K) (k : ℕ) (j : ι) := δ^[k] (f j)

private theorem deriv_sum (δ : K → K) (h0 : δ 0 = 0)
    (ha : ∀ a b, δ (a+b) = δ a + δ b) {n : ℕ} (g : Fin n → K) :
    δ (∑ i, g i) = ∑ i, δ (g i) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => δ (g i)), ha, ih]

/-- At the first singular subfamily, normalize the one discarded column.
All n+1 rows contribute to proving the coefficients are constants. -/
theorem constant_relation (δ : K → K) (h0 : δ 0 = 0)
    (ha : ∀ a b, δ (a+b) = δ a + δ b)
    (hm : ∀ a b, δ (a*b) = δ a*b + a*δ b)
    (f : ι → K) {n : ℕ} (p : Fin (n+1) → ι)
    (hs : (firstRows (derivRows δ f) p).det = 0)
    (hind : ∀ j : Fin (n+1), (firstRows (derivRows δ f) (p ∘ j.succAbove)).det ≠ 0) :
    ∃ (j : Fin (n+1)) (v : Fin n → K), (∀ i, δ (v i) = 0) ∧
      ∀ k : ℕ, k ≤ n → ∑ i, v i * δ^[k] (f (p (j.succAbove i))) = δ^[k] (f (p j)) := by
  obtain ⟨w, hw, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  let v (i : Fin n) := w (j.succAbove i) * (-(w j)⁻¹)
  have heq : ∀ k : ℕ, k ≤ n →
      ∑ i, v i * δ^[k] (f (p (j.succAbove i))) = δ^[k] (f (p j)) := by
    intro k hk
    have hh := congrFun he ⟨k,by omega⟩
    change ∑ i, δ^[k] (f (p i)) * w i = 0 at hh
    rw [Fin.sum_univ_succAbove _ j] at hh
    calc
      _ = (∑ i, δ^[k] (f (p (j.succAbove i))) * w (j.succAbove i)) * (-(w j)⁻¹) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        unfold v
        ring
      _ = _ := by rw [eq_neg_of_add_eq_zero_right hh]; field_simp
  refine ⟨j,v,?_,heq⟩
  have hh : firstRows (derivRows δ f) (p ∘ j.succAbove) *ᵥ (fun i => δ (v i)) = 0 := by
    funext k
    have ht := congrArg δ (heq k.val k.isLt.le)
    rw [deriv_sum δ h0 ha] at ht
    simp only [hm,← Function.iterate_succ_apply',sum_add_distrib] at ht
    rw [heq (k.val+1) k.isLt] at ht
    have hz := add_right_cancel (ht.trans (zero_add _).symm)
    change ∑ i, δ^[k.val] (f (p (j.succAbove i))) * δ (v i) = 0
    simpa only [mul_comm] using hz
  exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero (hind j) hh) i

theorem row_identity {A : ℕ → ι → K} {M f : ι → K} {δ : K → K}
    {b : ℕ → K} (scale : ∀ i j, b i * δ^[i] (f j) = M j * A i j)
    {n : ℕ} (p : Fin n → ι) :
    (∏ i : Fin n, b i.val) * (firstRows (derivRows δ f) p).det =
      (∏ j, M (p j)) * (firstRows A p).det := by
  rw [← det_mul_column (fun i : Fin n => b i.val), ← det_mul_row (fun j => M (p j))]
  congr 1
  ext i j
  exact scale _ _

theorem ratio_minor {A : ℕ → ι → K} {M f : ι → K} {δ : K → K}
    {b : ℕ → K} (scale : ∀ i j, b i * δ^[i] (f j) = M j * A i j)
    {n : ℕ} (p : Fin n → ι) (j : ι) (hm : M j ≠ 0)
    (v : Fin n → K)
    (hrel : ∀ k : ℕ, k ≤ n → ∑ i, v i * δ^[k] (f (p i)) = δ^[k] (f j))
    (i : Fin n) :
    M j * (firstRows A (Function.update p i j)).det =
      v i * M (p i) * (firstRows A p).det := by
  let c (a : Fin n) := v a * M (p a) / M j
  have he : firstRows A (Function.update p i j) =
      (firstRows A p).updateCol i (fun k => ∑ a, c a • firstRows A p k a) := by
    ext k l
    by_cases hli : l = i
    · subst l
      rw [updateCol_self]
      change A k.val (Function.update p i j i) = ∑ a, c a * A k.val (p a)
      rw [Function.update_self]
      apply mul_left_cancel₀ hm
      rw [← scale, ← hrel _ k.isLt.le, mul_sum, mul_sum]
      apply sum_congr rfl
      intro a _
      rw [mul_left_comm,scale]
      unfold c
      dnFieldRing
    · simp [firstRows,Function.update_apply,hli]
  rw [he,det_updateCol_sum,smul_eq_mul]
  unfold c
  field_simp

end Dn.Curve
end
end

/-! Dn.IndependentDirect -/
section
/-! Minor separation suffices for Wronskian nonvanishing. -/
noncomputable section
namespace Dn.Curve
open Matrix Finset
variable {K ι : Type*} [Field K]

def MinorGap (A : ℕ → ι → K) (M : ι → K) (δ : K → K) (N : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ n : ℕ, n < N → ∀ p q : Fin n → ι,
    (firstRows A p).det ≠ 0 → ∀ c : K, c ≠ 0 → δ c = 0 →
    M i * (firstRows A p).det ≠ c * M j * (firstRows A q).det

theorem independent_direct (A : ℕ → ι → K) (M f : ι → K) (δ : K → K) (b : ℕ → K)
    (h0 : δ 0 = 0) (ha : ∀ a b, δ (a+b) = δ a + δ b)
    (hm : ∀ a b, δ (a*b) = δ a*b + a*δ b)
    (hf : ∀ j, f j ≠ 0) (hM : ∀ j, M j ≠ 0) (hb : ∀ i, b i ≠ 0)
    (scale : ∀ i j, b i * δ^[i] (f j) = M j * A i j)
    {N : ℕ} (sep : MinorGap A M δ N) {n : ℕ} (hn : n ≤ N)
    (p : Fin n → ι) (hp : Function.Injective p) :
    (firstRows (derivRows δ f) p).det ≠ 0 := by
  induction n with
  | zero => rw [Matrix.det_fin_zero]; exact one_ne_zero
  | succ n ih =>
    intro hsing
    have hind : ∀ j : Fin (n+1), (firstRows (derivRows δ f) (p ∘ j.succAbove)).det ≠ 0 :=
      fun j => ih (by omega) _ (hp.comp Fin.succAbove_right_injective)
    obtain ⟨j,v,hconst,hrel⟩ := constant_relation δ h0 ha hm f p hsing hind
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      have hh := hrel 0 (Nat.zero_le n)
      simp [h] at hh
      exact hf _ hh.symm
    let u := p ∘ j.succAbove
    have hdet : (firstRows A u).det ≠ 0 := by
      intro he
      have heq := row_identity scale u
      rw [he,mul_zero] at heq
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun k _ => hb k.val)) (hind j) heq
    have he := ratio_minor scale u (p j) (hM _) v hrel i
    exact sep (p j) (u i) (hp.ne (j.succAbove_ne i).symm) n hn (Function.update u i (p j)) u
      (by intro ht
          rw [ht,mul_zero] at he
          exact mul_ne_zero (mul_ne_zero hi (hM (u i))) hdet he.symm)
      (v i) hi (hconst i) he

end Dn.Curve
end
end

/-! Dn.Dirichlet -/
section
/-! Simultaneous approximation of two signed integers modulo T E. -/
namespace Dn.Curve

theorem simultaneous (r s : ℤ) (T E : ℕ) (ht : 0 < T) (he : 0 < E) :
    ∃ (w : ℕ) (a b u v : ℤ), 0 < w ∧ w ≤ T*T ∧
      w*r = ↑(T*E:ℕ)*a + u ∧ w*s = ↑(T*E:ℕ)*b + v ∧
      |u| ≤ (E:ℤ) ∧ |v| ≤ (E:ℤ) := by
  let M : ℤ := (T*E:ℕ)
  have he' : (0:ℤ) < E := by omega
  have hm : 0 < M := by unfold M; exact_mod_cast Nat.mul_pos ht he
  have nn (x : ℤ) : 0 ≤ x%M / E := Int.ediv_nonneg (Int.emod_nonneg _ hm.ne') he'.le
  let bin : ℤ → Fin T := fun x =>
    ⟨(x%M / E).toNat,(Int.toNat_lt (nn x)).mpr
      (Int.ediv_lt_of_lt_mul he' (by simpa only [M,Nat.cast_mul] using Int.emod_lt_of_pos x hm))⟩
  have same {x y : ℤ} (h : bin x = bin y) :
      ∃ a u : ℤ, x-y=M*a+u ∧ |u| ≤ (E:ℤ) := by
    have hh := congrArg (fun i : Fin T => (i.val:ℤ)) h
    change ((x%M/E).toNat:ℤ) = ((y%M/E).toNat:ℤ) at hh
    rw [Int.toNat_of_nonneg (nn x),Int.toNat_of_nonneg (nn y)] at hh
    refine ⟨x/M-y/M,x%M-y%M,?_,?_⟩
    · linear_combination (dnCompat% Int.ediv_add_emod Int.mul_ediv_add_emod) y M - (dnCompat% Int.ediv_add_emod Int.mul_ediv_add_emod) x M
    · have h₁ := (dnCompat% Int.ediv_add_emod Int.mul_ediv_add_emod) (x%M) E
      have h₂ := (dnCompat% Int.ediv_add_emod Int.mul_ediv_add_emod) (y%M) E
      rw [hh] at h₁
      have hx := Int.emod_nonneg (x%M) he'.ne'
      have hy := Int.emod_nonneg (y%M) he'.ne'
      have hx' := Int.emod_lt_of_pos (x%M) he'
      have hy' := Int.emod_lt_of_pos (y%M) he'
      rw [abs_le]
      omega
  let f : Fin (T*T+1) → Fin T × Fin T := fun i => (bin (i.val*r),bin (i.val*s))
  obtain ⟨i,j,hij,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have h : ∃ i j : Fin (T*T+1), i.val < j.val ∧ f i = f j := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h|h
    · exact ⟨i,j,h,heq⟩
    · exact ⟨j,i,h,heq.symm⟩
  obtain ⟨i,j,hij,heq⟩ := h
  obtain ⟨a,u,hu,hu'⟩ := same (congrArg Prod.fst heq.symm)
  obtain ⟨b,v,hv,hv'⟩ := same (congrArg Prod.snd heq.symm)
  refine ⟨j.val-i.val,a,b,u,v,by omega,by omega,?_,?_,hu',hv'⟩
  · rw [Nat.cast_sub hij.le,sub_mul]; exact hu
  · rw [Nat.cast_sub hij.le,sub_mul]; exact hv

end Dn.Curve
end

/-! Dn.ConstantPowers -/
section
/-!
The constants of a derivation on a field form a subfield. A relation
over the constants between successive powers of a nonconstant element
differentiates to a relation of lower degree. Characteristic zero makes
each positive exponent invertible in this argument.
-/
noncomputable section
namespace Dn.Curve
open Finset
variable {K : Type*} [Field K] (D : K →+ K)
  (hm : ∀ a b, D (a*b) = D a*b+a*D b)

include hm in
private theorem d_one : D 1 = 0 := by simpa using (hm 1 1).symm

def constantSubfield (D : K →+ K) (hm : ∀ a b, D (a*b) = D a*b+a*D b) : Subfield K where
  carrier := {x | D x = 0}
  zero_mem' := map_zero D
  one_mem' := d_one D hm
  add_mem' := by
    intro x y hx hy
    change D x = 0 at hx
    change D y = 0 at hy
    change D (x+y)=0
    rw [map_add,hx,hy,zero_add]
  neg_mem' := by
    intro x hx
    change D x = 0 at hx
    change D (-x)=0
    rw [map_neg,hx,neg_zero]
  mul_mem' := by
    intro x y hx hy
    change D x = 0 at hx
    change D y = 0 at hy
    change D (x*y)=0
    rw [hm,hx,hy,mul_zero,zero_mul,zero_add]
  inv_mem' := by
    intro x hx
    change D x = 0 at hx
    change D x⁻¹=0
    by_cases h : x=0
    · rw [h,inv_zero,map_zero]
    have he := hm x x⁻¹
    rw [mul_inv_cancel₀ h,d_one D hm,hx,zero_mul,zero_add] at he
    exact (mul_eq_zero.mp he.symm).resolve_left h

include hm in
theorem d_pow_succ (t : K) (i : ℕ) :
    D (t^(i+1)) = (i+1:K)*t^i*D t := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ t (i+1),hm,ih,Nat.cast_succ,pow_succ]
    ring

variable [CharZero K]

include hm in
theorem powers_over_constants {L : Subfield K} (hL : ∀ x : L, D (x:K)=0)
    {t : K} (ht : D t ≠ 0) (n : ℕ) : LinearIndependent L (fun i : Fin n => t^i.val) := by
  induction n with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g _ i
    exact Fin.elim0 i
  | succ n ih =>
    rw [Fintype.linearIndependent_iff] at ih ⊢
    intro f he
    rw [Fin.sum_univ_succ] at he
    simp only [Fin.val_zero,pow_zero,Subfield.smul_def,smul_eq_mul,mul_one,Fin.val_succ] at he
    let g : Fin n → L := fun i => f i.succ * ((i.val:L)+1)
    have hdiff := congrArg D he
    rw [map_add,hL,zero_add,map_sum,map_zero] at hdiff
    have hg : ∑ i : Fin n, g i • t^i.val = 0 := by
      apply mul_right_cancel₀ ht
      rw [zero_mul,Finset.sum_mul,←hdiff]
      apply Finset.sum_congr rfl
      intro i _
      rw [hm,hL,zero_mul,zero_add,d_pow_succ D hm,Subfield.smul_def,smul_eq_mul]
      unfold g
      push_cast
      ring
    have hf (i : Fin n) : f i.succ = 0 := by
      have hi := ih g hg i
      exact (mul_eq_zero.mp hi).resolve_right (by
        rw [←Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    intro i
    refine Fin.cases (motive:=fun j => f j=0) ?_ hf i
    apply Subtype.ext
    simpa [hf] using he

include hm in
theorem independent_powers {t : K} (ht : D t ≠ 0) :
    ∃ L : Subfield K, (∀ a, D a = 0 → a ∈ L) ∧
      ∀ n : ℕ, LinearIndependent L (fun i : Fin n => t^i.val) := by
  exact ⟨constantSubfield D hm, fun _ h => h, powers_over_constants D hm (fun x => x.property) ht⟩

end Dn.Curve
end
end

/-! Dn.CurveDim -/
section
/-!
For a polynomial vanishing on a curve, its monomial multiples in the degree
box are independent kernel elements. Adjoining these to any family with
independent restrictions bounds its size by the difference of two squares.
-/

noncomputable section
namespace Dn.Curve
open Finset Polynomial Module
local notation "R₂" => (ℤ[X])[X]

variable {L K : Type} [Field L] [Field K] [Algebra L K]
variable {m h d n : ℕ}

private def boxMono (L : Type) [Field L] (m : ℕ) (u : Fin m × Fin m) : L[X][X] :=
  C (X^u.1.val) * X^u.2.val

private lemma double_smul (x : L) (Q : L[X][X]) :
    x • Q = C (C x)*Q := by
  ext i
  rw [(dnCompat% coeff_smul AddMonoidAlgebra.coeff_smul_apply),coeff_C_mul,Polynomial.smul_eq_C_mul]

private lemma box_free (L : Type) [Field L] (m : ℕ) :
    LinearIndependent L (boxMono L m) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf u
  obtain ⟨i,j⟩ := u
  rw [Fintype.sum_prod_type] at hf
  have hh := congrArg (fun Q : L[X][X] => (Q.coeff j.val).coeff i.val) hf
  simp only [(dnCompat% finset_sum_coeff finsetSum_coeff),(dnCompat% coeff_smul AddMonoidAlgebra.coeff_smul_apply),boxMono,coeff_C_mul_X_pow,←Fin.ext_iff,
    coeff_zero] at hh
  simpa [ite_apply,apply_ite,coeff_X_pow,←Fin.ext_iff] using hh

private lemma mem_box (Q : L[X][X]) (hq : Q.natDegree < m)
    (hq' : ∀ i, (Q.coeff i).natDegree < m) :
    Q ∈ Submodule.span L (Set.range (boxMono L m)) := by
  rw [as_sum_range_C_mul_X_pow Q]
  apply Submodule.sum_mem
  intro j hj
  rw [as_sum_range_C_mul_X_pow (Q.coeff j),map_sum,sum_mul]
  apply Submodule.sum_mem
  intro i hi
  rw [map_mul,mul_assoc,←double_smul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨(⟨i,lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hi)) (hq' j)⟩,
    ⟨j,lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hq⟩),rfl⟩

private lemma mem_shift (Q : L[X][X]) (hq : Q.natDegree ≤ d)
    (hq' : ∀ i, (Q.coeff i).natDegree ≤ d) (u : Fin (m-d) × Fin (m-d)) :
    boxMono L (m-d) u * Q ∈ Submodule.span L (Set.range (boxMono L m)) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := u
  change C (X^i)*X^j*Q ∈ _
  rw [mul_right_comm]
  apply mem_box
  · apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X_pow]
    have hn : (C (X^i)*Q).natDegree ≤ d := by
      exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hq)
    omega
  · intro l
    rw [coeff_mul_X_pow']
    split
    · rw [coeff_C_mul]
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_X_pow]
      have := hq' (l-j)
      omega
    · rw [natDegree_zero]
      omega

private def liftZ (L : Type) [Field L] : R₂ →+* L[X][X] :=
  mapRingHom (mapRingHom (Int.castRingHom L))

private def evaluate (L : Type) [Field L] [Algebra L K] (φ : R₂ →+* K) :
    L[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom (algebraMap L K) (φ (C X))) (φ X)

private lemma eval_liftZ (L : Type) [Field L] [Algebra L K] (φ : R₂ →+* K) (P : R₂) :
    evaluate L φ (liftZ L P) = φ P := by
  have he : (evaluate L φ).comp (liftZ L) = φ := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact Subsingleton.elim _ _
      · simp only [RingHom.comp_apply,evaluate,liftZ,coe_eval₂RingHom]
        change eval₂ _ _ (Polynomial.map _ (C X)) = _
        rw [map_C,eval₂_C]
        change eval₂ _ _ (Polynomial.map _ X) = _
        rw [map_X,eval₂_X]
    · change eval₂ _ _ (Polynomial.map _ X) = _
      rw [map_X,eval₂_X]
  exact DFunLike.congr_fun he P

private lemma eval_smul (φ : R₂ →+* K) (x : L) (Q : L[X][X]) :
    evaluate L φ (x • Q) = x • evaluate L φ Q := by
  rw [double_smul,map_mul,Algebra.smul_def]
  simp only [evaluate,coe_eval₂RingHom,eval₂_C]

private lemma liftZ_degree (L : Type) [Field L] (P : R₂) (hp : P.natDegree ≤ d)
    (hp' : ∀ i, (P.coeff i).natDegree ≤ d) :
    (liftZ L P).natDegree ≤ d ∧ ∀ i, ((liftZ L P).coeff i).natDegree ≤ d := by
  refine ⟨natDegree_map_le.trans hp,?_⟩
  intro i
  change ((Polynomial.map (mapRingHom (Int.castRingHom L)) P).coeff i).natDegree ≤ d
  rw [coeff_map]
  exact natDegree_map_le.trans (hp' i)

private lemma liftZ_nz (L : Type) [Field L] [Algebra L K] [CharZero K]
    {F : R₂} (hf : F ≠ 0) : liftZ L F ≠ 0 := by
  have hc : Function.Injective (Int.castRingHom L) := by
    intro x y he
    change (x:L)=(y:L) at he
    have hh := congrArg (algebraMap L K) he
    rw [map_intCast,map_intCast] at hh
    exact Int.cast_injective hh
  have hi : Function.Injective (liftZ L) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ hc)
  rw [← map_zero (liftZ L)]
  exact hi.ne hf

private lemma joint_free [CharZero K] (φ : R₂ →+* K) {F : R₂}
    (hf : F ≠ 0) (hz : φ F=0) (P : Fin n → R₂)
    (hi : LinearIndependent L (fun i => φ (P i))) (m : ℕ) :
    LinearIndependent L
      (Sum.elim (fun i => liftZ L (P i)) (fun u => boxMono L m u * liftZ L F)) := by
  rw [Fintype.linearIndependent_iff]
  intro f he
  rw [Fintype.sum_sum_type] at he
  simp only [Sum.elim_inl,Sum.elim_inr] at he
  have hP : ∀ i, f (Sum.inl i)=0 := by
    apply (Fintype.linearIndependent_iff.mp hi) (fun i => f (Sum.inl i))
    have hh := congrArg (evaluate L φ) he
    simpa only [map_add,map_sum,eval_smul,map_mul,eval_liftZ,hz,mul_zero,
      smul_zero,sum_const_zero,add_zero,map_zero] using hh
  simp only [hP,zero_smul,sum_const_zero,zero_add] at he
  have hQ : ∀ i, f (Sum.inr i)=0 := by
    apply (Fintype.linearIndependent_iff.mp (box_free L m)) (fun i => f (Sum.inr i))
    apply mul_right_cancel₀ (liftZ_nz (K:=K) L hf)
    rw [sum_mul,zero_mul]
    simpa only [double_smul,mul_assoc] using he
  exact Sum.rec hP hQ

/-- Count a family with independent restrictions together with the
monomial multiples of F that stay in the same degree box. -/
theorem dimension_box (φ : R₂ →+* K) {F : R₂} (hf : F ≠ 0) (hz : φ F=0)
    [CharZero K] (hF : F.natDegree ≤ d) (hF' : ∀ i, (F.coeff i).natDegree ≤ d)
    (P : Fin n → R₂) (hp : ∀ i, (P i).natDegree ≤ h)
    (hp' : ∀ i j, ((P i).coeff j).natDegree ≤ h)
    (hi : LinearIndependent L (fun i => φ (P i))) :
    n + (h+1-d)^2 ≤ (h+1)^2 := by
  let B := Submodule.span L (Set.range (boxMono L (h+1)))
  let v := Sum.elim (fun i => liftZ L (P i)) (fun u => boxMono L (h+1-d) u * liftZ L F)
  have hv : LinearIndependent L v := joint_free φ hf hz P hi _
  have hB : Submodule.span L (Set.range v) ≤ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl i =>
      obtain ⟨h₁,h₂⟩ := liftZ_degree L (P i) (hp i) (hp' i)
      exact mem_box _ (Nat.lt_succ_of_le h₁) (fun j => Nat.lt_succ_of_le (h₂ j))
    | inr u =>
      obtain ⟨h₁,h₂⟩ := liftZ_degree L F hF hF'
      exact mem_shift _ h₁ h₂ u
  have : Module.Finite L B := Module.Finite.span_of_finite L (Set.finite_range _)
  have hh := Submodule.finrank_mono hB
  unfold B at hh
  rw [finrank_span_eq_card hv,finrank_span_eq_card (box_free L (h+1))] at hh
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,sq] using hh

/-- An elementary dimension bound for polynomial restrictions on a curve. -/
theorem dimension_bound {K L : Type} [Field K] [Field L] [Algebra L K] (φ : R₂ →+* K)
    {F : R₂} (hf : F ≠ 0) (hz : φ F=0) [CharZero K] {d h n : ℕ}
    (hF : F.natDegree ≤ d) (hF' : ∀ i, (F.coeff i).natDegree ≤ d)
    (P : Fin n → R₂) (hp : ∀ i, (P i).natDegree ≤ h)
    (hp' : ∀ i j, ((P i).coeff j).natDegree ≤ h)
    (hi : LinearIndependent L (fun i => φ (P i))) :
    n ≤ 2*d*(h+1) := by
  have hh := dimension_box φ hf hz hF hF' P hp hp' hi
  suffices hq : (h+1)^2 ≤ (h+1-d)^2 + 2*d*(h+1) by omega
  rcases le_total d (h+1) with hd|hd
  · have he := Nat.sub_add_cancel hd
    calc
      (h+1)^2 = (h+1-d+d)^2 := by rw [he]
      _ ≤ (h+1-d)^2 + 2*d*(h+1-d+d) := by nlinarith
      _ = (h+1-d)^2 + 2*d*(h+1) := by rw [he]
  · rw [sq]
    exact (Nat.mul_le_mul_right _ (show h+1 ≤ 2*d by omega)).trans (Nat.le_add_left _ _)

end Dn.Curve
end
end

/-! Dn.PowerDegree -/
section
/-!
A power of a nonconstant rational function that agrees, up to a constant,
with a quotient of two polynomials of bounded degree has bounded exponent.
The proof counts independent restrictions after clearing denominators.
-/
noncomputable section
namespace Dn.Curve
open Finset Polynomial
local notation "R₂" => (ℤ[X])[X]

variable {K : Type} [Field K]
variable {A B P Q : R₂} {k d h m n J : ℕ}

private def Fits (P : R₂) (h : ℕ) : Prop :=
  P.natDegree ≤ h ∧ ∀ i, (P.coeff i).natDegree ≤ h

private theorem fits_exists (P : R₂) : ∃ h, Fits P h := by
  let s := (range (P.natDegree+1)).sup (fun i => (P.coeff i).natDegree)
  refine ⟨max P.natDegree s,le_max_left _ _,?_⟩
  intro i
  by_cases hi : P.natDegree < i
  · rw [coeff_eq_zero_of_natDegree_lt hi,natDegree_zero]
    omega
  · have hs : (P.coeff i).natDegree ≤ s :=
      le_sup (f:=fun i => (P.coeff i).natDegree) (mem_range.mpr (show i < P.natDegree+1 by omega))
    exact hs.trans (le_max_right _ _)

private lemma Fits.mono (hp : Fits P h) (hk : h ≤ k) : Fits P k :=
  ⟨hp.1.trans hk, fun i => (hp.2 i).trans hk⟩

private lemma Fits.mul (hp : Fits P h) (hq : Fits Q k) : Fits (P*Q) (h+k) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1),?_⟩
  intro i
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _
    (fun p _ => natDegree_mul_le.trans (Nat.add_le_add (hp.2 _) (hq.2 _)))

private lemma Fits.pow (hp : Fits P h) (n : ℕ) : Fits (P^n) (n*h) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul]
    refine ⟨by simp,fun i => ?_⟩
    rw [coeff_one]
    split <;> simp
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul hp

private lemma Fits.pair (hp : Fits P h) (hq : Fits Q h) (hm : m ≤ n) :
    Fits (P^m*Q^(n-m)) (n*h) := by
  simpa only [←Nat.add_mul,Nat.add_sub_of_le hm] using (hp.pow m).mul (hq.pow (n-m))

private lemma scaled_powers (L : Subfield K) {t U : K}
    (hi : LinearIndependent L (fun i : Fin n => t^i.val)) (hu : U ≠ 0)
    (V : Fin n → K) (f : Fin n → K) (hf : ∀ i, f i ∈ L) (hf' : ∀ i, f i ≠ 0)
    (he : ∀ i, f i * V i = U * t^i.val) : LinearIndependent L V := by
  let w (i : Fin n) : Lˣ := Units.mk0 (⟨f i,hf i⟩ : L)
    (fun h => hf' i (congrArg Subtype.val h))
  apply (LinearIndependent.units_smul_iff V w).mp
  have hw : w • V = fun i => U*t^i.val := by
    funext i
    exact he i
  rw [hw,Fintype.linearIndependent_iff]
  intro g hg
  apply Fintype.linearIndependent_iff.mp hi g
  apply mul_left_cancel₀ hu
  rw [mul_sum,mul_zero]
  simp only [Subfield.smul_def,smul_eq_mul] at hg ⊢
  simpa only [mul_left_comm U] using hg

private def part (A B P Q : R₂) (m J i : ℕ) :=
  (A^(i%m) * B^(m-i%m)) * (Q^(i/m) * P^(J-i/m))

private lemma part_fits (ha : Fits A k) (hb : Fits B k) (hp : Fits P h) (hq : Fits Q h)
    (hm : 0 < m) (i : Fin (m*J)) : Fits (part A B P Q m J i.val) (m*k+J*h) := by
  have hj : i.val/m < J := (Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_comm J m]; exact i.isLt)
  exact (ha.pair hb (Nat.mod_lt i.val hm).le).mul (hq.pair hp hj.le)

private lemma part_eq (φ : R₂ →+* K) {t c : K} (ht : t * φ B = φ A)
    (he : t^m * φ P = c * φ Q) (hm : 0 < m) (i : Fin (m*J)) :
    c^(i.val/m) * φ (part A B P Q m J i.val) =
      (φ B^m * φ P^J) * t^i.val := by
  let r := i.val%m
  let j := i.val/m
  have hr : r ≤ m := (Nat.mod_lt i.val hm).le
  have hj : j ≤ J := ((Nat.div_lt_iff_lt_mul hm).mpr (show i.val < J*m by
    rw [mul_comm J m]; exact i.isLt)).le
  have hz : c^j * φ Q^j = t^(m*j) * φ P^j := by
    rw [←mul_pow,←he,mul_pow,←pow_mul]
  have hi : t^i.val = t^r * t^(m*j) := by
    rw [←pow_add,Nat.mod_add_div]
  simp only [part,map_mul,map_pow]
  calc
    _ = (t^r*(φ B^r*φ B^(m-r))) * ((c^j*φ Q^j)*φ P^(J-j)) := by
      rw [←ht,mul_pow]
      unfold r j
      ring
    _ = _ := by
      rw [hz,←pow_add,Nat.add_sub_of_le hr, mul_assoc (t^(m*j)),←pow_add,
        Nat.add_sub_of_le hj,hi]
      ring

/-- If all powers of t are independent over L, a relation
t^m P = c Q on the curve, with nonzero c in L, bounds m. -/
theorem power_degree {K : Type} [Field K] [CharZero K] (φ : R₂ →+* K) {F : R₂}
    (hf : F ≠ 0) (hz : φ F=0) {d h m : ℕ}
    (hF : F.natDegree ≤ d) (hF' : ∀ i, (F.coeff i).natDegree ≤ d)
    (L : Subfield K) {t : K} (hi : ∀ n : ℕ, LinearIndependent L (fun i : Fin n => t^i.val))
    {A B P Q : R₂} (hb : φ B ≠ 0) (ht : t * φ B = φ A) (hp : φ P ≠ 0)
    (hp₁ : P.natDegree ≤ h) (hp₂ : ∀ i, (P.coeff i).natDegree ≤ h)
    (hq₁ : Q.natDegree ≤ h) (hq₂ : ∀ i, (Q.coeff i).natDegree ≤ h)
    {c : K} (hc : c ∈ L) (hc₀ : c ≠ 0) (he : t^m * φ P = c * φ Q) :
    m ≤ 2*d*h := by
  by_contra! hbig
  have hm : 0 < m := by omega
  obtain ⟨k₁,ha'⟩ := fits_exists A
  obtain ⟨k₂,hb'⟩ := fits_exists B
  let k := max k₁ k₂
  let J := 2*d*(m*k+1)+1
  let S (i : Fin (m*J)) := part A B P Q m J i.val
  have hs : ∀ i, Fits (S i) (m*k+J*h) := fun i =>
    part_fits (ha'.mono (le_max_left _ _)) (hb'.mono (le_max_right _ _))
      ⟨hp₁,hp₂⟩ ⟨hq₁,hq₂⟩ hm i
  have hi' : LinearIndependent L (fun i => φ (S i)) :=
    scaled_powers L (hi (m*J)) (mul_ne_zero (pow_ne_zero m hb) (pow_ne_zero J hp))
      _ (fun i => c^(i.val/m)) (fun _ => L.pow_mem hc _) (fun _ => pow_ne_zero _ hc₀)
      (part_eq φ ht he hm)
  have hh := dimension_bound φ hf hz hF hF' S (fun i => (hs i).1) (fun i => (hs i).2) hi'
  have hl := Nat.mul_le_mul_right J (show 2*d*h+1 ≤ m by omega)
  have heq : J = 2*d*(m*k+1)+1 := rfl
  linarith only [hh,hl,heq]

end Dn.Curve
end
end

/-! Dn.MahlerCircle -/
section
/-!
Sampling the unit circle at finitely many equally spaced points.
A polynomial of degree less than the sample size has mean equal to its
constant coefficient on these points.
-/
noncomputable section
namespace Dn.Mahler
open Polynomial Finset

private theorem grid_root (n : ℕ) (hn : 0 < n) :
    ∃ w : ℂ, ‖w‖=1 ∧ w^n=1 ∧ ∀ j : ℕ, 0<j → j<n → w^j≠1 := by
  let z := 2*(Real.pi:ℂ)*Complex.I
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz : z ≠ 0 := by
    unfold z
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨Complex.exp (z/n),?_,?_,?_⟩
  · rw [show z/n=↑(2*Real.pi/(n:ℝ))*Complex.I by unfold z; push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  · rw [←(dnCompat% Complex.exp_nat_mul Complex.exp_natCast_mul),mul_div_cancel₀ _ hn']
    exact Complex.exp_two_pi_mul_I
  · intro j hj hj' h
    rw [←(dnCompat% Complex.exp_nat_mul Complex.exp_natCast_mul),Complex.exp_eq_one_iff] at h
    obtain ⟨k,hk⟩ := h
    change (j:ℂ) * (z/n)=k*z at hk
    have he : (j:ℂ)=(k:ℂ)*n := by
      apply mul_right_cancel₀ hz
      rw [←mul_div_assoc,div_eq_iff hn'] at hk
      rw [hk]
      ring
    have he' : (j:ℤ)=k*n := by exact_mod_cast he
    have hd : (n:ℤ) ∣ j := ⟨k,by rw [mul_comm];exact he'⟩
    exact not_le_of_gt (show (j:ℤ) < n by exact_mod_cast hj')
      (Int.le_of_dvd (by exact_mod_cast hj) hd)

private theorem mean {w : ℂ} {n : ℕ} (hw : w^n=1)
    (hw' : ∀ j : ℕ, 0<j → j<n → w^j≠1) (p : ℂ[X]) (hp : p.natDegree<n) :
    ∑ i ∈ range n, p.eval (w^i) = n * p.eval 0 := by
  conv_lhs => arg 2; ext i; rw [as_sum_range_C_mul_X_pow p,(dnCompat% eval_finset_sum eval_finsetSum)]
  rw [sum_comm]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [coeff_zero_eq_eval_zero]
  · intro j hj hj'
    rw [←mul_sum]
    have h : ∑ i ∈ range n, (w^i)^j = 0 := by
      have h' (i : ℕ) : (w^i)^j=(w^j)^i := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      simp only [h']
      rw [geom_sum_eq (hw' j (Nat.pos_of_ne_zero hj')
        ((Nat.lt_succ_iff.mp (mem_range.mp hj)).trans_lt hp)),←h' n,hw,one_pow,sub_self,zero_div]
    rw [h,mul_zero]

theorem circle_grid (D : ℕ) :
    ∃ w : ℂ, ‖w‖=1 ∧ ∀ p : ℂ[X], p.natDegree ≤ D →
      ∃ i ∈ range (D+1), ‖p.eval 0‖ ≤ ‖p.eval (w^i)‖ := by
  obtain ⟨w,hw,hn,hn'⟩ := grid_root (D+1) (Nat.succ_pos _)
  refine ⟨w,hw,?_⟩
  intro p hp
  obtain ⟨i,hi,hi'⟩ := exists_max_image (range (D+1)) (fun k => ‖p.eval (w^k)‖)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨i,hi,?_⟩
  have hh := (norm_sum_le (range (D+1)) (fun k => p.eval (w^k))).trans
    (Finset.sum_le_sum (g:=fun _ => ‖p.eval (w^i)‖) hi')
  rw [mean hn hn' p (Nat.lt_succ_iff.mpr hp),norm_mul,Complex.norm_natCast,
    sum_const,card_range,nsmul_eq_mul] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

end Dn.Mahler
end
end

/-! Dn.Mahler -/
section
/-!
Product height bound on the unit circle. Instead of factoring a polynomial
over the complex numbers, choose a point a of minimum absolute value on
the sample and divide the difference f(X)-f(a) by X-a. On the sample,
this difference has absolute value at most twice that of f.
-/
noncomputable section
namespace Dn.Mahler
open Polynomial Finset
variable {ι : Type*}

def l1 (p : ℂ[X]) : ℝ := p.sum fun _ z => ‖z‖

theorem l1_nonneg (p : ℂ[X]) : 0 ≤ l1 p := by
  unfold l1 Polynomial.sum
  exact sum_nonneg (fun _ _ => norm_nonneg _)

theorem l1_range (p : ℂ[X]) (k : ℕ) (hk : p.natDegree < k) :
    l1 p = ∑ i ∈ range k, ‖p.coeff i‖ :=
  p.sum_over_range' (f:=fun _ z => ‖z‖) (fun _ => norm_zero) k hk

theorem eval_le (p : ℂ[X]) {x : ℂ} (hx : ‖x‖=1) : ‖p.eval x‖ ≤ l1 p := by
  rw [l1_range p (p.natDegree+1) (Nat.lt_succ_self _)]
  conv_lhs => rw [as_sum_range_C_mul_X_pow p,(dnCompat% eval_finset_sum eval_finsetSum)]
  exact (norm_sum_le _ _).trans (by simp [norm_pow,hx])

theorem l1_add (p q : ℂ[X]) : l1 (p+q) ≤ l1 p + l1 q := by
  let k := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < k := Nat.lt_succ_of_le (le_max_left _ _)
  have hq : q.natDegree < k := Nat.lt_succ_of_le (le_max_right _ _)
  have hpq : (p+q).natDegree < k := Nat.lt_succ_of_le (natDegree_add_le _ _)
  rw [l1_range p k hp,l1_range q k hq,l1_range _ k hpq,←sum_add_distrib]
  exact sum_le_sum (fun i _ => by rw [coeff_add]; exact norm_add_le _ _)

private lemma l1_sum (s : Finset ι) (f : ι → ℂ[X]) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (l1_add _ _).trans (Dn.add_prefix_le ih _)

private lemma l1_monomial (a : ℂ) (n : ℕ) : l1 (monomial n a) = ‖a‖ :=
  sum_monomial_index _ (fun _ b => ‖b‖) norm_zero

theorem l1_C (a : ℂ) : l1 (C a) = ‖a‖ :=
  sum_C_index (f:=fun _ b => ‖b‖) norm_zero

theorem l1_mul (p q : ℂ[X]) : l1 (p*q) ≤ l1 p*l1 q := by
  rw [mul_eq_sum_sum]
  simp only [Polynomial.sum_def]
  apply (l1_sum _ _).trans
  change _ ≤ (∑ i ∈ p.support, ‖p.coeff i‖) * ∑ j ∈ q.support, ‖q.coeff j‖
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply (l1_sum _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [l1_monomial,norm_mul]

private lemma l1_step (p g : ℂ[X]) {a : ℂ} (ha : ‖a‖=1)
    (he : (X-C a)*g=p-C (p.eval a)) :
    l1 p ≤ 2*l1 g + ‖p.eval a‖ := by
  have h : l1 (X-C a) = 2 := by
    rw [l1_range _ 2 (by rw [natDegree_X_sub_C];decide)]
    simp [sum_range_succ,ha]
    norm_num
  conv_lhs => rw [show p=(X-C a)*g+C (p.eval a) by rw [he,sub_add_cancel]]
  apply (l1_add _ _).trans
  rw [l1_C]
  rw [←h]
  exact Dn.add_suffix_le (l1_mul (X-C a) g) _

private theorem witness {w : ℂ} (hw : ‖w‖=1) (D : ℕ) (d : ℕ) (p : ℂ[X])
    (hp : p.natDegree ≤ d) :
    ∃ q : ℂ[X], q.natDegree ≤ d ∧ ‖q.eval 0‖=1 ∧
      ∀ i ∈ range (D+1), l1 p * ‖q.eval (w^i)‖ ≤ 5^d * ‖p.eval (w^i)‖ := by
  induction d generalizing p with
  | zero =>
    obtain ⟨z,rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hp)
    exact ⟨1,by simp,by simp,fun _ _ => by simp [l1_C]⟩
  | succ d ih =>
    obtain ⟨j,hj,hmin⟩ := exists_min_image (range (D+1)) (fun k => ‖p.eval (w^k)‖)
      ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
    let a := w^j
    have ha : ‖a‖=1 := by rw [show a=w^j from rfl,norm_pow,hw,one_pow]
    by_cases h : l1 p ≤ 5*‖p.eval a‖
    · refine ⟨1,by simp,by simp,?_⟩
      intro i hi
      rw [eval_one,norm_one,mul_one]
      have h₅ : (5:ℝ) ≤ 5^(d+1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
      exact h.trans (mul_le_mul h₅ (hmin i hi) (norm_nonneg _) (by positivity))
    let g := p /ₘ (X-C a)
    have he : (X-C a)*g=p-C (p.eval a) := by
      unfold g
      rw [X_sub_C_mul_divByMonic_eq_sub_modByMonic,modByMonic_X_sub_C_eq_C_eval]
    have hg : g.natDegree ≤ d := by
      unfold g
      rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]
      omega
    obtain ⟨q,hq,hq₀,hq'⟩ := ih g hg
    refine ⟨(X-C a)*q,natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega),
      by rw [eval_mul,norm_mul,eval_sub,eval_X,eval_C,zero_sub,norm_neg,ha,hq₀,one_mul],?_⟩
    intro i hi
    let x := w^i
    have h₁ : 2*l1 p ≤ 5*l1 g := by linarith only [h,l1_step p g ha he]
    have h₂ : ‖x-a‖ * ‖g.eval x‖ ≤ 2*‖p.eval x‖ := by
      have hh := congrArg (eval x) he
      simp only [eval_mul,eval_sub,eval_X,eval_C] at hh
      rw [←norm_mul,hh]
      have hm : ‖p.eval a‖ ≤ ‖p.eval x‖ := hmin i hi
      exact (norm_sub_le _ _).trans (by linarith only [hm])
    rw [eval_mul,norm_mul,eval_sub,eval_X,eval_C,pow_succ]
    have h₃ : l1 g * ‖q.eval x‖ ≤ 5^d * ‖g.eval x‖ := hq' i hi
    change l1 p * (‖x-a‖ * ‖q.eval x‖) ≤ 5^d * 5 * ‖p.eval x‖
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ ‖x-a‖ * ‖q.eval x‖ by positivity),
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (5:ℝ)^d by positivity),
      mul_le_mul_of_nonneg_left h₃ (norm_nonneg (x-a))]

/-- One point on the unit circle witnesses a simultaneous bound for
all the factors, with a cost exponential in the sum of their degrees. -/
theorem prod_eval (s : Finset ι) (p : ι → ℂ[X]) :
    ∃ z : ℂ, ‖z‖=1 ∧ (∏ i ∈ s, l1 (p i)) ≤
      5^(∑ i ∈ s, (p i).natDegree) * ‖(∏ i ∈ s, p i).eval z‖ := by
  let D := ∑ i ∈ s, (p i).natDegree
  obtain ⟨w,hw,hgrid⟩ := circle_grid D
  choose q hq hq₀ hq' using fun i => witness hw D (p i).natDegree (p i) le_rfl
  have hd : (∏ i ∈ s, q i).natDegree ≤ D :=
    (natDegree_prod_le s q).trans (sum_le_sum (fun i _ => hq i))
  obtain ⟨j,hj,hj'⟩ := hgrid _ hd
  rw [eval_prod,eval_prod,norm_prod,norm_prod] at hj'
  simp only [hq₀,prod_const_one] at hj'
  have hh := (dnCompat% (Finset.prod_le_prod (s:=s)) (Finset.prod_le_prod₀ (s:=s)))
    (fun i _ => mul_nonneg (l1_nonneg (p i)) (norm_nonneg _))
    (fun i _ => hq' i j hj)
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum] at hh
  refine ⟨w^j,by rw [norm_pow,hw,one_pow],?_⟩
  rw [eval_prod,norm_prod]
  exact (le_mul_of_one_le_right (prod_nonneg (fun _ _ => l1_nonneg _)) hj').trans hh

theorem prod_l1 (s : Finset ι) (p : ι → ℂ[X]) :
    (∏ i ∈ s, l1 (p i)) ≤ 5^(∑ i ∈ s, (p i).natDegree) * l1 (∏ i ∈ s, p i) := by
  obtain ⟨z,hz,h⟩ := prod_eval s p
  exact h.trans (mul_le_mul_of_nonneg_left (eval_le _ hz) (by positivity))

theorem prod_l1_pow_two (s : Finset ι) (p : ι → ℂ[X]) :
    (∏ i ∈ s, l1 (p i)) ≤
      2^(3*∑ i ∈ s, (p i).natDegree) * l1 (∏ i ∈ s, p i) := by
  rw [pow_mul]
  exact (prod_l1 s p).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (l1_nonneg _))

end Dn.Mahler
end
end

end

section

/-! Dn.Dominant -/
section
/-! A separation criterion for bivariate polynomials over the integers.
We store the exponent in the inner variable first. Both the coefficient
height and the values at complex points use this same finite support. -/

noncomputable section
namespace Dn
open Polynomial Finset Sylvester

def bsupport (F : (ℤ[X])[X]) : Finset (ℕ × ℕ) :=
  F.support.biUnion (fun j => (F.coeff j).support ×ˢ ({j} : Finset ℕ))

theorem mem_bsupport {F : (ℤ[X])[X]} {p : ℕ × ℕ} :
    p ∈ bsupport F ↔ (F.coeff p.2).coeff p.1 ≠ 0 := by
  simp only [bsupport,mem_biUnion,mem_product,mem_singleton,mem_support_iff]
  constructor
  · rintro ⟨j,_,h,hj⟩
    rwa [hj]
  · intro h
    exact ⟨_,fun he => h (by rw [he,coeff_zero]),h,rfl⟩

theorem bsupport_nonempty_iff {F : (ℤ[X])[X]} : (bsupport F).Nonempty ↔ F ≠ 0 := by
  constructor
  · rintro ⟨p,hp⟩ h
    exact (mem_bsupport.mp hp) (by simp [h])
  · intro hn
    by_contra he
    apply hn
    ext j i
    by_contra hi
    exact he ⟨(i,j),mem_bsupport.mpr hi⟩

theorem sum_bsupport {A : Type*} [AddCommMonoid A] (F : (ℤ[X])[X]) (f : ℕ × ℕ → A) :
    ∑ p ∈ bsupport F, f p =
    ∑ j ∈ F.support, ∑ i ∈ (F.coeff j).support, f (i,j) := by
  unfold bsupport
  rw [Finset.sum_biUnion]
  · simp only [Finset.sum_product,Finset.sum_singleton]
  · intro j _ k _ h
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have e1 := mem_singleton.mp (mem_product.mp ha).2
    have e2 := mem_singleton.mp (mem_product.mp hb).2
    exact h (e1.symm.trans e2)

theorem bheight_sum (F : (ℤ[X])[X]) :
    (bheight F : ℝ) = ∑ p ∈ bsupport F, ‖((F.coeff p.2).coeff p.1 : ℂ)‖ := by
  rw [sum_bsupport]
  change ((∑ j ∈ F.support, ∑ i ∈ (F.coeff j).support,
    ((F.coeff j).coeff i).natAbs : ℕ) : ℝ) = _
  simp only [Nat.cast_sum, (dnCompat% Int.cast_natAbs Nat.cast_natAbs), Int.cast_abs,
    Complex.norm_intCast]

theorem graph_eval_sum (F : (ℤ[X])[X]) (u v : ℂ) :
    (graphHom (C v) F).eval u =
      ∑ p ∈ bsupport F, ((F.coeff p.2).coeff p.1 : ℂ) * (u^p.1*v^p.2) := by
  rw [sum_bsupport]
  change (evalRingHom u) (eval₂ (mapRingHom (Int.castRingHom ℂ)) (C v) F) = _
  rw [eval₂_eq_sum, Polynomial.sum_def, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow]
  change ((F.coeff j).map (Int.castRingHom ℂ)).eval u * (eval u (C v))^j = _
  rw [eval_C,eval_map,eval₂_eq_sum,Polynomial.sum_def,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_assoc _ _ _

/-- A single monomial exceeding all others by a factor at least the coefficient
height prevents cancellation regardless of coordinate and coefficient phases. -/
theorem dominant_pair_le {F : (ℤ[X])[X]} {u v : ℂ} {B : ℝ} {i j : ℕ}
    (hB : (bheight F : ℝ) ≤ B) (hu : u ≠ 0) (hv : v ≠ 0)
    (hi : (F.coeff j).coeff i ≠ 0)
    (hd : ∀ k l : ℕ, (F.coeff l).coeff k ≠ 0 → (k,l) ≠ (i,j) →
      B * (‖u‖^k*‖v‖^l) ≤ ‖u‖^i*‖v‖^j) :
    (graphHom (C v) F).eval u ≠ 0 := by
  intro h
  let c (p : ℕ × ℕ) : ℂ := ((F.coeff p.2).coeff p.1 : ℂ)
  let t (p : ℕ × ℕ) : ℂ := c p * (u^p.1 * v^p.2)
  let D := (bsupport F).erase (i,j)
  let W := ‖u‖^i * ‖v‖^j
  have hw : 0 < W := mul_pos (pow_pos (norm_pos_iff.mpr hu) _) (pow_pos (norm_pos_iff.mpr hv) _)
  have hm : (i,j) ∈ bsupport F := mem_bsupport.mpr hi
  rw [graph_eval_sum] at h
  change ∑ p ∈ bsupport F, t p = 0 at h
  rw [← sum_erase_add _ _ hm] at h
  have ht : (∑ p ∈ D, t p) = -t (i,j) := eq_neg_of_add_eq_zero_left h
  have hab (p : ℕ × ℕ) : ‖t p‖ = ‖c p‖ * (‖u‖^p.1 * ‖v‖^p.2) := by
    simp only [t,norm_mul,norm_pow]
  have hc : 1 ≤ ‖c (i,j)‖ := by
    change 1 ≤ ‖((F.coeff j).coeff i : ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hi
  have hrest : (∑ p ∈ D, ‖c p‖) < (bheight F : ℝ) := by
    rw [bheight_sum]
    change (∑ p ∈ D, ‖c p‖) < ∑ p ∈ bsupport F, ‖c p‖
    rw [← sum_erase_add _ _ hm]
    exact lt_add_of_pos_right _ (zero_lt_one.trans_le hc)
  have hpos : 0 ≤ B := le_trans (by positivity) hB
  have bad : B * W < B * W := by
    calc
      B * W ≤ B * ‖t (i,j)‖ := by
        rw [hab]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw.le hc) hpos
      _ = B * ‖∑ p ∈ D, t p‖ := by rw [ht,norm_neg]
      _ ≤ B * ∑ p ∈ D, ‖t p‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hpos
      _ ≤ (∑ p ∈ D, ‖c p‖) * W := by
        rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hne,hp'⟩ := Finset.mem_erase.mp hp
        rw [hab,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hd _ _ (mem_bsupport.mp hp') hne) (norm_nonneg _)
      _ < B * W := mul_lt_mul_of_pos_right (hrest.trans_le hB) hw
  exact lt_irrefl _ bad

/-- A single monomial exceeding all others by a factor above the coefficient
height prevents cancellation regardless of coordinate and coefficient phases. -/
theorem dominant_pair {F : (ℤ[X])[X]} {u v : ℂ} {B : ℝ} {i j : ℕ}
    (hB : (bheight F : ℝ) < B) (hu : u ≠ 0) (hv : v ≠ 0)
    (hi : (F.coeff j).coeff i ≠ 0)
    (hd : ∀ k l : ℕ, (F.coeff l).coeff k ≠ 0 → (k,l) ≠ (i,j) →
      B * (‖u‖^k*‖v‖^l) ≤ ‖u‖^i*‖v‖^j) :
    (graphHom (C v) F).eval u ≠ 0 := by
  exact dominant_pair_le hB.le hu hv hi hd

end Dn
end
end

/-! Dn.Weights -/
section
/-!
The divisibility condition in the function-field argument forces a
constant weight on the support of F. In particular three noncollinear
exponents give the injectivity condition required by branch_exists.
-/
noncomputable section
namespace Dn.Curve
open Polynomial Jet
local notation "R₂" => (ℤ[X])[X]

private theorem euler_coeff {A : Type*} [CommRing A] (P : A[X]) (k : ℕ) :
    (X * P.derivative).coeff k = P.coeff k * k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

theorem weight_coeff (F : R₂) (a b i j : ℕ) :
    ((Q F a b).coeff j).coeff i =
      (F.coeff j).coeff i * ((a : ℤ)*j - (b : ℤ)*i) := by
  simp only [Q, mul_assoc, coeff_sub, coeff_natCast_mul, euler_coeff, coeff_C_mul,
    Bound.coeff_dx, coeff_mul_natCast]
  ring

theorem difference_coeff (F : R₂) (a b c d i j : ℕ) :
    ((Q F a b - Q F c d).coeff j).coeff i =
      (F.coeff j).coeff i * (((a : ℤ)-c)*j - ((b : ℤ)-d)*i) := by
  rw [coeff_sub, coeff_sub, weight_coeff, weight_coeff]
  ring

private theorem outer_degree_le (F : R₂) (a b c d : ℕ) :
    (Q F a b - Q F c d).natDegree ≤ F.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  ext i
  rw [difference_coeff, coeff_eq_zero_of_natDegree_lt hj, coeff_zero, zero_mul]

private theorem inner_degree_le (F : R₂) (a b c d j : ℕ) :
    ((Q F a b - Q F c d).coeff j).natDegree ≤ (F.coeff j).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [difference_coeff, coeff_eq_zero_of_natDegree_lt hi, zero_mul]

private theorem constant_multiplier {A : Type*} [CommRing A] [IsDomain A]
    {P H : A[X]} (hp : P ≠ 0) (h : (P*H).natDegree ≤ P.natDegree) :
    ∃ k : A, C k = H := by
  apply natDegree_eq_zero.mp
  by_cases hh : H = 0
  · simp [hh]
  rw [natDegree_mul hp hh] at h
  omega

/-- If the weight difference is zero on the arithmetic curve, it is
an integral constant multiple of F. -/
theorem weight_constant_multiplier {F : R₂} (hf : F ≠ 0) {a b c d : ℕ}
    (h : F ∣ Q F a b - Q F c d) :
    ∃ k : ℤ, Q F a b - Q F c d = F * C (C k) := by
  obtain ⟨H,he⟩ := h
  have ho := outer_degree_le F a b c d
  rw [he] at ho
  obtain ⟨G, rfl⟩ := constant_multiplier hf ho
  have hi := inner_degree_le F a b c d F.natDegree
  rw [he, coeff_mul_C, coeff_natDegree] at hi
  obtain ⟨k, rfl⟩ := constant_multiplier (leadingCoeff_ne_zero.mpr hf) hi
  exact ⟨k, he⟩

/-- Every support exponent (i,j) lies on the same integral affine line. -/
theorem weight_line {F : R₂} (hf : F ≠ 0) {a b c d : ℕ}
    (h : F ∣ Q F a b - Q F c d) :
    ∃ k : ℤ, ∀ i j : ℕ, (F.coeff j).coeff i ≠ 0 →
      ((a : ℤ)-c)*j - ((b : ℤ)-d)*i = k := by
  obtain ⟨k, hk⟩ := weight_constant_multiplier hf h
  refine ⟨k, ?_⟩
  intro i j hij
  have he := difference_coeff F a b c d i j
  rw [hk, coeff_mul_C, coeff_mul_C] at he
  exact mul_left_cancel₀ hij he.symm

end Dn.Curve
end
end

/-! Dn.Support -/
section
/-! A collinear support would have a dominant coefficient either at
the center itself or after inverting its second coordinate. -/
noncomputable section
namespace Dn.Curve
open Polynomial Jet

private theorem signs {p q x y : ℤ} (hne : p ≠ 0 ∨ q ≠ 0) (hs : 0 ≤ p*q)
    (h : p*y = q*x) (hm : 0 ≤ x+y) : 0 ≤ x := by
  by_contra! hneg
  have hp : 0 < y := by omega
  have he : p*q*(x*y) = (p*y)^2 := by
    calc
      _ = p*y*(q*x) := by ring
      _ = _ := by rw [← h,sq]
  have hw : (p*y)^2 = 0 := le_antisymm
    (he ▸ mul_nonpos_of_nonneg_of_nonpos hs (mul_nonpos_of_nonpos_of_nonneg hneg.le hp.le))
    (sq_nonneg _)
  have hz : p*y = 0 := sq_eq_zero_iff.mp hw
  exact hne.elim (fun h => h ((mul_eq_zero.mp hz).resolve_right hp.ne'))
    (fun hq => hq ((mul_eq_zero.mp (h.symm.trans hz)).resolve_right hneg.ne))

private theorem aligned {p q x y : ℤ} (hne : p ≠ 0 ∨ q ≠ 0) (hs : 0 ≤ p*q)
    (h : p*y = q*x) (hm : 0 ≤ x+y) : 0 ≤ x ∧ 0 ≤ y :=
  ⟨signs hne hs h hm, signs hne.symm (by rwa [mul_comm]) h.symm (by omega)⟩

private theorem dom {a b B : ℝ} (ha : 1 < a) (hb : 1 < b) (hB : B ≤ a) (hB' : B ≤ b)
    {i j k l : ℕ} (h : k ≤ i) (h' : l ≤ j) (hne : (k,l) ≠ (i,j)) :
    B * (a^k * b^l) ≤ a^i * b^j := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rcases h.eq_or_lt with he|hl
  · have hh : l+1 ≤ j := by by_contra xx; exact hne (Prod.ext he (by omega))
    calc
      _ ≤ b * (a^k * b^l) := by gcongr
      _ = a^k * b^(l+1) := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ ha.le h) (pow_le_pow_right₀ hb.le hh)
        (by positivity) (by positivity)
  · calc
      _ ≤ a * (a^k * b^l) := by gcongr
      _ = a^(k+1) * b^l := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ ha.le hl) (pow_le_pow_right₀ hb.le h')
        (by positivity) (by positivity)

private theorem dom_inv {a b B : ℝ} (ha : 1 < a) (hb : 1 < b) (hB : B ≤ a) (hB' : B ≤ b)
    {i j k l : ℕ} (h : k ≤ i) (h' : j ≤ l) (hne : (k,l) ≠ (i,j)) :
    B * (a^k * (b⁻¹)^l) ≤ a^i * (b⁻¹)^j := by
  have hb0 : 0 < b := by linarith
  rw [inv_pow,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  apply dom ha hb hB hB' h h'
  simp only [ne_eq, Prod.mk.injEq] at hne ⊢
  exact fun h => hne ⟨h.1,h.2.symm⟩

/-- A small polynomial vanishing at the center and its partially inverted
conjugate has no nontrivial constant weight on its support. -/
theorem no_weight_line {F : (ℤ[X])[X]} {u v : ℂ} (hf : F ≠ 0)
    (hu : 1 < ‖u‖) (hv : 1 < ‖v‖)
    (hB : (bheight F : ℝ) < min ‖u‖ ‖v‖)
    (hz : (graphHom (C v) F).eval u = 0)
    (hz' : (graphHom (C v⁻¹) F).eval u = 0)
    {p q t : ℤ} (hne : p ≠ 0 ∨ q ≠ 0)
    (hw : ∀ i j : ℕ, (F.coeff j).coeff i ≠ 0 → p*j - q*i = t) : False := by
  have hne' := bsupport_nonempty_iff.mpr hf
  have hu' := norm_pos_iff.mp (zero_lt_one.trans hu)
  have hv' := norm_pos_iff.mp (zero_lt_one.trans hv)
  rcases le_or_gt 0 (p*q) with hs|hs
  · obtain ⟨⟨i,j⟩,hij,hmax⟩ := Finset.exists_max_image (bsupport F)
      (fun z => z.1+z.2) hne'
    have hc : (F.coeff j).coeff i ≠ 0 := mem_bsupport.mp hij
    refine dominant_pair hB hu' hv' hc ?_ hz
    intro k l hkl hdiff
    have hm : k+l ≤ i+j := hmax (k,l) (mem_bsupport.mpr hkl)
    have he : p*((j:ℤ)-l) = q*((i:ℤ)-k) := by
      linear_combination hw i j hc - hw k l hkl
    have hh := aligned hne hs he (by omega)
    exact dom hu hv (min_le_left _ _) (min_le_right _ _) (by omega) (by omega) hdiff
  · obtain ⟨⟨i,j⟩,hij,hmax⟩ := Finset.exists_max_image (bsupport F)
      (fun z => (z.1:ℤ)-z.2) hne'
    have hc : (F.coeff j).coeff i ≠ 0 := mem_bsupport.mp hij
    refine dominant_pair hB hu' (inv_ne_zero hv') hc ?_ hz'
    intro k l hkl hdiff
    have hm : (k:ℤ)-l ≤ (i:ℤ)-j := hmax (k,l) (mem_bsupport.mpr hkl)
    have he : p*((l:ℤ)-j) = -q*((i:ℤ)-k) := by
      linear_combination hw k l hkl - hw i j hc
    have hh := aligned (p:=p) (q:=-q) (by omega) (by rw [mul_neg]; omega) he (by omega)
    rw [norm_inv]
    exact dom_inv hu hv (min_le_left _ _) (min_le_right _ _) (by omega) (by omega) hdiff

theorem no_binomial {F : (ℤ[X])[X]} {u v : ℂ} (hf : F ≠ 0)
    (hu : 1 < ‖u‖) (hv : 1 < ‖v‖)
    (hB : (bheight F : ℝ) < min ‖u‖ ‖v‖)
    (hz : (graphHom (C v) F).eval u = 0)
    (hz' : (graphHom (C v⁻¹) F).eval u = 0) :
    ∀ a b c d : ℕ, F ∣ Q F a b - Q F c d → a = c ∧ b = d := by
  intro a b c d hd
  obtain ⟨t,hw⟩ := weight_line hf hd
  by_contra h
  exact no_weight_line hf hu hv hB hz hz' (by omega) hw

end Dn.Curve

end
end

end

section

noncomputable section
namespace D18.Uniform.Regime
open Translate Power

private theorem poly_fin_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ → ℂ)
    (hf : ∀ i, Poly inc (f i)) : Poly inc (fun r s => ∑ i ∈ S, f i r s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,map_zero] using Poly.coeff (ι := inc) 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

private theorem clear_monomial {q : ℂ} (hq : q ≠ 0) (z x y : ℂ)
    {i j N : ℕ} (hle : i+j ≤ N) :
    z * q^(N-(i+j)) * (x^i * y^j) = q^N * (z * ((x/q)^i * (y/q)^j)) := by
  have he : q^N = q^(N-(i+j)) * (q^i * q^j) := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel hle]
  rw [he, div_pow, div_pow]
  field_simp
  ring

private theorem inc_inj : Function.Injective inc := by
  intro a b hab
  by_contra hn
  have h := discrete (sub_ne_zero.mpr hn)
  simp [hab] at h
  norm_num at h

/-- A second-coordinate sign change in the radicals gives inversion of the
second center. A common power of the parameter clears every denominator
before applying biquadratic independence. -/
theorem sum_inv {n : R} (p : Regime n) (hlarge : 32 * norm n ^ 6 + 2 * norm n < norm p.c)
    (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℤ)
    (h : ∑ i ∈ S, (a i : ℂ) * (p.x.u^i.1 * p.y.u^i.2) = 0) :
    ∑ i ∈ S, (a i : ℂ) * (p.x.u^i.1 * (p.y.u⁻¹)^i.2) = 0 := by
  let N := ∑ i ∈ S, (i.1+i.2)
  have hn : inc n ≠ 0 := fun e => p.nonzero (inc_inj (e.trans (map_zero inc).symm))
  let t (i : ℕ × ℕ) (r s : ℂ) :=
    inc ((a i : R)*n^(N-(i.1+i.2))) *
      (((inc p.x.t + r)^2)^i.1 * ((inc p.y.t + s)^2)^i.2)
  have ht (i : ℕ × ℕ) : Poly inc (t i) :=
    (Poly.coeff ((a i : R)*n^(N-(i.1+i.2)))).mul
      (((((Poly.coeff p.x.t).add Poly.X).pow 2).pow i.1).mul
        ((((Poly.coeff p.y.t).add Poly.Y).pow 2).pow i.2))
  have eval (r s : ℂ) : ∑ i ∈ S, t i r s =
      inc n ^ N * ∑ i ∈ S, (a i : ℂ) * ((((inc p.x.t + r)^2)/inc n)^i.1 *
        (((inc p.y.t + s)^2)/inc n)^i.2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    unfold t
    rw [map_mul,map_intCast,map_pow]
    exact clear_monomial hn _ _ _
      (Finset.single_le_sum (f:=fun i => (i.1+i.2)) (fun _ _ => Nat.zero_le _) hi)
  have h0 : ∑ i ∈ S, t i p.x.r p.y.r = 0 := by
    rw [eval,←p.x.coord,←p.y.coord,h,mul_zero]
  have h1 := center_conjugation inc_inj p.nonzero p.quad p.sorted hlarge
    p.x.radical p.y.radical (poly_fin_sum S t ht) h0 (s':= -p.y.r)
    p.x.radical (by rw [neg_mul_neg,p.y.radical])
  have hy : (inc p.y.t + -p.y.r)^2 / inc n = p.y.u⁻¹ := by
    have hh : (inc p.y.t+p.y.r)*(inc p.y.t-p.y.r) = inc n := by
      rw [← sq_sub_sq,sq,sq,p.y.radical,←map_mul,p.y.root,map_add,add_sub_cancel_left]
    rw [←sub_eq_add_neg, p.y.coord]
    apply eq_inv_of_mul_eq_one_left
    rw [div_mul_div_comm, ←mul_pow, mul_comm (inc p.y.t - p.y.r), hh, sq,
      div_self (mul_ne_zero hn hn)]
  rw [eval,←p.x.coord,hy] at h1
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hn)

end D18.Uniform.Regime
end

end

section

noncomputable section
namespace D18.Uniform.Regime
open Dn Polynomial Translate

private theorem norm_threshold {n c : R} (h : (3+‖inc n‖)^8 < ‖inc c‖) :
    32 * norm n ^ 6 + 2 * norm n < norm c := by
  let A := 3+‖inc n‖
  have ha : 3 ≤ A := le_add_of_nonneg_right (norm_nonneg _)
  have he : ‖inc n‖ ≤ A := le_add_of_nonneg_left (by norm_num)
  have h12 := pow_le_pow_left₀ (norm_nonneg _) he 12
  have h2 := (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ A) (show 2 ≤ 12 by decide))
  have h34 : (34:ℝ) ≤ A^4 := (show (34:ℝ) ≤ 3^4 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) ha _)
  have hc : 32 * (‖inc n‖^2)^6 + 2 * ‖inc n‖^2 < ‖inc c‖^2 := by
    calc
      _ ≤ 34*A^12 := by rw [←pow_mul]; norm_num; linarith
      _ ≤ A^4*A^12 := mul_le_mul_of_nonneg_right h34 (by positivity)
      _ = (A^8)^2 := by ring
      _ < _ := pow_lt_pow_left₀ h (by positivity) (by decide)
  rw [inc_norm, inc_norm] at hc
  exact_mod_cast hc

/-- Polynomial relations at these centers survive inversion of the second. -/
theorem hInv {n : R} (p : Regime n) (hlarge : (3+‖inc n‖)^8 < ‖inc p.c‖)
    (F : (ℤ[X])[X]) (h : (graphHom (C p.y.u) F).eval p.x.u = 0) :
    (graphHom (C p.y.u⁻¹) F).eval p.x.u = 0 := by
  rw [graph_eval_sum] at h ⊢
  exact p.sum_inv (norm_threshold hlarge) (bsupport F) (fun i => (F.coeff i.2).coeff i.1) h

end D18.Uniform.Regime
end

end

section

/-! Dn.Field -/
section
/-!
The differentiated determinant in the function field of a curve.
The restriction homomorphism φ and a differentiation δ obeying the indicated
implicit chain rule are the input to the calculation.
-/
noncomputable section
namespace Dn.Jet
open Polynomial Sylvester Finset
local notation "R₂" => (ℤ[X])[X]

variable {K : Type*} [Field K]

private theorem weighted_power (δ : K → K)
    (dm : ∀ a b, δ (a*b) = δ a*b+a*δ b) {p B z : K}
    (h : δ p * B = p*z) (k : ℕ) :
    δ (p^k) * B = p^k * k * z := by
  induction k with
  | zero =>
    have hone : δ 1 = 0 := by
      have hh := dm 1 1
      rw [one_mul, one_mul, mul_one] at hh
      exact add_left_cancel ((add_zero (δ 1)).trans hh).symm
    simp [hone]
  | succ k ih =>
    rw [pow_succ, dm, Nat.cast_succ]
    linear_combination p * ih + p^k * h

private theorem dx_x : dx (C X) = 1 := by
  change dx (monomial 0 X) = 1
  rw [dx_monomial, derivative_X, monomial_zero_left, C_1]

private theorem dx_y : dx X = 0 := by
  rw [← monomial_one_one_eq_X, dx_monomial, derivative_one, map_zero]

theorem field_monomial (φ : R₂ →+* K) (δ : K → K)
    (dm : ∀ a b, δ (a*b) = δ a*b+a*δ b) {F : R₂}
    (dc : ∀ P, δ (φ P) * φ (B F) = φ (delta F P)) (a b : ℕ) :
    δ (φ (C X)^a * φ X^b) * φ (B F) =
      (φ (C X)^a * φ X^b) * φ (Q F a b) := by
  have du : δ (φ (C X)) * φ (B F) = φ (C X) * (φ X * φ F.derivative) := by
    rw [dc]
    simp [delta, dx_x, mul_assoc]
  have dv : δ (φ X) * φ (B F) = φ X * (-(φ (C X) * φ (dx F))) := by
    rw [dc]
    simp [delta, dx_y]
    ring
  rw [dm]
  simp only [Q, map_sub, map_mul, map_natCast]
  linear_combination
    φ X^b * weighted_power δ dm du a +
    φ (C X)^a * weighted_power δ dm dv b

private theorem field_product_step (δ : K → K)
    (dm : ∀ a b, δ (a*b) = δ a*b+a*δ b)
    {D M P W q dp dd : K} {k : ℕ}
    (h : D^k * W = M*P)
    (hm : δ M * D = M*q) (hp : δ P * D = dp) (hd : δ D * D = dd) :
    D^(k+2) * δ W = M * (D*dp + (D*q - k*dd)*P) := by
  have hu := congrArg δ h
  rw [dm, dm] at hu
  have hv := weighted_power δ dm (p := D) (B := D) (z := δ D) (mul_comm _ _) k
  rw [pow_add]
  linear_combination
    D^2 * hu - D*W * hv - k*dd * h + D*P * hm + D*M * hp -
    (k:K)*D^k * W * hd

/-- Cleared recurrence restricted to the curve. -/
theorem field_cleared (φ : R₂ →+* K) (δ : K → K)
    (dm : ∀ a b, δ (a*b) = δ a*b+a*δ b) {F : R₂}
    (dc : ∀ P, δ (φ P) * φ (B F) = φ (delta F P))
    (L : R₂) (a b s : ℕ) :
    φ (B F)^(2*s) * δ^[s] (φ (C X)^a * φ X^b * φ L) =
      φ (C X)^a * φ X^b * φ (cleared F L a b s) := by
  induction s with
  | zero => simp [cleared]
  | succ s ih =>
    have hh := field_product_step δ dm ih (field_monomial φ δ dm dc a b) (dc _) (dc _)
    rw [Nat.mul_succ, Function.iterate_succ_apply', cleared]
    simpa only [map_add, map_sub, map_mul, map_ofNat, map_natCast, Nat.cast_mul,
      Nat.cast_ofNat] using hh

variable {N : ℕ}
/-- The determinant identity after clearing all derivatives in the field.
It also applies to an arbitrary subfamily reindexed by Fin N. -/
theorem field_det_identity (φ : R₂ →+* K) (δ : K → K)
    (dm : ∀ a b, δ (a*b) = δ a*b+a*δ b) {F : R₂}
    (dc : ∀ P, δ (φ P) * φ (B F) = φ (delta F P))
    (L : Fin N → R₂) (a b : Fin N → ℕ) :
    (∏ i : Fin N, φ (B F)^(2*i.val)) *
      (Matrix.of fun (i j : Fin N) =>
         δ^[i.val] (φ (C X)^(a j) * φ X^(b j) * φ (L j))).det =
      (∏ j, φ (C X)^(a j) * φ X^(b j)) * φ (W F L a b).det := by
  rw [← Matrix.det_mul_column, RingHom.map_det, ← Matrix.det_mul_row]
  congr 1
  ext i j
  exact field_cleared φ δ dm dc (L j) (a j) (b j) i.val

end Dn.Jet
end
end

noncomputable section
namespace Dn.Curve
open Matrix Polynomial Jet
local notation "R₂" => (ℤ[X])[X]
variable {K ι : Type*} [Field K] {δ : K → K}
def rows (φ : R₂ →+* K) (F : R₂) (s : Columns) (i : ℕ) (j : Fin s.N) :=
  φ (cleared F (s.L j) (s.a j) (s.b j) i)

end Dn.Curve
end

/-! Dn.Restriction -/
section
/-!
The arithmetic curve can be treated over the fraction field of its
integer coordinate ring. Its restriction homomorphism has exactly the
principal kernel (F), and smoothness at the given center makes the
clearing factor B nonzero there.
-/

noncomputable section
namespace Dn.Curve
open Polynomial Jet Sylvester
local notation "R₂" => (ℤ[X])[X]

private theorem restriction_field {R : Type} [CommRing R] (I : Ideal R) [I.IsPrime] :
    ∃ (K : Type) (_ : Field K) (φ : R →+* K), (∀ P, φ P = 0 ↔ P ∈ I) ∧
      ∀ z : K, ∃ p q : R, φ q ≠ 0 ∧ φ p = z * φ q := by
  let A := R ⧸ I
  let K := FractionRing A
  let φ : R →+* K := (algebraMap A K).comp (Ideal.Quotient.mk I)
  refine ⟨K, inferInstance, φ, ?_, ?_⟩
  · intro P
    rw [show φ P=algebraMap A K (Ideal.Quotient.mk I P) by rfl,
      IsFractionRing.to_map_eq_zero_iff,Ideal.Quotient.eq_zero_iff_mem]
  · intro z
    obtain ⟨p,q,hq,hpq⟩ := IsFractionRing.div_surjective (A:=A) z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective q
    have hq' : φ q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R:=A) (K:=K) hq
    exact ⟨p,q,hq',(div_eq_iff hq').mp hpq⟩

/-- Smoothness and invertibility of the two coordinates at one point
ensure that B is nonzero at the generic point. -/
theorem not_dvd_B {F : R₂} {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : (graphHom (C y) F).eval x = 0)
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0) : ¬ F ∣ B F := by
  intro hd
  have he := (evalRingHom x).map_dvd ((graphHom (C y)).map_dvd hd)
  change (graphHom (C y) F).eval x ∣ (graphHom (C y) (B F)).eval x at he
  rw [hz, zero_dvd_iff, B, map_mul, map_mul, graph_x, graph_y,
    eval_mul, eval_mul, eval_X, eval_C] at he
  exact mul_ne_zero (mul_ne_zero hx hy) hs he

end Dn.Curve
end
end

/-! Dn.FunctionFieldDeriv -/
section
/-!
Extending a derivation specified on polynomial representatives to their
quotient field. The derivative of a representative depends only on its
image. Cross multiplication then makes the quotient rule independent of
the choice of numerator and denominator.
-/
noncomputable section
namespace Dn.Curve
set_option maxHeartbeats 1300000

theorem extend_derivative {R K : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (θ : R → K)
    (frac : ∀ z : K, ∃ p q : R, φ q ≠ 0 ∧ φ p = z*φ q)
    (add : ∀ p q, θ (p+q)=θ p + θ q)
    (mul : ∀ p q, θ (p*q)=θ p*φ q + φ p*θ q)
    (ker : ∀ p, φ p=0 → θ p=0) :
    ∃ D : K →+ K, (∀ a b, D (a*b)=D a*b+a*D b) ∧ (∀ p, D (φ p)=θ p) := by
  have compat {p q : R} (h : φ p = φ q) : θ p = θ q := by
    have hh := ker (p-q) (by rw [map_sub,h,sub_self])
    have he := add (p-q) q
    rw [sub_add_cancel,hh,zero_add] at he
    exact he
  choose p q hq hp using frac
  let d : K → K := fun z => (θ (p z)-z*θ (q z))/φ (q z)
  have rule (z : K) (u v : R) (hv : φ v ≠ 0) (hu : φ u=z*φ v) :
      d z*φ v = θ u-z*θ v := by
    have he : φ (p z*v) = φ (u*q z) := by rw [map_mul,map_mul,hp,hu]; ring
    have hh := compat he
    rw [mul,mul,hp,hu] at hh
    unfold d
    rw [div_mul_eq_mul_div,div_eq_iff (hq z)]
    linear_combination hh
  have dz (z : K) : θ (p z) = d z*φ (q z)+z*θ (q z) :=
    (sub_eq_iff_eq_add.mp (rule z _ _ (hq z) (hp z)).symm)
  have dadd (a b : K) : d (a+b)=d a+d b := by
    have hn : φ (q a*q b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hq a) (hq b)
    apply mul_right_cancel₀ hn
    rw [rule _ (p a*q b+p b*q a) _ hn (by rw [map_add,map_mul,map_mul,map_mul,hp,hp];ring)]
    rw [add,mul,mul,mul,map_mul,dz,dz,hp,hp]
    ring
  have dmul (a b : K) : d (a*b)=d a*b+a*d b := by
    have hn : φ (q a*q b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hq a) (hq b)
    apply mul_right_cancel₀ hn
    rw [rule _ (p a*p b) _ hn (by rw [map_mul,map_mul,hp,hp];ring)]
    rw [mul,mul,map_mul,dz,dz,hp,hp]
    ring
  have dzero : d 0 = 0 := by simpa using (dadd 0 0).symm
  have hone : θ 1 = 0 := by simpa using (mul 1 1).symm
  refine ⟨⟨⟨d,dzero⟩,dadd⟩,dmul,?_⟩
  intro u
  change d (φ u) = _
  simpa only [map_one,mul_one,hone,mul_zero,sub_zero] using
    rule (φ u) u 1 (by simp) (by simp)

end Dn.Curve
end
end

/-! Dn.FunctionField -/
section
/-!
The characteristic-zero function field of the irreducible curve and its
derivative along the first coordinate. We divide by the image of F_y,
which is nonzero at the specified smooth point. This works even when
one of the coordinates vanishes.
-/
noncomputable section
namespace Dn.Curve
open Polynomial Jet
local notation "R₂" => (ℤ[X])[X]
set_option maxHeartbeats 1500000

theorem dx_mul (P Q : R₂) : dx (P*Q) = dx P*Q + P*dx Q := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul,dx_add,hp,hq,dx_add]
    ring
  | monomial i p =>
    induction Q using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [mul_add,dx_add,hf,hg,dx_add]
      ring
    | monomial j q =>
      rw [monomial_mul_monomial,dx_monomial,dx_monomial,dx_monomial,
        monomial_mul_monomial,monomial_mul_monomial,derivative_mul,map_add]

private theorem coordinate_derivative {K : Type} [Field K]
    (F : R₂) (φ : R₂ →+* K) (hker : ∀ P, φ P=0 ↔ F ∣ P)
    (hfy : φ F.derivative ≠ 0)
    (hfrac : ∀ z : K, ∃ p q : R₂, φ q ≠ 0 ∧ φ p=z*φ q) :
    ∃ D : K →+ K, (∀ a b, D (a*b)=D a*b+a*D b) ∧
      (∀ P, D (φ P)*φ (B F)=φ (delta F P)) := by
  let θ := fun P : R₂ => φ (F.derivative*dx P - dx F*P.derivative) / φ F.derivative
  have hadd (P Q : R₂) : θ (P+Q)=θ P+θ Q := by
    unfold θ
    simp only [dx_add,map_mul,map_add,map_sub]
    ring
  have hmul (P Q : R₂) : θ (P*Q)=θ P*φ Q + φ P*θ Q := by
    unfold θ
    simp only [dx_mul,derivative_mul,map_mul,map_add,map_sub]
    ring
  have he (P : R₂) (hp : φ P=0) : θ P=0 := by
    obtain ⟨Q,rfl⟩ := (hker _).mp hp
    have hf := (hker F).mpr dvd_rfl
    have hf' : θ F=0 := by unfold θ; rw [mul_comm F.derivative,sub_self,map_zero,zero_div]
    rw [hmul,hf,hf',zero_mul,zero_mul,add_zero]
  obtain ⟨D,hprod,hθ⟩ := extend_derivative φ θ hfrac hadd hmul he
  refine ⟨D,hprod,?_⟩
  intro P
  rw [hθ, B,delta,map_mul φ (C X*X),map_mul φ (C X*X)]
  unfold θ
  dnFieldRing

set_option synthInstance.maxHeartbeats 500000 in
theorem function_field {F : R₂} (hp : Irreducible F)
    {x y : ℂ} (hz : (graphHom (C y) F).eval x=0)
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (φ : R₂ →+* K) (D : K →+ K),
      (∀ P, φ P=0 ↔ F ∣ P) ∧ (∀ a b, D (a*b)=D a*b+a*D b) ∧
      (∀ P, D (φ P)*φ (B F)=φ (delta F P)) := by
  let I := Ideal.span ({F} : Set R₂)
  let _ : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  obtain ⟨K,hK,φ,hI,hfrac⟩ := restriction_field I
  have hker (P : R₂) : φ P=0 ↔ F ∣ P :=
    (hI P).trans Ideal.mem_span_singleton
  let ψ := (evalRingHom x).comp (graphHom (C y))
  have hz' : ψ F = 0 := hz
  have vanish (P : R₂) (h : φ P=0) : ψ P = 0 := by
    obtain ⟨Q,rfl⟩ := (hker _).mp h
    rw [map_mul,hz',zero_mul]
  have hchar : CharZero K := by
    constructor
    intro i j he
    have h := vanish ((i:R₂)-j) (by rw [map_sub,map_natCast,map_natCast,he,sub_self])
    rw [map_sub,map_natCast,map_natCast,sub_eq_zero] at h
    exact_mod_cast h
  have hfy : φ F.derivative ≠ 0 := fun h => hs (vanish _ h)
  obtain ⟨D,hprod,hchain⟩ := coordinate_derivative F φ hker hfy hfrac
  exact ⟨K,inferInstance,hchar,φ,D,hker,hprod,hchain⟩

theorem function_field_nonzero {F : R₂} {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : (graphHom (C y) F).eval x=0) (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    {K : Type*} [Field K] {φ : R₂ →+* K} (hker : ∀ P, φ P=0 ↔ F ∣ P) :
    φ (B F) ≠ 0 := fun h => not_dvd_B hx hy hz hs ((hker _).mp h)

end Dn.Curve
end
end

end

section

/-! Dn.GapRatio -/
section
/-! Reduction from two separated characters to the degree of a power. -/
noncomputable section
namespace Dn.Curve
open Polynomial Jet
local notation "R₂" => (ℤ[X])[X]

variable {K : Type} [Field K]

private theorem bpow {P : R₂} {k l : ℕ} (h : Bound P k l) (n : ℕ) :
    Bound (P^n) (n*k) (l^n) := by
  induction n with
  | zero => simpa using Bound.nat 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, pow_succ]
    exact ih.mul h

def shiftPoly (P : R₂) (w : ℕ) (u v : ℤ) := P^w * (C X)^u.toNat * X^v.toNat

theorem shift_bound {P : R₂} {k l : ℕ} (h : Bound P k l) {w E : ℕ} {u v : ℤ}
    (hw : w*k ≤ E) (hu : |u| ≤ (E:ℤ)) (hv : |v| ≤ (E:ℤ)) :
    Bound (shiftPoly P w u v) (3*E) (l^w) := by
  apply (((bpow h w).mul (bpow Bound.x u.toNat)).mul (bpow Bound.y v.toNat)).mono
  · simp only [mul_one]
    rw [abs_le] at hu hv
    omega
  · simp

theorem monomial_ratio {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (a b : ℤ) :
    x^a*y^b * (x^(-a).toNat * y^(-b).toNat) = x^a.toNat * y^b.toNat := by
  have hp (z : K) (hz : z ≠ 0) (c : ℤ) : z^c * z^(-c).toNat = z^c.toNat := by
    rw [← zpow_natCast, ← zpow_add₀ hz,
      show c + ((-c).toNat:ℤ) = ↑c.toNat by omega, zpow_natCast]
  rw [mul_mul_mul_comm, hp x hx, hp y hy]

theorem nonconstant_character (φ : R₂ →+* K) {F : R₂} (D : K →+ K)
    (dm : ∀ a b, D (a*b) = D a*b+a*D b)
    (dc : ∀ P, D (φ P) * φ (B F) = φ (delta F P))
    (hx : φ (C X) ≠ 0) (hy : φ X ≠ 0)
    (hk : ∀ P, φ P = 0 ↔ F ∣ P)
    (hw : ∀ a b c d : ℕ, F ∣ Q F a b - Q F c d → a = c ∧ b = d)
    {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    D (φ (C X)^a * φ X^b) ≠ 0 := by
  intro hd
  have ht := monomial_ratio hx hy a b
  have hp := field_monomial φ D dm dc a.toNat b.toNat
  have hn := field_monomial φ D dm dc (-a).toNat (-b).toNat
  have hdiv : F ∣ Q F a.toNat b.toNat - Q F (-a).toNat (-b).toNat := by
    apply (hk _).mp
    rw [map_sub, sub_eq_zero]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero a.toNat hx) (pow_ne_zero b.toNat hy))
    rw [← hp, ← ht, dm, hd, zero_mul, zero_add, mul_assoc, hn]
    simp only [mul_assoc]
  obtain ⟨h₁,h₂⟩ := hw _ _ _ _ hdiv
  omega

theorem shift_power {x y p q c : K} (hx : x ≠ 0) (hy : y ≠ 0)
    {r s a b u v : ℤ} {m w : ℕ} (hr : w*r = (m:ℤ)*a + u) (hs : w*s = (m:ℤ)*b + v)
    (h : x^r*y^s*p = c*q) :
    (x^a*y^b)^m * (p^w * x^u.toNat * y^v.toNat) =
      c^w * (q^w * x^(-u).toNat * y^(-v).toNat) := by
  have h₀ (z : K) (hz : z ≠ 0) (r a u : ℤ) (hr : w*r = (m:ℤ)*a + u) :
      (z^r)^w = (z^a)^m * z^u := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm r, hr, zpow_add₀ hz,
      mul_comm (m:ℤ), zpow_mul, zpow_natCast]
  have hw := congrArg (fun z : K => z^w) h
  simp only [mul_pow, h₀ x hx r a u hr, h₀ y hy s b v hs] at hw
  calc
    _ = ((x^a)^m * x^u * ((y^b)^m * y^v) * p^w) *
        (x^(-u).toNat * y^(-v).toNat) := by
      rw [mul_pow]
      conv_lhs =>
        rw [mul_assoc (p^w), ← monomial_ratio hx hy u v]
      ring
    _ = _ := by rw [hw]; ring

end Dn.Curve
end
end

/-! Dn.GapDegree -/
section
/-! A direct degree obstruction to cancellation of two widely separated
characters, avoiding any assumption on places of the curve. -/
noncomputable section
namespace Dn.Curve
open Polynomial Jet
local notation "R₂" => (ℤ[X])[X]

variable {K : Type} [Field K] [CharZero K]

theorem ratio_obstruction (φ : R₂ →+* K) {F : R₂} (D : K →+ K)
    (dm : ∀ a b, D (a*b) = D a*b+a*D b)
    (dc : ∀ P, D (φ P) * φ (B F) = φ (delta F P))
    (hx : φ (C X) ≠ 0) (hy : φ X ≠ 0)
    (hk : ∀ P, φ P = 0 ↔ F ∣ P)
    (hw : ∀ a b c d : ℕ, F ∣ Q F a b - Q F c d → a = c ∧ b = d)
    {d h k l l' : ℕ} (hf : F ≠ 0) (hF : Bound F d h)
    {P R : R₂} (hp : Bound P k l) (hq : Bound R k l') (hp' : φ P ≠ 0)
    {r s : ℤ} (gap : (spread d k : ℤ) < |r| + |s|)
    {c : K} (hc : c ≠ 0) (hc' : D c = 0) :
    φ (C X)^r * φ X^s * φ P ≠ c * φ R := by
  intro he
  let T := 8*(d+1)
  let E := T*T*(k+1)
  have ht : 0 < T := by unfold T; omega
  have he' : 0 < E := by unfold E; positivity
  obtain ⟨w,a,b,u,v,hw₀,hw₁,hr,hs,hu,hv⟩ := simultaneous r s T E ht he'
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    rw [h.1, mul_zero, zero_add] at hr
    rw [h.2, mul_zero, zero_add] at hs
    rw [←hr,abs_mul,abs_of_nonneg (Int.natCast_nonneg w)] at hu
    rw [←hs,abs_mul,abs_of_nonneg (Int.natCast_nonneg w)] at hv
    have hw' : 1 ≤ (w:ℤ) := by omega
    have hr' := (le_mul_of_one_le_left (abs_nonneg r) hw').trans hu
    have hs' := (le_mul_of_one_le_left (abs_nonneg s) hw').trans hv
    change (↑(2*E:ℕ):ℤ) < |r| + |s| at gap
    omega
  have hn := nonconstant_character φ D dm dc hx hy hk hw hab
  obtain ⟨L,hl,hi⟩ := independent_powers D dm hn
  let A : R₂ := (C X)^a.toNat * X^b.toNat
  let G : R₂ := (C X)^(-a).toNat * X^(-b).toNat
  have hg : φ G ≠ 0 := by
    unfold G
    rw [map_mul,map_pow,map_pow]
    exact mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
  have hga : φ (C X)^a * φ X^b * φ G = φ A := by
    simp only [A,G,map_mul,map_pow]
    exact monomial_ratio hx hy a b
  have hk' : w*k ≤ E := Nat.mul_le_mul hw₁ (Nat.le_succ k)
  have bp := shift_bound hp hk' hu hv
  have bq := shift_bound hq hk' (show |-u| ≤ (E:ℤ) by rwa [abs_neg])
    (show |-v| ≤ (E:ℤ) by rwa [abs_neg])
  have hp₀ : φ (shiftPoly P w u v) ≠ 0 := by
    simp only [shiftPoly,map_mul,map_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp') (pow_ne_zero _ hx)) (pow_ne_zero _ hy)
  have hs₀ : (φ (C X)^a * φ X^b)^(T*E) * φ (shiftPoly P w u v) =
      c^w * φ (shiftPoly R w (-u) (-v)) := by
    simp only [shiftPoly,map_mul,map_pow]
    exact shift_power hx hy hr hs he
  have hl' := power_degree φ hf ((hk _).mpr dvd_rfl) hF.outer hF.inner L hi hg hga hp₀
    bp.outer bp.inner bq.outer bq.inner (L.pow_mem (hl c hc') w) (pow_ne_zero _ hc) hs₀
  unfold T at hl'
  nlinarith only [hl',he',Nat.zero_le (d*E)]

end Dn.Curve
end
end

/-! Dn.Direct -/
section
/-! Direct Wronskian nondivisibility on a component at the complex point. -/
noncomputable section
namespace Dn.Curve
open Matrix Polynomial Jet
local notation "R₂" => (ℤ[X])[X]

def Spaced (s : Columns) (d k : ℕ) : Prop :=
  ∀ i j, i ≠ j → (spread d (degCost s.N d k) : ℤ) <
    |(s.a i:ℤ)-s.a j| + |(s.b i:ℤ)-s.b j|

private theorem divide_character {K : Type} [Field K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    {i j a b : ℕ} {p q c : K} (h : x^i * y^j * p = c * (x^a * y^b) * q) :
    x^((i:ℤ)-a) * y^((j:ℤ)-b) * p = c*q := by
  rw [zpow_sub₀ hx,zpow_sub₀ hy]
  simp only [zpow_natCast]
  field_simp
  linear_combination h

theorem nondivides_of_gap {F : R₂} {s : Columns} {d h k l A : ℕ}
    (hp : Irreducible F) (hf : Bound F d h) (hs : ∀ j, Bound (s.L j) k l)
    (ha : ∀ j, s.a j + s.b j ≤ A) (gap : Spaced s d k)
    (live : ∀ j, ¬ F ∣ s.L j)
    {u v : ℂ} (hInv : ∀ P : R₂, (graphHom (C v) P).eval u = 0 →
      (graphHom (C v⁻¹) P).eval u = 0)
    (hu : 1 < ‖u‖) (hw : 1 < ‖v‖)
    (hB : (bheight F : ℝ) < min ‖u‖ ‖v‖)
    (hz : (graphHom (C v) F).eval u = 0)
    (hs' : (graphHom (C v) F.derivative).eval u ≠ 0) : ¬ F ∣ s.det F := by
  have inv := hInv F hz
  have weights := no_binomial hp.ne_zero hu hw hB hz inv
  obtain ⟨K,inst,ch,φ,D,hker,dm,dc⟩ := function_field hp hz hs'
  have reg := function_field_nonzero (norm_pos_iff.mp (zero_lt_one.trans hu))
    (norm_pos_iff.mp (zero_lt_one.trans hw)) hz hs' hker
  have hr := reg
  simp only [B, map_mul, ne_eq, mul_eq_zero, not_or] at hr
  have hx := hr.1.1
  have hy := hr.1.2
  let M (j : Fin s.N) := φ (C X)^(s.a j) * φ X^(s.b j)
  let f (j : Fin s.N) := M j * φ (s.L j)
  have hM : ∀ j, M j ≠ 0 := fun _ => mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
  have hfn : ∀ j, f j ≠ 0 := fun j => mul_ne_zero (hM j) (mt (hker _).mp (live j))
  have hsep : MinorGap (rows φ F s) M D s.N := by
    intro i j hij m hm p q hdet c hc₀ hc' he
    let T (p : Fin m → Fin s.N) := (W F (s.L ∘ p) (s.a ∘ p) (s.b ∘ p)).det
    have hh (p : Fin m → Fin s.N) : (firstRows (rows φ F s) p).det = φ (T p) := by
      unfold T
      rw [RingHom.map_det]; rfl
    rw [hh] at hdet
    rw [hh,hh] at he
    have hd : m*(k+m*(2*d+4)) ≤ degCost s.N d k := by unfold degCost; gcongr
    have hb (p : Fin m → Fin s.N) := (hf.wronskian (p := s.L ∘ p) (a := s.a ∘ p)
      (b := s.b ∘ p) (fun j => hs (p j)) (fun j => ha (p j))).mono hd le_rfl
    exact ratio_obstruction φ D dm dc hx hy hker weights hp.ne_zero hf (hb p) (hb q)
      hdet (gap i j hij) hc₀ hc' (divide_character hx hy he)
  have hind := independent_direct (rows φ F s) M f D (fun i => φ (B F)^(2*i))
    (map_zero D) (map_add D) dm hfn hM (fun _ => pow_ne_zero _ reg)
    (fun i j => field_cleared φ D dm dc (s.L j) (s.a j) (s.b j) i)
    hsep le_rfl id Function.injective_id
  intro hd
  have hh := (hker _).mpr hd
  have he := field_det_identity φ D dm dc s.L s.a s.b
  unfold Columns.det at hh
  rw [hh,mul_zero] at he
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ reg)) hind he

end Dn.Curve
end
end

end

section

/-! Dn.Elimination -/
section
/-! Composition of the finite multiplicity estimates. No limits occur here.
The two inputs to be obtained from the two-variable Wronskian are
  * a family of arithmetic factors with the total cost bound,
  * a nonvanishing minor for a proposed small component.
The conclusion below gives an explicit lower bound on the height cost. -/
noncomputable section
namespace Dn
open Polynomial Sylvester Jet
local notation "R₂" => (ℤ[X])[X]

theorem finite_height (s z : Columns) {F : R₂} {x y : ℂ} {q r D h k l A : ℕ}
    (hp : Irreducible F) (hd : 0 < F.natDegree) (hx : 1 < ‖x‖) (hy : y ≠ 0)
    (hz : (graphHom (C y) F).eval x = 0)
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    (hord : HasOrder X q (s.value x y + z.value x y)) (hc : ∀ i, F ∣ z.L i)
    (j : Fin s.N) (hj : s.e j ≠ 0) (hr : r+s.N ≤ q+1)
    (hb : Bound F D h) (hl : ∀ i, Bound (s.L i) k l) (ha : ∀ i, s.a i + s.b i ≤ A)
    (hh : 1 ≤ h) (hl' : 1 ≤ l)
    (hne : ¬ F ∣ s.det F) :
    (‖x‖-1)^r ≤ (expense s.N D h k l A : ℝ) := by
  apply (s.surviving_height z hp hd hx hy hz hs hord hc j hj hr hne).trans
  have hw := hb.wronskian hl ha
  have hN : 0 < s.N := Nat.zero_lt_of_lt j.isLt
  have hcost : 0 < cost s.N D h k A := Nat.succ_pos _
  have high : bheight F ^ (s.det F).natDegree * bheight (s.det F) ^ F.natDegree ≤
      expense s.N D h k l A := by
    unfold expense
    apply Nat.mul_le_mul
    · exact (Nat.pow_le_pow_left hb.size _).trans (Nat.pow_le_pow_right hh hw.outer)
    · apply (Nat.pow_le_pow_left hw.size _).trans
      exact Nat.pow_le_pow_right (by positivity) hb.outer
  exact_mod_cast high

/-- Cost data, with multiplicities represented by repeated indices.
This deliberately states the quantitative input needed from factorization. -/
structure Factors (x y : ℂ) (D B : ℕ) where
  m : ℕ
  P : Fin m → R₂
  t : Fin m → ℕ
  r : Fin m → ℕ
  prime : ∀ i, Irreducible (P i)
  ord : ∀ i, Vanishes (P i) x y (r i)
  inner : ∀ i j, ((P i).coeff j).natDegree ≤ t i
  norm : ∀ i, bheight (P i) ≤ B^(t i)
  budget : ∑ i, ((P i).natDegree + t i) < D * ∑ i, r i

end Dn
end
end

/-! Dn.FactorSelectOrder -/
section
/-! Distributing a prescribed order of vanishing over factors.
After translation, substitute Y = X Z. Divisibility by a power of the
prime X then detects the total order, over the whole polynomial ring in Z. -/
noncomputable section
namespace Dn.FactorSelect
open Polynomial Sylvester
local notation "R₂" => (ℤ[X])[X]

private theorem coeff_ray (P : (ℂ[X])[X]) (j : ℕ) :
    (P.comp (C X * X)).coeff j = P.coeff j * X^j := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← mul_assoc, ← C_pow, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split
    · subst j
      rfl
    · rw [zero_mul]

theorem hasOrder_ray {P : (ℂ[X])[X]} {r : ℕ} :
    HasOrder X r P ↔ (C X)^r ∣ P.comp (C X * X) := by
  rw [← C_pow, C_dvd_iff_dvd_coeff]
  unfold HasOrder
  apply forall_congr'
  intro j
  rw [coeff_ray]
  by_cases hj : j ≤ r
  · have eq : (X:ℂ[X]) ^ r = X^(r-j) * X^j := by rw [← pow_add, Nat.sub_add_cancel hj]
    rw [eq, mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)]
  · rw [Nat.sub_eq_zero_of_le (by omega : r ≤ j), pow_zero]
    exact iff_of_true (one_dvd _) (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)

private theorem split_dvd {R : Type*} [CommRing R] [IsDomain R]
    {p : R} (hp : Prime p) {r : ℕ} {a b : R} (h : p^r ∣ a*b) :
    ∃ i j : ℕ, i+j = r ∧ p^i ∣ a ∧ p^j ∣ b := by
  induction r generalizing a with
  | zero => exact ⟨0, 0, rfl, by simp, by simp⟩
  | succ r ih =>
    by_cases ha : p ∣ a
    · obtain ⟨a, rfl⟩ := ha
      rw [pow_succ', mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at h
      obtain ⟨i, j, heq, hi, hj⟩ := ih h
      exact ⟨i+1, j, by omega, by rw [pow_succ']; exact mul_dvd_mul_left p hi, hj⟩
    · exact ⟨0, r+1, by omega, by simp, hp.pow_dvd_of_dvd_mul_left _ ha h⟩

theorem vanishes_mul {P Q : R₂} {x y : ℂ} {r : ℕ}
    (h : Vanishes (P*Q) x y r) :
    ∃ i j : ℕ, i+j = r ∧ Vanishes P x y i ∧ Vanishes Q x y j := by
  have hd := hasOrder_ray.mp (hasOrder_iff_coeff.mpr h)
  rw [translate, Polynomial.map_mul, mul_comp, mul_comp] at hd
  obtain ⟨i, j, heq, hi, hj⟩ :=
    split_dvd (prime_C_iff.mpr prime_X) hd
  exact ⟨i, j, heq, hasOrder_iff_coeff.mp (hasOrder_ray.mpr hi),
    hasOrder_iff_coeff.mp (hasOrder_ray.mpr hj)⟩

/-- Swap the two polynomial variables to compute the inner degree additively. -/
def flipVars : R₂ →+* R₂ := eval₂RingHom (mapRingHom C) (C X)

theorem coeff_flipVars (P : R₂) (i j : ℕ) :
    ((flipVars P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [_root_.map_add, coeff_add, coeff_add, coeff_add, coeff_add, hp, hq]
  | monomial n a =>
    rw [flipVars, coe_eval₂RingHom, eval₂_monomial, ← C_pow, mul_comm, coeff_C_mul,
      coe_mapRingHom, coeff_map, mul_comm, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : j = n
    · subst j
      simp
    · have h' : n ≠ j := Ne.symm h
      simp_all

theorem flip_ne {P : R₂} (hp : P ≠ 0) : flipVars P ≠ 0 := by
  intro h
  apply hp
  ext j i
  rw [← coeff_flipVars, h]
  simp

def degreeCost (P : R₂) : ℕ := P.natDegree + (flipVars P).natDegree

theorem degreeCost_mul {P Q : R₂} (hp : P ≠ 0) (hq : Q ≠ 0) :
    degreeCost (P*Q) = degreeCost P + degreeCost Q := by
  unfold degreeCost
  rw [_root_.map_mul, natDegree_mul hp hq, natDegree_mul (flip_ne hp) (flip_ne hq)]
  omega

theorem inner_le (P : R₂) (j : ℕ) : (P.coeff j).natDegree ≤ (flipVars P).natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [← coeff_flipVars, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]

theorem degreeCost_le {P : R₂} {d h : ℕ} (hb : Jet.Bound P d h) : degreeCost P ≤ 2*d := by
  have h' : (flipVars P).natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    ext j
    rw [coeff_flipVars, coeff_eq_zero_of_natDegree_lt ((hb.inner j).trans_lt hi), coeff_zero]
  unfold degreeCost
  have := hb.outer
  omega

theorem degreeCost_pos {P : R₂} {x y : ℂ} {r : ℕ}
    (hp : P ≠ 0) (ho : Vanishes P x y r) (hr : 0 < r) : 0 < degreeCost P := by
  by_contra! h
  unfold degreeCost at h
  have h' := inner_le P 0
  have eq : P = C (C ((P.coeff 0).coeff 0)) := by
    exact (eq_C_of_natDegree_eq_zero (by omega : P.natDegree = 0)).trans
      (congrArg C (eq_C_of_natDegree_eq_zero (by omega)))
  have hz := ho.at_center hr
  rw [eq] at hz
  simp only [graphHom, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C, eval_C,
    Int.coe_castRingHom, Int.cast_eq_zero] at hz
  apply hp
  rw [eq, hz, C_0, C_0]

end Dn.FactorSelect
end
end

/-! Dn.MahlerBi -/
section
/-!
Product height for bivariate integral polynomials. Choose a coefficient
in the second variable of largest height in each factor. The univariate
bound supplies one common point on the circle at which their product
is large. Apply the univariate bound again in the remaining variable.
-/
noncomputable section
namespace Dn.Mahler
open Polynomial Finset Sylvester
local notation "R₂" => (ℤ[X])[X]
variable {ι : Type*}

private def row (P : R₂) (i : ℕ) : ℂ[X] := (P.coeff i).map (Int.castRingHom ℂ)
private def atPoint (z : ℂ) : R₂ →+* ℂ[X] :=
  mapRingHom (eval₂RingHom (Int.castRingHom ℂ) z)

theorem l1_int (p : ℤ[X]) :
    l1 (p.map (Int.castRingHom ℂ)) = (Size.int.l1 p : ℝ) := by
  rw [l1_range _ (p.natDegree+1) (natDegree_map_le.trans_lt (Nat.lt_succ_self _)),
    Size.l1_range _ _ (p.natDegree+1) (Nat.lt_succ_self _),Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_map,Int.coe_castRingHom,Complex.norm_intCast]
  change _ = (↑(p.coeff i).natAbs:ℝ)
  rw [(dnCompat% Int.cast_natAbs Nat.cast_natAbs),Int.cast_abs]

private lemma bheight_eq (P : R₂) :
    (bheight P:ℝ) = ∑ j ∈ range (P.natDegree+1), l1 (row P j) := by
  rw [bheight,Size.l1_range _ _ (P.natDegree+1) (Nat.lt_succ_self _),Nat.cast_sum]
  simp only [row,l1_int]
  rfl

private theorem max_row (P : R₂) :
    ∃ j, (bheight P : ℝ) ≤ 2^P.natDegree * l1 (row P j) := by
  obtain ⟨j,_,hj⟩ := exists_max_image (range (P.natDegree+1)) (fun k => l1 (row P k))
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨j,?_⟩
  rw [bheight_eq]
  have hh := sum_le_card_nsmul _ _ _ hj
  rw [card_range,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show P.natDegree+1 ≤ 2^P.natDegree from Nat.lt_two_pow_self))
    (l1_nonneg _))

private lemma coeff_le_l1 (p : ℂ[X]) (j : ℕ) : ‖p.coeff j‖ ≤ l1 p := by
  by_cases hj : p.natDegree < j
  · rw [coeff_eq_zero_of_natDegree_lt hj,norm_zero]
    exact l1_nonneg _
  rw [l1_range _ (p.natDegree+1) (Nat.lt_succ_self _)]
  exact single_le_sum (f:=fun i => ‖p.coeff i‖) (fun _ _ => norm_nonneg _)
    (mem_range.mpr (show j < p.natDegree+1 by omega))

private lemma specialize_coeff (P : R₂) (j : ℕ) (z : ℂ) :
    (atPoint z P).coeff j = (row P j).eval z := by
  rw [atPoint,coe_mapRingHom,coeff_map,row,eval_map]
  rfl

private lemma specialize_le (P : R₂) {z : ℂ} (hz : ‖z‖=1) :
    l1 (atPoint z P) ≤ bheight P := by
  have hd : (atPoint z P).natDegree ≤ P.natDegree := natDegree_map_le
  rw [l1_range _ (P.natDegree+1) (Nat.lt_succ_of_le hd),bheight_eq]
  exact sum_le_sum (fun j _ => by rw [specialize_coeff];exact eval_le _ hz)

open Dn.FactorSelect

private theorem rows_bound (s : Finset ι) (P : ι → R₂) (j : ι → ℕ) :
    (∏ i ∈ s, l1 (row (P i) (j i))) ≤
      5^(∑ i ∈ s, degreeCost (P i)) * bheight (∏ i ∈ s, P i) := by
  obtain ⟨z,hz,hz'⟩ := prod_eval s (fun i => row (P i) (j i))
  rw [eval_prod,norm_prod] at hz'
  have hm : (∏ i ∈ s, ‖(row (P i) (j i)).eval z‖) ≤
      ∏ i ∈ s, l1 (atPoint z (P i)) := by
    apply (dnCompat% prod_le_prod prod_le_prod₀) (fun _ _ => norm_nonneg _)
    intro i _
    rw [←specialize_coeff]
    exact coeff_le_l1 _ _
  have hx : (∑ i ∈ s, (row (P i) (j i)).natDegree) +
      (∑ i ∈ s, (atPoint z (P i)).natDegree) ≤ ∑ i ∈ s, degreeCost (P i) := by
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [degreeCost,add_comm]
    exact Nat.add_le_add natDegree_map_le (natDegree_map_le.trans (inner_le _ _))
  have hs := prod_l1 s (fun i => atPoint z (P i))
  rw [←map_prod] at hs
  refine hz'.trans (mul_le_mul_of_nonneg_left (hm.trans hs) (by positivity) |>.trans ?_)
  rw [←mul_assoc,←pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hx) (specialize_le _ hz)
    (l1_nonneg _) (by positivity)

/-- The product of integral bivariate heights costs at most ten to the
sum of the two partial degrees over the factors. -/
theorem prod_bheight (s : Finset ι) (P : ι → R₂) :
    (∏ i ∈ s, bheight (P i)) ≤
      10^(∑ i ∈ s, degreeCost (P i)) * bheight (∏ i ∈ s, P i) := by
  choose j hj using fun i => max_row (P i)
  have hh := (dnCompat% (prod_le_prod (s:=s)) (prod_le_prod₀ (s:=s))) (fun i _ => Nat.cast_nonneg (α:=ℝ) (bheight (P i)))
    (fun i _ => hj i)
  rw [prod_mul_distrib,prod_pow_eq_pow_sum] at hh
  have hd : (∑ i ∈ s, (P i).natDegree) ≤ ∑ i ∈ s, degreeCost (P i) :=
    sum_le_sum (fun _ _ => Nat.le_add_right _ _)
  have ht := hh.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hd) (rows_bound s P j)
    (prod_nonneg (fun _ _ => l1_nonneg _)) (by positivity))
  rw [←mul_assoc,←mul_pow,show (2:ℝ)*5=10 by norm_num] at ht
  exact_mod_cast ht

end Dn.Mahler
end
end

/-! Dn.FactorSelect -/
section
/-! Arithmetic factorization of a nonzero polynomial with a prescribed
vanishing order, and the conversion of a product height estimate into
the additive budget in §8. Every occurrence of a repeated factor receives
its own index. -/
noncomputable section
namespace Dn.FactorSelect
open Polynomial Sylvester Finset
local notation "R₂" => (ℤ[X])[X]

/-- Every irreducible occurrence carries a part of the prescribed order.
The orders sum to precisely the requested lower bound. -/
theorem decomposition {P : R₂} {x y : ℂ} {r : ℕ} (hp : P ≠ 0) (hu : ¬IsUnit P)
    (ho : Vanishes P x y r) :
    ∃ L : List (R₂ × ℕ), (L.map Prod.fst).prod = P ∧
      (∀ a ∈ L, Irreducible a.1 ∧ Vanishes a.1 x y a.2) ∧
      (L.map Prod.snd).sum = r ∧
      (L.map fun a => degreeCost a.1).sum = degreeCost P := by
  induction P using WfDvdMonoid.induction_on_irreducible generalizing r with
  | zero => exact (hp rfl).elim
  | unit u h => exact (hu h).elim
  | mul P F hp' hf ih =>
    by_cases h : IsUnit P
    · refine ⟨[(F*P,r)], by simp, ?_, by simp, by simp⟩
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨(irreducible_mul_isUnit h).mpr hf, ho⟩
    obtain ⟨i,j,heq,hi,hj⟩ := vanishes_mul ho
    obtain ⟨L, hL, hpr, hs, hd⟩ := ih hp' h hj
    refine ⟨(F,i)::L, by simp [hL], ?_, by simp [hs,heq], ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with h' | h'
      · subst a
        exact ⟨hf, hi⟩
      · exact hpr a h'
    · rw [List.map_cons, List.sum_cons, hd, degreeCost_mul hf.ne_zero hp']

theorem degree_bound (P : R₂) : Jet.Bound P (degreeCost P) (bheight P) :=
  ⟨Nat.le_add_right _ _, fun j => (inner_le P j).trans (Nat.le_add_left _ _), le_rfl⟩

private theorem unit_cost {P : R₂} (h : IsUnit P) : degreeCost P = 0 := by
  obtain ⟨p,hp,rfl⟩ := Polynomial.isUnit_iff.mp h
  obtain ⟨u,_,rfl⟩ := Polynomial.isUnit_iff.mp hp
  simp only [degreeCost, natDegree_C, flipVars, coe_eval₂RingHom, eval₂_C,
    coe_mapRingHom, map_C, zero_add]

theorem factor_list {P : R₂} {x y : ℂ} {r d h : ℕ}
    (hp : P ≠ 0) (hb : Jet.Bound P d h) (ho : Vanishes P x y r) (hr : 0 < r) :
    ∃ L : List (R₂ × ℕ), (L.map Prod.fst).prod = P ∧
      (∀ a ∈ L, Irreducible a.1 ∧ Vanishes a.1 x y a.2) ∧
      (L.map Prod.snd).sum = r ∧ (L.map fun a => degreeCost a.1).sum ≤ 2*d := by
  have hu : ¬IsUnit P := fun hu => (degreeCost_pos hp ho hr).ne' (unit_cost hu)
  obtain ⟨L,hl,hpr,hs,hd⟩ := decomposition hp hu ho
  exact ⟨L,hl,hpr,hs,hd.le.trans (degreeCost_le hb)⟩

theorem height_pos {P : R₂} (hp : P ≠ 0) : 0 < bheight P := by
  have h := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)
  apply lt_of_lt_of_le _ (leading_height_le P)
  rw [Size.l1_range _ P.leadingCoeff _ (Nat.lt_succ_self _), sum_range_succ,
    coeff_natDegree]
  exact Nat.add_pos_right _ (Int.natAbs_pos.mpr h)

private theorem list_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ i : Fin L.length, f (L.get i) := by
  rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

private theorem list_prod {α : Type*} (L : List α) (f : α → R₂) :
    (L.map f).prod = ∏ i : Fin L.length, f (L.get i) := by
  rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

/-- Round each base-B logarithm up with one extra unit. We charge the
rounding only on factors with positive assigned order. -/
def allowance (B : ℕ) (P : R₂) := (flipVars P).natDegree + (Nat.log B (bheight P) + 1)

theorem allowance_norm {B : ℕ} (hB : 2 ≤ B) (P : R₂) :
    bheight P ≤ B^(allowance B P) := by
  exact (Nat.lt_pow_succ_log_self hB _).le.trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))

theorem allowance_le {P : R₂} {x y : ℂ} {r : ℕ} (hp : P ≠ 0)
    (ho : Vanishes P x y r) (hr : 0 < r) (B : ℕ) :
    P.natDegree + allowance B P ≤ 2*degreeCost P + Nat.log B (bheight P) := by
  have := degreeCost_pos hp ho hr
  unfold degreeCost allowance at *
  omega

private def active (L : List (R₂ × ℕ)) : List (R₂ × ℕ) :=
  L.filter fun a => decide (0 < a.2)

private theorem active_sum (L : List (R₂ × ℕ)) :
    ((active L).map Prod.snd).sum = (L.map Prod.snd).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold active at *
    by_cases h : 0 < a.2
    · simp [h, ih]
    · have h' : a.2 = 0 := by omega
      simp [h', ih]

private theorem active_budget (L : List (R₂ × ℕ)) {x y : ℂ} (B : ℕ)
    (hf : ∀ a ∈ L, Irreducible a.1 ∧ Vanishes a.1 x y a.2) :
    ((active L).map fun a => a.1.natDegree + allowance B a.1).sum ≤
      2 * (L.map fun a => degreeCost a.1).sum +
      (L.map fun a => Nat.log B (bheight a.1)).sum := by
  induction L with
  | nil => simp [active]
  | cons a L ih =>
    have h := ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))
    obtain ⟨hp,ho⟩ := hf a (List.mem_cons_self ..)
    unfold active at h ⊢
    simp at h
    by_cases hr : 0 < a.2
    · have ha := allowance_le hp.ne_zero ho hr B
      simp [hr]
      omega
    · simp [hr]
      omega

/-- A product estimate for a complete irreducible factorization is the
only height input required by the selection argument. -/
def ProductBound (P : R₂) (d H : ℕ) : Prop :=
  ∀ {m : ℕ} (f : Fin m → R₂), (∀ i, Irreducible (f i)) →
    (∏ i, f i) = P → (∑ i, degreeCost (f i)) ≤ 2*d → (∏ i, bheight (f i)) ≤ H

theorem factors_of_product_bound {P : R₂} {x y : ℂ} {r d h B D k : ℕ}
    (hp : P ≠ 0) (hb : Jet.Bound P d h) (ho : Vanishes P x y r)
    (hB : 2 ≤ B) (hlim : 4*d + k < D*r)
    (hgt : ProductBound P d (B^k)) : Nonempty (Factors x y D B) := by
  have hr : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega, mul_zero] at hlim
    omega
  obtain ⟨L,hl,hpr,hs,hd⟩ := factor_list hp hb ho hr
  have hlog : (L.map fun a => Nat.log B (bheight a.1)).sum ≤ k := by
    rw [list_prod] at hl
    have hu := hd
    rw [list_sum] at hu
    have hif : ∀ i, Irreducible (L.get i).1 :=
      fun i => (hpr _ (L.get_mem i)).1
    have hg := hgt (fun i => (L.get i).1) hif hl hu
    rw [list_sum, ← Nat.pow_le_pow_iff_right (a := B) hB, ← prod_pow_eq_pow_sum]
    exact ((dnCompat% prod_le_prod' prod_le_prod) (fun i _ =>
      Nat.pow_log_le_self B (height_pos (hif i).ne_zero).ne')).trans hg
  have hk := active_budget L B hpr
  have hsum := (active_sum L).trans hs
  rw [list_sum] at hk hsum
  have hactive : ∀ i : Fin (active L).length,
      Irreducible ((active L).get i).1 ∧
      Vanishes ((active L).get i).1 x y ((active L).get i).2 :=
    fun i => hpr _ (List.mem_filter.mp ((active L).get_mem i)).1
  refine ⟨{
    m := (active L).length
    P := fun i => ((active L).get i).1
    t := fun i => allowance B ((active L).get i).1
    r := fun i => ((active L).get i).2
    prime := fun i => (hactive i).1
    ord := fun i => (hactive i).2
    inner := fun i j => (inner_le _ j).trans (Nat.le_add_right _ _)
    norm := fun _ => allowance_norm hB _
    budget := ?_ }⟩
  rw [hsum]
  omega

/-- In particular, exponential loss in the bidegree and an exponential
height in the order suffice for a fixed choice of D. -/
theorem factors {P : R₂} {x y : ℂ} {r d h B D A d₀ : ℕ}
    (hp : P ≠ 0) (hb : Jet.Bound P d h) (ho : Vanishes P x y r) (hr : 0 < r)
    (hB : 2 ≤ B) (hd : d ≤ d₀*r) (hh : h ≤ B^(d₀*r))
    (hD : (A+5)*d₀ < D) (hgt : ProductBound P d (2^(A*d)*h)) :
    Nonempty (Factors x y D B) := by
  apply factors_of_product_bound (k := A*d+d₀*r) hp hb ho hB
  · have := Nat.mul_lt_mul_of_pos_right hD hr
    rw [Nat.mul_assoc, Nat.add_mul] at this
    have := Nat.mul_le_mul_left A hd
    omega
  · intro m f hpr heq hdeg
    rw [pow_add]
    exact (hgt f hpr heq hdeg).trans (Nat.mul_le_mul (Nat.pow_le_pow_left hB _) hh)

/-- The bivariate height theorem supplies the product hypothesis
with a binary exponent of seven times the degree bound. -/
theorem product_bound {P : R₂} {d h : ℕ} (hb : Jet.Bound P d h) :
    ProductBound P d (2^(7*d)*h) := by
  intro m f _ heq hdeg
  have hp := Mahler.prod_bheight univ f
  rw [heq] at hp
  apply hp.trans
  apply Nat.mul_le_mul _ hb.size
  apply (Nat.pow_le_pow_right (by decide : 0 < 10) hdeg).trans
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem factors_of_order {P : R₂} {x y : ℂ} {r d h B D d₀ : ℕ}
    (hp : P ≠ 0) (hb : Jet.Bound P d h) (ho : Vanishes P x y r) (hr : 0 < r)
    (hB : 2 ≤ B) (hd : d ≤ d₀*r) (hh : h ≤ B^(d₀*r)) (hD : 12*d₀ < D) :
    Nonempty (Factors x y D B) :=
  factors (A := 7) hp hb ho hr hB hd hh hD (product_bound hb)

end Dn.FactorSelect
end
end

/-! Dn.DivisorBound -/
section
/-! Dividing out a common factor costs at most an exponential in the
bidegree, independently of the size and multiplicity of that factor. -/
noncomputable section
namespace Dn.FactorSelect
open Polynomial Sylvester Jet
local notation "R₂" => (ℤ[X])[X]

theorem flip_bound {P : R₂} {k l : ℕ} (h : Bound P k l) :
    (flipVars P).natDegree ≤ k := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  ext j
  rw [coeff_flipVars, coeff_eq_zero_of_natDegree_lt ((h.inner j).trans_lt hi), coeff_zero]

theorem divisor_bound {P Q : R₂} {k l : ℕ} (hp : P ≠ 0)
    (h : Bound (P*Q) k l) : Bound Q k (2^(8*k)*l) := by
  by_cases hq : Q = 0
  · subst Q
    exact ⟨by simp,fun _ => by simp,by simp [Size.l1]⟩
  have hn := mul_ne_zero hp hq
  have hd := flip_bound h
  rw [_root_.map_mul, natDegree_mul (flip_ne hp) (flip_ne hq)] at hd
  refine ⟨(natDegree_le_of_dvd (dvd_mul_left _ _) hn).trans h.outer,
    fun j => (inner_le _ _).trans (by omega),?_⟩
  have hv := Mahler.prod_bheight Finset.univ (fun i : Fin 2 => if i=0 then P else Q)
  simp only [Fin.prod_univ_two,Fin.sum_univ_two,(dnCompat% if_true ite_true),
    one_ne_zero,(dnCompat% if_false ite_false)] at hv
  have hd' := degreeCost_le h
  rw [degreeCost_mul hp hq] at hd'
  have hu : 10^(degreeCost P+degreeCost Q) ≤ 2^(8*k) := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 10) hd').trans
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.le_mul_of_pos_left _ (height_pos hp)).trans
    (hv.trans (Nat.mul_le_mul hu h.size))

end Dn.FactorSelect
end
end

end

section

/-! Dn.EulerJet -/
section
/-! The two logarithmic derivatives at the actual center. -/
noncomputable section
namespace Dn.Euler
open Polynomial Jet Sylvester
local notation "R₂" => (ℤ[X])[X]
local notation "S₂" => (ℂ[X])[X]

def tr (x y : ℂ) : R₂ →+* S₂ :=
  (compRingHom (X+C (C y))).comp
    (mapRingHom ((compRingHom (X+C x)).comp (mapRingHom (Int.castRingHom ℂ))))

theorem tr_eq (x y : ℂ) (P : R₂) : tr x y P = translate (Int.castRingHom ℂ) x y P := rfl

def px (P : S₂) : S₂ := P.sum fun i a => monomial i a.derivative

theorem px_add (P Q : S₂) : px (P+Q) = px P + px Q := by
  unfold px
  apply sum_add_index <;> simp

theorem px_monomial (a : ℂ[X]) (n : ℕ) :
    px (monomial n a) = monomial n a.derivative := by
  unfold px
  rw [sum_monomial_index]
  simp

theorem px_mul (P Q : S₂) : px (P*Q) = px P*Q + P*px Q := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul,px_add,hp,hq,px_add]
    ring
  | monomial i p =>
    induction Q using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [mul_add,px_add,hf,hg,px_add]
      ring
    | monomial j q =>
      rw [monomial_mul_monomial,px_monomial,px_monomial,px_monomial,
        monomial_mul_monomial,monomial_mul_monomial,derivative_mul,map_add]

theorem px_C (a : ℂ[X]) : px (C a) = C a.derivative := by
  change px (monomial 0 a) = _
  rw [px_monomial,monomial_zero_left]

theorem px_X : px X = 0 := by
  rw [← monomial_one_one_eq_X, px_monomial, derivative_one, map_zero]

theorem px_pow {P : S₂} (h : px P = 0) (n : ℕ) : px (P^n) = 0 := by
  induction n with
  | zero => rw [pow_zero,← C_1,px_C,derivative_one,map_zero]
  | succ n ih => rw [pow_succ,px_mul,h,ih,zero_mul,mul_zero,add_zero]

theorem px_coeff (P : S₂) (i : ℕ) : (px P).coeff i = (P.coeff i).derivative := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [px_add,coeff_add,coeff_add,hp,hq,derivative_add]
  | monomial n a =>
    rw [px_monomial,(dnCompat% coeff_monomial coeff_monomial_apply),(dnCompat% coeff_monomial coeff_monomial_apply)]
    split <;> simp

theorem px_order {P : S₂} {r : ℕ} (h : HasOrder X r P) :
    HasOrder X (r-1) (px P) := by
  intro i
  rw [px_coeff,show r-1-i=r-i-1 by omega]
  obtain ⟨Q,hq⟩ := h i
  rw [hq,derivative_mul,derivative_X_pow]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le _ _)) _)

theorem tr_x (x y : ℂ) : tr x y (C X) = C (X+C x) := by simp [tr]
theorem tr_y (x y : ℂ) : tr x y X = X+C (C y) := by simp [tr]

theorem tr_dx (x y : ℂ) (P : R₂) : tr x y (dx P) = px (tr x y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [dx_add,map_add,hp,hq,map_add,px_add]
  | monomial n a =>
    rw [dx_monomial,← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,
      map_mul,map_pow,map_mul,map_pow,tr_y,px_mul,
      px_pow (by rw [px_add,px_X,px_C,derivative_C,map_zero,add_zero])]
    simp [tr,px_C,derivative_comp,derivative_map]

end Dn.Euler
end
end

/-! Dn.EulerRows -/
section
/-! Iterated logarithmic differentiation supplies all rows at the center. -/
noncomputable section
namespace Dn.Euler
open Polynomial Jet Sylvester Matrix
local notation "R₂" => (ℤ[X])[X]
local notation "S₂" => (ℂ[X])[X]
variable (H : ℕ) (x y : ℂ)

def op : S₂ →+ S₂ where
  toFun P := C (X+C x) * px P + (H:S₂)*(X+C (C y))*P.derivative
  map_zero' := by simp [px]
  map_add' P Q := by rw [px_add,derivative_add]; ring

theorem op_mul (P Q : S₂) :
    op H x y (P*Q) = op H x y P * Q + P * op H x y Q := by
  simp only [op,AddMonoidHom.coe_mk,ZeroHom.coe_mk,px_mul,derivative_mul]
  ring

theorem op_order {P : S₂} {r : ℕ} (h : HasOrder X r P) :
    HasOrder X (r-1) (op H x y P) :=
  ((px_order h).mul_left _).add (h.deriv.mul_left _)

theorem op_const (e : ℂ) : op H x y (C (C e)) = 0 := by simp [op,px_C]

theorem op_pow {P : S₂} {a : S₂} (h : op H x y P = a*P) (k : ℕ) :
    op H x y (P^k) = k*a*P^k := by
  induction k with
  | zero =>
    have hh := op_mul H x y 1 1
    simp only [one_mul,mul_one] at hh
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact add_left_cancel ((add_zero _).trans hh).symm
  | succ k ih =>
    rw [pow_succ,op_mul,ih,h,Nat.cast_succ]; ring

def weight (a b : ℕ) (e : ℂ) : S₂ := C (C e) * (C (X+C x))^a * (X+C (C y))^b

theorem op_weight (a b : ℕ) (e : ℂ) :
    op H x y (weight x y a b e) = ((a+H*b:ℕ):S₂)*weight x y a b e := by
  have hx : op H x y (C (X+C x)) = 1 * C (X+C x) := by simp [op,px_C,px_add]
  have hy : op H x y (X+C (C y)) = (H:S₂) * (X+C (C y)) := by simp [op,px_C,px_add,px_X]
  unfold weight
  rw [op_mul,op_mul,op_const,op_pow _ _ _ hx,op_pow _ _ _ hy,Nat.cast_add,Nat.cast_mul]
  ring

theorem op_step (a b : ℕ) (e : ℂ) (P : R₂) :
    op H x y (weight x y a b e * tr x y P) =
      weight x y a b e * tr x y (step H a b P) := by
  have hd : tr x y P.derivative = (tr x y P).derivative := translate_derivative _ _ _ _
  rw [op_mul,op_weight]
  simp only [step,map_add,map_mul,map_natCast,tr_x,tr_y,tr_dx,hd,op,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  ring

def weights (s : Columns) (i : Fin s.N) := weight x y (s.a i) (s.b i) (s.e i)

theorem rows_order (s : Columns) {r : ℕ} (ho : HasOrder X r (s.value x y)) (n : ℕ) :
    HasOrder X (r-n) (∑ j, weights x y s j * tr x y
      ((step H (s.a j) (s.b j))^[n] (s.L j))) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.sub_zero,weights,weight,tr_eq,mul_assoc]
    simpa only [Columns.value,translatedSum,mul_assoc] using ho
  | succ n ih =>
    have h := op_order H x y ih
    rw [map_sum,Nat.sub_sub] at h
    simp only [weights,op_step] at h
    simpa only [Function.iterate_succ_apply',weights] using h

end Dn.Euler
end
end

/-! Dn.Euler -/
section
/-! Nonvanishing of the Euler determinant. Extract the leading coefficient
in each variable in turn. The two coefficient extractions give a matrix
of powers with distinct bases, with nonzero column factors. -/
noncomputable section
namespace Dn.Euler
open Polynomial Jet Finset
local notation "R₂" => (ℤ[X])[X]

private theorem prod_coeff {R : Type*} [CommRing R] {N : ℕ}
    (f : Fin N → R[X]) (d : Fin N → ℕ) (h : ∀ i, (f i).natDegree ≤ d i)
    (S : Finset (Fin N)) :
    (∏ i ∈ S, f i).coeff (∑ i ∈ S, d i) = ∏ i ∈ S, (f i).coeff (d i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha, prod_insert ha,
      (dnCompat% coeff_mul_of_natDegree_le coeff_mul_add_eq_of_natDegree_le) (h a) ((natDegree_prod_le S f).trans
        (Finset.sum_le_sum fun i _ => h i)), ih]

private theorem det_coeff {R : Type*} [CommRing R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R[X]) (d : Fin N → ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ d j) :
    M.det.coeff (∑ j, d j) = (Matrix.of fun i j => (M i j).coeff (d j)).det := by
  rw [Matrix.det_apply, Matrix.det_apply, (dnCompat% finset_sum_coeff finsetSum_coeff)]
  refine sum_congr rfl fun σ _ => ?_
  rw [(dnCompat% coeff_smul AddMonoidAlgebra.coeff_smul_apply), prod_coeff (fun j => M (σ j) j) d (fun j => h (σ j) j)]
  rfl

private theorem powers_zero {n : ℕ} (u v : Fin n → ℤ)
    (h : ∀ i : Fin n, ∑ j, u j ^ i.val * v j = 0)
    (S : Finset (Fin n)) (k : ℕ) (hk : k + S.card < n) :
    ∑ j, u j ^ k * v j * ∏ a ∈ S, (u j - u a) = 0 := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    simp only [card_empty, add_zero] at hk
    simpa using h ⟨k, hk⟩
  | @insert i S hi ih =>
    rw [(dnCompat% card_insert_of_not_mem card_insert_of_notMem) hi] at hk
    calc
      _ = ∑ j, ((u j ^ (k+1) * v j * ∏ a ∈ S, (u j - u a)) -
          u i * (u j ^ k * v j * ∏ a ∈ S, (u j - u a))) := by
        refine sum_congr rfl fun j _ => ?_
        rw [prod_insert hi, pow_succ]
        ring
      _ = 0 := by
        rw [sum_sub_distrib, ← mul_sum, ih (k+1) (by omega), ih k (by omega)]
        ring

private theorem powers_det {n : ℕ} (u α : Fin n → ℤ)
    (hu : Function.Injective u) (hα : ∀ j, α j ≠ 0) :
    (Matrix.of fun (i j : Fin n) => u j ^ i.val * α j).det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have h : ∀ i : Fin n, ∑ j, u j ^ i.val * (α j * v j) = 0 := by
    intro i
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc,
      Pi.zero_apply] using congrFun hz i
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, v i = 0 from fun e => hv (funext e))
  have hs := powers_zero u (fun j => α j * v j) h (univ.erase i) 0 (by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have := i.isLt
    omega)
  rw [sum_eq_single i] at hs
  · have hp : ∏ a ∈ univ.erase i, (u i - u a) ≠ 0 := by
      exact prod_ne_zero_iff.mpr fun a ha =>
        sub_ne_zero.mpr fun he => (mem_erase.mp ha).1 (hu he.symm)
    rw [pow_zero, one_mul] at hs
    exact (mul_ne_zero (mul_ne_zero (hα i) hi) hp) hs
  · intro j _ hj
    rw [prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩) (sub_self (u j)), mul_zero]
  · simp

private theorem euler_coeff {A : Type*} [CommRing A] (P : A[X]) (k : ℕ) :
    (X * P.derivative).coeff k = P.coeff k * k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

theorem step_coeff (H a b : ℕ) (P : R₂) (p q : ℕ) :
    ((step H a b P).coeff q).coeff p =
      (↑(a+p+H*(b+q) : ℕ) : ℤ) * (P.coeff q).coeff p := by
  simp only [step, mul_assoc, coeff_add, coeff_natCast_mul, euler_coeff, coeff_C_mul,
    Bound.coeff_dx, coeff_mul_natCast]
  push_cast
  ring

theorem iterate_coeff (H a b : ℕ) (P : R₂) (p q i : ℕ) :
    (((step H a b)^[i] P).coeff q).coeff p =
      (↑(a+p+H*(b+q) : ℕ) : ℤ)^i * (P.coeff q).coeff p := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', step_coeff, ih, pow_succ', mul_assoc]

private theorem decode {H a b c d : ℕ} (ha : a < H) (hc : c < H)
    (h : a + H*b = c + H*d) : a = c ∧ b = d := by
  have he := congrArg (· % H) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at he
  exact ⟨he,Nat.eq_of_mul_eq_mul_left (show 0 < H by omega) (by omega)⟩

theorem det_ne_zero (s : Columns) {A k h : ℕ} (hL : ∀ j, Bound (s.L j) k h)
    (hne : ∀ j, s.L j ≠ 0) (ha : ∀ j, s.a j ≤ A) (_hb : ∀ j, s.b j ≤ A)
    (hsep : ∀ i j, i ≠ j → 2*(k:ℤ) < |(s.a i:ℤ)-s.a j|+|(s.b i:ℤ)-s.b j|) :
    (matrix s (A+k+1)).det ≠ 0 := by
  let H := A+k+1
  let d := fun j => (s.L j).natDegree
  let e := fun j => ((s.L j).coeff (d j)).natDegree
  let α := fun j => ((s.L j).coeff (d j)).coeff (e j)
  let u := fun j => (↑(s.a j + e j + H*(s.b j + d j) : ℕ) : ℤ)
  have hα : ∀ j, α j ≠ 0 := by
    intro j
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (hne j))
  have hu : Function.Injective u := by
    intro i j heq
    have hl : ∀ p, s.a p + e p < H := by
      intro p
      exact Nat.lt_succ_of_le (Nat.add_le_add (ha p) ((hL p).inner (d p)))
    have hd : ∀ p, d p ≤ k := fun p => (hL p).outer
    have he : ∀ p, e p ≤ k := fun p => (hL p).inner (d p)
    obtain ⟨h₁,h₂⟩ := decode (hl i) (hl j) (Int.ofNat_inj.mp heq)
    by_contra hij
    have h₃ : |(s.a i:ℤ)-s.a j| ≤ k := abs_le.mpr (by
      have := he i
      have := he j
      omega)
    have h₄ : |(s.b i:ℤ)-s.b j| ≤ k := abs_le.mpr (by
      have := hd i
      have := hd j
      omega)
    have := hsep i j hij
    omega
  let M := matrix s H
  have hM : ∀ i j, (M i j).natDegree ≤ d j := by
    intro i j
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro q hq
    ext p
    simp only [M, matrix, Matrix.of_apply, iterate_coeff,
      coeff_eq_zero_of_natDegree_lt (show (s.L j).natDegree < q from hq), coeff_zero, mul_zero]
  let M' := Matrix.of fun i j => (M i j).coeff (d j)
  have hM' : ∀ i j, (M' i j).natDegree ≤ e j := by
    intro i j
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro p hp
    simp only [M', M, matrix, Matrix.of_apply, iterate_coeff,
      coeff_eq_zero_of_natDegree_lt (show ((s.L j).coeff (d j)).natDegree < p from hp), mul_zero]
  have hM'' : (Matrix.of fun i j => (M' i j).coeff (e j)) =
      (Matrix.of fun i j : Fin s.N => u j ^ i.val * α j) := by
    ext i j
    exact iterate_coeff H (s.a j) (s.b j) (s.L j) (e j) (d j) i.val
  change M.det ≠ 0
  intro hz
  apply powers_det u α hu hα
  rw [← hM'', ← det_coeff M' e hM']
  change (Matrix.of fun i j => (M i j).coeff (d j)).det.coeff _ = _
  rw [← det_coeff M d hM, hz, coeff_zero, coeff_zero]

end Dn.Euler
end
end

/-! Dn.EulerDet -/
section
/-! A nonzero integer determinant having high total order at the point. -/
noncomputable section
namespace Dn.Euler
open Polynomial Jet Sylvester Matrix FactorSelect
local notation "R₂" => (ℤ[X])[X]
local notation "S₂" => (ℂ[X])[X]

theorem cancel_weight {r : ℕ} {P : S₂} {x y e : ℂ} {a b : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (he : e ≠ 0)
    (h : HasOrder X r (P * weight x y a b e)) : HasOrder X r P := by
  apply hasOrder_ray.mpr
  have hh := hasOrder_ray.mp h
  rw [mul_comp] at hh
  have hp : Prime (C (X : ℂ[X])) := prime_C_iff.mpr prime_X
  refine hp.pow_dvd_of_dvd_mul_right _ ?_ hh
  intro hd
  have hh' := _root_.map_dvd ((evalRingHom (0 : ℂ)).comp (evalRingHom (0 : ℂ[X]))) hd
  simp only [RingHom.coe_comp,Function.comp_apply,coe_evalRingHom,eval_C,eval_X,
    zero_dvd_iff,eval_comp,weight,eval_mul,eval_pow,eval_add,mul_zero,
    zero_add] at hh'
  exact mul_ne_zero (mul_ne_zero he (pow_ne_zero _ hx)) (pow_ne_zero _ hy) hh'

theorem det_vanishes (s : Columns) (H : ℕ) {x y : ℂ} {q r : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (ho : HasOrder X q (s.value x y))
    (hr : r+s.N ≤ q+1) (j : Fin s.N) (hj : s.e j ≠ 0) :
    Vanishes (matrix s H).det x y r := by
  let M := (tr x y).mapMatrix (matrix s H)
  have hh : ∀ i, HasOrder X r ((M *ᵥ weights x y s) i) := by
    intro i
    have hu := (rows_order H x y s ho i.val).weaken (show r ≤ q-i.val by omega)
    change HasOrder X r (∑ j, tr x y ((step H (s.a j) (s.b j))^[i.val] (s.L j)) *
      weights x y s j)
    simpa only [mul_comm] using hu
  have hd : HasOrder X r ((M.adjugate *ᵥ (M *ᵥ weights x y s)) j) := by
    intro i
    change X^(r-i) ∣ (∑ z, M.adjugate j z * (M *ᵥ weights x y s) z).coeff i
    rw [(dnCompat% finset_sum_coeff finsetSum_coeff)]
    exact Finset.dvd_sum (fun z _ => ((hh z).mul_left _) i)
  rw [mulVec_mulVec,adjugate_mul,(dnCompat% Matrix.smul_mulVec_assoc Matrix.smul_mulVec),Matrix.one_mulVec] at hd
  have ht : tr x y (matrix s H).det = M.det := RingHom.map_det _ _
  apply hasOrder_iff_coeff.mp
  rw [← tr_eq,ht]
  exact cancel_weight hx hy hj hd

end Dn.Euler
end
end

/-! Dn.EulerSize -/
section
/-! Bidegrees and coefficient sums of the Euler determinant. -/
noncomputable section
namespace Dn.Euler
open Jet Polynomial
local notation "R₂" => (ℤ[X])[X]

theorem step_bound {a b k l : ℕ} (H : ℕ) {P : R₂} (hP : Bound P k l) :
    Bound (step H a b P) (k+1) ((k+H*k+(a+H*b))*l) :=
  (((Bound.x.mul hP.pdx).add (((Bound.nat H).mul Bound.y).mul hP.dy)).add
    ((Bound.nat (a+H*b)).mul hP)).mono (by omega) (by apply le_of_eq; ring)

theorem iterate_bound {a b A k l N i : ℕ} (H : ℕ) {P : R₂} (hP : Bound P k l)
    (hab : a+b ≤ A) (hi : i ≤ N) :
    Bound ((step H a b)^[i] P) (k+i) (eulerCost H A k N ^ i * l) := by
  induction i with
  | zero => simpa using hP
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    apply (step_bound H (ih (by omega))).mono (by omega)
    apply Nat.mul_le_mul_right
    calc
      _ ≤ (H+1)*(a+b+k+i) := by
        rw [show (H+1)*(a+b+k+i) = (k+i+H*(k+i)+(a+H*b)) + (H*a+b) by ring]
        omega
      _ ≤ eulerCost H A k N := Nat.le_succ_of_le (Nat.mul_le_mul_left _ (by omega))

theorem matrix_bound (s : Columns) {H A k l : ℕ}
    (hL : ∀ j, Bound (s.L j) k l) (ha : ∀ j, s.a j + s.b j ≤ A) :
    Bound (matrix s H).det (s.N*(k+s.N)) ((s.N*(eulerCost H A k s.N ^ s.N * l))^s.N) := by
  apply Bound.determinant
  intro i j
  have hi := i.isLt.le
  exact (iterate_bound H (hL j) (ha j) hi).mono (by omega)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold eulerCost; omega) hi))

end Dn.Euler
end
end

end

section

/-! Dn.Strip -/
section
/-! Removing a common component after it has been selected. A smooth
factor costs at most one unit of total order per copy, regardless of
the other factors of the coefficient polynomials. -/
noncomputable section
namespace Dn.Curve
open Polynomial Sylvester Jet FactorSelect Euler
local notation "R₂" => (ℤ[X])[X]
local notation "S₂" => (ℂ[X])[X]

theorem remove_one {F : R₂} {x y : ℂ} {P : S₂} {r : ℕ}
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    (ho : HasOrder X (r+1) (tr x y F * P)) : HasOrder X r P := by
  have hn : ¬ HasOrder X 2 (tr x y F) := by
    intro hh
    apply hs
    have hu : Vanishes F.derivative x y 1 := by
      apply hasOrder_iff_coeff.mp
      rw [translate_derivative]
      exact hh.deriv
    exact hu.at_center (by decide)
  have hd := hasOrder_ray.mp ho
  rw [mul_comp] at hd
  apply hasOrder_ray.mpr
  have hp : Prime (C (X : ℂ[X])) := prime_C_iff.mpr prime_X
  by_cases hv : C X ∣ (tr x y F).comp (C X * X)
  · obtain ⟨Q,hq⟩ := hv
    have hn' : ¬ C X ∣ Q := by
      intro hq'
      apply hn
      rw [hasOrder_ray,hq,pow_two]
      exact mul_dvd_mul_left _ hq'
    rw [pow_succ',hq,mul_assoc,mul_dvd_mul_iff_left hp.ne_zero] at hd
    exact hp.pow_dvd_of_dvd_mul_left _ hn' hd
  · exact (pow_dvd_pow _ (Nat.le_succ r)).trans (hp.pow_dvd_of_dvd_mul_left _ hv hd)

theorem remove_power {F : R₂} {x y : ℂ} {P : S₂} {r t : ℕ}
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    (ho : HasOrder X (r+t) (tr x y F^t * P)) : HasOrder X r P := by
  induction t with
  | zero => simpa using ho
  | succ t ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc] at ho
    exact ih (remove_one hs ho)

theorem remove_common (s : Columns) {F : R₂} {x y : ℂ} {q r k : ℕ}
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    (ho : HasOrder X q (s.value x y)) (hr : r+k ≤ q)
    (hl : ∀ j, (s.L j).natDegree ≤ k) (hne : ∃ j, s.L j ≠ 0) :
    ∃ (L : Fin s.N → R₂) (t : ℕ), (∀ j, s.L j = F^t * L j) ∧
      (∃ j, ¬ F ∣ L j) ∧ HasOrder X r (translatedSum x y L s.a s.b s.e) := by
  classical
  have hd : 0 < F.natDegree := by
    by_contra! h
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    apply hs
    rw [he,derivative_C,map_zero,eval_zero]
  let g (i : ℕ) := ∀ j, F^i ∣ s.L j
  let t := Nat.findGreatest g k
  have ht : g t := Nat.findGreatest_spec (Nat.zero_le k) (show g 0 by simp [g])
  have ht' : t ≤ k := Nat.findGreatest_le _
  choose L hL using ht
  refine ⟨L,t,hL,?_,?_⟩
  · by_contra! ha
    have hn : g (t+1) := by
      intro j
      rw [pow_succ,hL]
      exact mul_dvd_mul_left _ (ha j)
    obtain ⟨j,hj⟩ := hne
    have hb := natDegree_le_of_dvd (hn j) hj
    rw [natDegree_pow] at hb
    have hu : t+1 ≤ k :=
      (Nat.le_mul_of_pos_right _ hd).trans (hb.trans (hl j))
    exact (Nat.not_succ_le_self t) (Nat.le_findGreatest hu hn)
  · have he : s.value x y = tr x y F^t * translatedSum x y L s.a s.b s.e := by
      unfold Columns.value translatedSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hL, ← tr_eq, ← tr_eq, map_mul, map_pow]
      ring
    rw [he] at ho
    exact remove_power hs (ho.weaken (show r+t ≤ q by omega))

end Dn.Curve
end
end

/-! Dn.Partition -/
section
/-! Discarding selected columns while retaining the indexing and coefficients
of every surviving column. -/
noncomputable section
namespace Dn.Columns
open Polynomial Jet Sylvester
local notation "R₂" => (ℤ[X])[X]

/-- Partition according to a predicate on the complete column data.
The predicate is true on the discarded columns. -/
theorem partition_by (s : Columns) (p : R₂ → ℕ → ℕ → ℂ → Prop)
    (hj : ∃ j, ¬ p (s.L j) (s.a j) (s.b j) (s.e j)) :
    ∃ t z : Columns, t.N ≤ s.N ∧ (∀ x y, s.value x y = t.value x y + z.value x y) ∧
      (∀ i, p (z.L i) (z.a i) (z.b i) (z.e i)) ∧
      (∀ i, ¬ p (t.L i) (t.a i) (t.b i) (t.e i)) ∧
      (∃ _i : Fin t.N, True) ∧ ∃ f : Fin t.N → Fin s.N, Function.Injective f ∧
      (∀ i, t.L i = s.L (f i)) ∧ (∀ i, t.a i = s.a (f i)) ∧
      (∀ i, t.b i = s.b (f i)) ∧ (∀ i, t.e i = s.e (f i)) := by
  classical
  let q := fun i => ¬ p (s.L i) (s.a i) (s.b i) (s.e i)
  let g := (Fintype.equivFin {i // q i}).symm
  let h := (Fintype.equivFin {i // ¬ q i}).symm
  let f := fun i => (g i).val
  let u := fun i => (h i).val
  let t : Columns := ⟨_, s.L ∘ f, s.a ∘ f, s.b ∘ f, s.e ∘ f⟩
  let z : Columns := ⟨_, s.L ∘ u, s.a ∘ u, s.b ∘ u, s.e ∘ u⟩
  have hf : Function.Injective f := fun _ _ he => g.injective (Subtype.ext he)
  obtain ⟨j,hj⟩ := hj
  refine ⟨t,z,?_,?_,fun i => not_not.mp (h i).property,fun i => (g i).property,
    ⟨g.symm ⟨j,hj⟩,trivial⟩,f,hf,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · have hh : Fintype.card (Fin t.N) ≤ Fintype.card (Fin s.N) :=
      Fintype.card_le_of_injective f hf
    simpa using hh
  · intro x y
    unfold value translatedSum
    rw [← (Equiv.sumCompl q).sum_comp, Fintype.sum_sum_type, ← g.sum_comp, ← h.sum_comp]
    rfl

theorem partition (s : Columns) (F : R₂) (hj : ∃ j, ¬ F ∣ s.L j) :
    ∃ t z : Columns, t.N ≤ s.N ∧ (∀ x y, s.value x y = t.value x y + z.value x y) ∧
      (∀ i, F ∣ z.L i) ∧ (∀ i, ¬ F ∣ t.L i) ∧
      (∃ _i : Fin t.N, True) ∧ ∃ f : Fin t.N → Fin s.N, Function.Injective f ∧
      (∀ i, t.L i = s.L (f i)) ∧ (∀ i, t.a i = s.a (f i)) ∧
      (∀ i, t.b i = s.b (f i)) ∧ (∀ i, t.e i = s.e (f i)) :=
  s.partition_by (fun L _ _ _ => F ∣ L) hj

end Dn.Columns
end
end

/-! Dn.DirectMultiplicity -/
section
/-! Quantitative multiplicity at the complex point. The small curve,
its function field, and the restriction to active columns are constructed
here. The coefficient polynomials need not be relatively prime. -/
noncomputable section
namespace Dn.Curve
open Polynomial Sylvester Jet FactorSelect
local notation "R₂" => (ℤ[X])[X]

structure Sparse (s : Columns) (N k A l L : ℕ) : Prop where
  num : s.N ≤ N
  active : ∃ j, s.L j ≠ 0
  scalar : ∀ j, s.e j ≠ 0
  bound : ∀ j, Bound (s.L j) k l
  powers : ∀ j, s.a j + s.b j ≤ A
  gap : ∀ i j, i ≠ j → (↑(L*k:ℕ):ℤ) <
    |(s.a i:ℤ)-s.a j| + |(s.b i:ℤ)-s.b j|

variable {s : Columns} {N k A l L B D : ℕ}

theorem extract_curve (hb : Budget N k A l L B D)
    (ht : Sparse s N k A l L) (hl : ∀ j, s.L j ≠ 0)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (ho : HasOrder X (4*k) (s.value x y)) : Nonempty (Factors x y D B) := by
  obtain ⟨j,_⟩ := ht.active
  have hn := ht.num
  have hk := hb.size
  have hN : s.N ≤ k := by nlinarith
  have hne := Euler.det_ne_zero s (A:=A) ht.bound hl
    (fun i => (Nat.le_add_right _ _).trans (ht.powers i))
    (fun i => (Nat.le_add_left _ _).trans (ht.powers i))
    (by
      intro i j h
      apply lt_of_le_of_lt _ (ht.gap i j h)
      exact_mod_cast Nat.mul_le_mul_right k hb.wide.le)
  have hv := Euler.det_vanishes s (A+k+1) hx hy ho (r:=k) (by omega) j (ht.scalar j)
  exact factors_of_order hne (Euler.matrix_bound s ht.bound ht.powers) hv hb.scale hb.positive
    (d₀:=N+1) (by nlinarith) (hb.height _ hn) (by have := hb.degree; omega)

theorem sparse_restriction (hb : Budget N k A l L B D)
    (ht : Sparse s N k A l L)
    {x y : ℂ} {F : R₂} (hp : F ≠ 0)
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    (ho : HasOrder X (4*k) (s.value x y)) :
    ∃ t z : Columns, t.N ≤ N ∧ (∀ j, F ∣ z.L j) ∧ (∀ j, ¬ F ∣ t.L j) ∧
      (∃ j, t.e j ≠ 0) ∧ (∀ j, Bound (t.L j) k (2^(8*k)*l)) ∧
      (∀ j, t.a j + t.b j ≤ A) ∧ Spaced t D k ∧
      HasOrder X (3*k) (t.value x y + z.value x y) := by
  obtain ⟨M,u,he,hj,hu⟩ := remove_common s hs ho (r:=3*k) (k:=k) (by omega)
    (fun j => (ht.bound j).outer) ht.active
  let v : Columns := ⟨s.N,M,s.a,s.b,s.e⟩
  obtain ⟨t,z,hm,heq,hz,hl,⟨j,_⟩,f,hf,hL,ha,hb',hc⟩ := v.partition F hj
  have hN := hm.trans ht.num
  refine ⟨t,z,hN,hz,hl,⟨j,by rw [hc]; exact ht.scalar _⟩,?_,?_,?_,?_⟩
  · intro i
    rw [hL]
    change Bound (M (f i)) _ _
    apply divisor_bound (pow_ne_zero u hp)
    rw [← he]
    exact ht.bound _
  · intro i
    rw [ha,hb']
    exact ht.powers _
  · intro i j hij
    rw [ha,hb',ha,hb']
    exact lt_of_le_of_lt (Int.ofNat_le.mpr (hb.gap _ hN)) (ht.gap _ _ (hf.ne hij))
  · rw [← heq]
    exact hu

end Dn.Curve
end
end

/-! Dn.Exclusion -/
section
/-! No separated monomial sum of bounded complexity can have total
order 4k at a sufficiently large pair of complex centers. -/
noncomputable section
namespace Dn.Curve
open Polynomial Sylvester Jet FactorSelect
variable {s : Columns} {N k A l L B D : ℕ}

theorem sparse_order {x y : ℂ}
    (hInv : ∀ F : (ℤ[X])[X], (graphHom (C y) F).eval x = 0 →
      (graphHom (C y⁻¹) F).eval x = 0)
    (hb : Budget N k A l L B D)
    (hxy : (B : ℝ)^(32*D^2) < min ‖x‖ ‖y‖-1)
    (ht : Sparse s N k A l L) (hl : ∀ j, s.L j ≠ 0) :
    ¬ HasOrder X (4*k) (s.value x y) := by
  intro ho
  have hD := hb.degree
  have hB := hb.positive
  have hh : (B:ℝ)^D ≤ (B:ℝ)^(32*D^2) := by
    apply pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ B by omega))
    nlinarith
  have hp : (1:ℝ) ≤ (B:ℝ)^D := one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))
  have h₁ := min_le_left ‖x‖ ‖y‖
  have h₂ := min_le_right ‖x‖ ‖y‖
  have hx : (B:ℝ)^(32*D^2) < ‖x‖-1 := by linarith
  have hu : 1 < ‖x‖ := by linarith
  have hw : 1 < ‖y‖ := by linarith
  have hy := norm_pos_iff.mp (zero_lt_one.trans hw)
  obtain ⟨f⟩ := extract_curve hb ht hl (norm_pos_iff.mp (zero_lt_one.trans hu)) hy ho
  obtain ⟨i,_hi,htdeg,hpos,hd,hh',hz,hs⟩ :=
    select_smooth f.P f.t f.r (show 1 ≤ D by omega) (by exact_mod_cast hB : (2:ℝ) ≤ B)
      hx f.prime f.ord (fun i => by exact_mod_cast f.norm i) f.budget
  have hb' : Bound (f.P i) D (B^D) :=
    ⟨hd,fun j => (f.inner i j).trans htdeg, by exact_mod_cast hh'⟩
  have hsmall : (bheight (f.P i):ℝ) < min ‖x‖ ‖y‖ := by linarith
  obtain ⟨t,z,hN,hz',hl',⟨j,hj⟩,htb,hta,hg,ho'⟩ :=
    sparse_restriction hb ht (f.prime i).ne_zero hs ho
  have hnd := nondivides_of_gap (f.prime i) hb' htb hta hg hl' hInv hu hw hsmall hz hs
  have hl₀ := hb.coeff
  have hsize := hb.size
  have hnk : N ≤ k := by nlinarith
  have hmin := finite_height t z (f.prime i) hpos hu hy hz hs ho' hz' j hj
    (show k + t.N ≤ 3*k+1 by omega) hb' htb hta (one_le_pow₀ (by omega)) (Nat.mul_pos (by positivity) hl₀) hnd
  have he := hb.small _ hN
  have he' : (expense t.N D (B^D) k (2^(8*k)*l) A : ℝ) < ((B:ℝ)^(32*D^2))^k :=
    by exact_mod_cast he
  exact not_le_of_gt he' ((pow_le_pow_left₀ (by positivity) hx.le k).trans hmin)

end Dn.Curve
end
end

/-! Dn.Grid -/
section
/-! Spacing in the rectangular family of exponent pairs. -/
noncomputable section
namespace Dn.Box
open Polynomial Sylvester Jet Euler

lemma stride {u v i b : ℕ} (h : b < i) (hne : u ≠ v) :
    (b:ℤ) < |((2*i*u:ℕ):ℤ)-((2*i*v:ℕ):ℤ)| := by
  have hm : (1:ℤ) ≤ |(u:ℤ)-v| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
  rw [Nat.cast_mul (2*i),Nat.cast_mul (2*i),←mul_sub,abs_mul,abs_of_nonneg (by positivity)]
  exact (show (b:ℤ) < ((2*i:ℕ):ℤ) by omega).trans_le
    (le_mul_of_one_le_right (by positivity) hm)

lemma grid_gap {Q i j b : ℕ} (hg : b < min i j) {p q : Idx Q} (hne : p ≠ q) :
    (b:ℤ) < |((2*i*p.1.val:ℕ):ℤ)-((2*i*q.1.val:ℕ):ℤ)| +
      |((2*j*p.2.val:ℕ):ℤ)-((2*j*q.2.val:ℕ):ℤ)| := by
  by_cases h : p.1.val=q.1.val
  · have h' : p.2.val≠q.2.val := fun e => hne (Prod.ext (Fin.ext h) (Fin.ext e))
    exact (stride (lt_min_iff.mp hg).2 h').trans_le (le_add_of_nonneg_left (abs_nonneg _))
  · exact (stride (lt_min_iff.mp hg).1 h).trans_le (le_add_of_nonneg_right (abs_nonneg _))

lemma grid_size {Q : ℕ} (i j : ℕ) (p : Idx Q) :
    2*i*p.1.val + 2*j*p.2.val ≤ 2*(i+j)*Q := by
  calc
    _ ≤ 2*i*Q + 2*j*Q := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ p.1.isLt))
        (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ p.2.isLt))
    _ = _ := by ring

lemma zero_value {s : Columns} (h : ∀ i, s.L i=0) (x y : ℂ) :
    s.value x y = 0 := by
  unfold Columns.value translatedSum
  simp only [h,←tr_eq,map_zero,mul_zero,Finset.sum_const_zero]

end Dn.Box
end
end

/-! Dn.DirectSparse -/
section
/-! Apply the multiplicity exclusion to the square array of exponents,
discarding the zero coefficient polynomials only after reindexing. -/
noncomputable section
namespace Dn.Box
open Polynomial Sylvester Jet Euler
local notation "R₂" => (ℤ[X])[X]

theorem sparse_order {x y : ℂ}
    (hInv : ∀ F : (ℤ[X])[X], (graphHom (C y) F).eval x = 0 →
      (graphHom (C y⁻¹) F).eval x = 0)
    {Q i j k l L B D : ℕ}
    (hg : L*k < min i j) (hb : Curve.Budget (Fintype.card (Idx Q)) k (2*(i+j)*Q) l L B D)
    (hxy : (B : ℝ)^(32*D^2) < min ‖x‖ ‖y‖-1)
    (P : Idx Q → R₂) (e : Idx Q → ℂ) (hne : ∃ t, P t ≠ 0) (he : ∀ t, e t ≠ 0)
    (hl : ∀ t, Bound (P t) k l) :
    ¬ HasOrder X (4*k) (∑ t : Idx Q, C (C (e t)) * translate (Int.castRingHom ℂ) x y
      ((C X)^(2*i*t.1.val) * X^(2*j*t.2.val)*P t)) := by
  let f := (Fintype.equivFin (Idx Q)).symm
  let s : Columns := ⟨_,P ∘ f,fun r => 2*i*(f r).1.val,fun r => 2*j*(f r).2.val,e ∘ f⟩
  have hv' : (∑ t : Idx Q, C (C (e t)) * translate (Int.castRingHom ℂ) x y
      ((C X)^(2*i*t.1.val) * X^(2*j*t.2.val)*P t)) = s.value x y := by
    rw [←f.sum_comp,Columns.value,translatedSum]
    simp only [←tr_eq,map_mul,map_pow,tr_x,tr_y]
    rfl
  have hne' : ∃ r, s.L r ≠ 0 := by
    obtain ⟨t,ht⟩ := hne
    refine ⟨f.symm t,?_⟩
    change P (f (f.symm t)) ≠ 0
    rwa [f.apply_symm_apply]
  obtain ⟨t,z,hN,hv₀,hz,ht,⟨r,_⟩,g,hg',hp,ha,hb',he'⟩ :=
    s.partition_by (fun p _ _ _ => p=0) hne'
  rw [hv',hv₀,zero_value hz,add_zero]
  apply Curve.sparse_order hInv hb hxy _ ht
  refine ⟨hN,⟨r,ht r⟩,?_,?_,?_,?_⟩
  · intro j
    rw [he']
    exact he _
  · intro j
    rw [hp]
    exact hl _
  · intro j'
    rw [ha,hb']
    exact grid_size i j (f (g j'))
  · intro u v huv
    rw [ha,hb',ha,hb']
    exact grid_gap hg (f.injective.ne (hg'.ne huv))

end Dn.Box
end
end

end

section

open D18 (R)
open D18.Translate (inc discrete)

/-! Dn.ConjugateInt -/
section
/-! Integer expressions in two square roots, with all signs retained.
The four-term representation need not be unique. Averaging over the four
sign choices is valid even when the two radicands are dependent. -/
noncomputable section
namespace Dn

/-- An integral polynomial on the locus U² = A, V² = B, written in the
spanning family 1, U, V, U V. -/
def IntegralFamily (A B : R) (f : ℂ → ℂ → ℂ) : Prop :=
  ∃ x y z w : R, ∀ U V : ℂ, U^2 = inc A → V^2 = inc B →
    f U V = (inc x) + inc y*U + inc z*V + inc w*U*V

namespace IntegralFamily
variable {A B : R} {f g : ℂ → ℂ → ℂ}

theorem const (a : R) : IntegralFamily A B (fun _ _ => (inc a)) :=
  ⟨a,0,0,0,by simp⟩

theorem zero : IntegralFamily A B (fun _ _ => 0) := by simpa using const (A:=A) (B:=B) 0

theorem one : IntegralFamily A B (fun _ _ => 1) := by simpa using const (A:=A) (B:=B) 1

theorem U : IntegralFamily A B (fun u _ => u) := ⟨0,1,0,0,by simp⟩

theorem V : IntegralFamily A B (fun _ v => v) := ⟨0,0,1,0,by simp⟩

theorem congr (hf : IntegralFamily A B f)
    (h : ∀ u v : ℂ, u^2 = inc A → v^2 = inc B → f u v = g u v) : IntegralFamily A B g := by
  obtain ⟨x,y,z,w,he⟩ := hf
  exact ⟨x,y,z,w,fun u v hu hv => (h u v hu hv).symm.trans (he u v hu hv)⟩

theorem add (hf : IntegralFamily A B f) (hg : IntegralFamily A B g) :
    IntegralFamily A B (fun u v => f u v + g u v) := by
  obtain ⟨x,y,z,w,he⟩ := hf
  obtain ⟨x',y',z',w',he'⟩ := hg
  refine ⟨x+x',y+y',z+z',w+w',?_⟩
  intro u v hu hv
  dsimp only
  rw [he u v hu hv,he' u v hu hv]
  simp only [map_add]
  ring

theorem neg (hf : IntegralFamily A B f) : IntegralFamily A B (fun u v => -f u v) := by
  obtain ⟨x,y,z,w,he⟩ := hf
  refine ⟨-x,-y,-z,-w,?_⟩
  intro u v hu hv
  dsimp only
  rw [he u v hu hv]
  simp only [map_neg]
  ring

theorem sub (hf : IntegralFamily A B f) (hg : IntegralFamily A B g) :
    IntegralFamily A B (fun u v => f u v - g u v) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : IntegralFamily A B f) (hg : IntegralFamily A B g) :
    IntegralFamily A B (fun u v => f u v * g u v) := by
  obtain ⟨x,y,z,w,he⟩ := hf
  obtain ⟨x',y',z',w',he'⟩ := hg
  refine ⟨x*x'+A*y*y'+B*z*z'+A*B*w*w',
    x*y'+y*x'+B*(z*w'+w*z'), x*z'+z*x'+A*(y*w'+w*y'),
    x*w'+w*x'+y*z'+z*y',?_⟩
  intro u v hu hv
  dsimp only
  rw [he u v hu hv,he' u v hu hv]
  simp only [map_add, map_mul]
  rw [← hu, ← hv]
  ring

theorem pow (hf : IntegralFamily A B f) (k : ℕ) :
    IntegralFamily A B (fun u v => f u v ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (one (A:=A) (B:=B))
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ → ℂ)
    (h : ∀ i ∈ s, IntegralFamily A B (F i)) :
    IntegralFamily A B (fun u v => ∑ i ∈ s, F i u v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (A:=A) (B:=B))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem extract {a b c d t : ℂ} {r : R}
    (ha : ‖a‖ < 1/10) (hb : ‖b‖ < 1/10) (hc : ‖c‖ < 1/10) (hd : ‖d‖ < 1/10)
    (ht : 4*t = a+b+c+d) (hr : t^2 = inc r) : t = 0 := by
  have he := norm_add_le (a+b+c) d
  rw [← ht,norm_mul] at he
  have hn : ‖(4:ℂ)‖ = 4 := by norm_num
  have ht' : ‖t‖ < 1 := by
    rw [hn] at he
    linarith only [he,norm_add_le (a+b) c,norm_add_le a b, ha,hb,hc,hd]
  by_cases h : r = 0
  · rw [h,map_zero] at hr
    exact sq_eq_zero_iff.mp hr
  have hu := discrete h
  rw [← hr,norm_pow] at hu
  nlinarith [norm_nonneg t]

/-- The four sign averages give the components of the integral representation.
Each has square in the discrete embedded ring, so each vanishes. -/
theorem zero_of_small (h : IntegralFamily A B f)
    (hs : ∀ U V : ℂ, U^2 = inc A → V^2 = inc B → ‖f U V‖ < 1/10) :
    ∀ U V : ℂ, U^2 = inc A → V^2 = inc B → f U V = 0 := by
  obtain ⟨x,y,z,w,he⟩ := h
  intro u v hu hv
  have hu' := (neg_sq u).trans hu
  have hv' := (neg_sq v).trans hv
  have ha := hs u v hu hv
  have hb := hs _ _ hu' hv
  have hc := hs _ _ hu hv'
  have hd := hs _ _ hu' hv'
  rw [he _ _ hu hv] at ha ⊢
  rw [he _ _ hu' hv] at hb
  rw [he _ _ hu hv'] at hc
  rw [he _ _ hu' hv'] at hd
  have hb' := hb.trans_le le_rfl
  have hc' := hc.trans_le le_rfl
  have hd' := hd.trans_le le_rfl
  rw [← norm_neg] at hb' hc' hd'
  have hx : inc x = 0 := extract ha hb hc hd (r:=x^2) (by ring) (by rw [map_pow])
  have hy : inc y*u = 0 := extract ha hb' hc hd' (r:=y^2*A) (by ring)
    (by rw [map_mul,map_pow,mul_pow,hu])
  have hz : inc z*v = 0 := extract ha hb hc' hd' (r:=z^2*B) (by ring)
    (by rw [map_mul,map_pow,mul_pow,hv])
  have hw : inc w*u*v = 0 := extract ha hb' hc' hd (r:=w^2*A*B) (by ring)
    (by rw [map_mul,map_mul,map_pow,mul_pow,mul_pow,hu,hv])
  rw [hx,hy,hz,hw,add_zero,add_zero,add_zero]

end IntegralFamily
end Dn
end
end

section
/-! Clearing powers of c for the two translated variables. In each
coordinate every pair of square-root factors contributes one copy of c. -/
noncomputable section
namespace Dn.ConjugateInt
open Polynomial

def u (n s : R) (U : ℂ) : ℂ := ((inc s)+U)^2 / (inc n)
abbrev v (n t : R) (V : ℂ) : ℂ := u n t V

theorem shift {a c n s : R} {U : ℂ} (hn : n ≠ 0) (hs : s^2 = a*c+n)
    (hu : U^2 = inc (a*c)) :
    (inc n)*(u n s U - 1) = (2*((inc s)+U))*U := by
  have hn' : (inc n) ≠ 0 := by
    exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (discrete hn))
  have hs' : (inc s)^2 = inc (a*c)+inc n := by rw [← map_pow,hs,map_add]
  rw [u,mul_sub,mul_div_cancel₀ _ hn',mul_one]
  linear_combination hs' - hu

theorem clear_n {a b c n s t : R} {U V : ℂ} {i j A : ℕ}
    (hn : n ≠ 0) (hs : s^2 = a*c+n) (ht : t^2 = b*c+n)
    (hu : U^2 = inc (a*c)) (hv : V^2 = inc (b*c)) (hij : i+j ≤ A) :
    (inc n)^A * (u n s U-1)^i * (v n t V-1)^j =
      (inc n)^(A-(i+j)) * (2*((inc s)+U))^i * (2*((inc t)+V))^j * (U^i * V^j) := by
  calc
    _ = (inc n)^(A-(i+j)) * ((inc n)*(u n s U-1))^i * ((inc n)*(v n t V-1))^j := by
      conv_lhs => rw [← Nat.sub_add_cancel hij, pow_add, pow_add]
      rw [mul_pow,mul_pow]
      ring
    _ = _ := by
      rw [shift hn hs hu, v, shift hn ht hv]
      simp only [mul_pow]
      ring

theorem clear_c {a b c : R} {U V : ℂ} {i j k l : ℕ}
    (hu : U^2 = inc (a*c)) (hv : V^2 = inc (b*c))
    (hk : 2*k ≤ i) (hl : 2*l ≤ j) :
    U^i * V^j = (inc a)^k * (inc b)^l * U^(i-2*k) * V^(j-2*l) * (inc c)^(k+l) := by
  conv_lhs =>
    rw [← Nat.sub_add_cancel hk, ← Nat.sub_add_cancel hl, pow_add, pow_add,
      pow_mul, pow_mul, hu, hv, map_mul, map_mul, mul_pow, mul_pow]
  rw [pow_add]
  ring

/-- Monomials of total degree at least 2r+1 retain integral coefficients
after the simultaneous division by c^r. -/
theorem monomial_integral {a b c n s t : R} {i j r A : ℕ}
    (hn : n ≠ 0) (hc : c ≠ 0) (hs : s^2 = a*c+n) (ht : t^2 = b*c+n)
    (hr : 2*r+1 ≤ i+j) (hij : i+j ≤ A) :
    IntegralFamily (a*c) (b*c) (fun U V =>
      (inc n)^A * (u n s U-1)^i * (v n t V-1)^j / (inc c)^r) := by
  let k := min (i/2) r
  let l := r-k
  have hk : 2*k ≤ i := by unfold k; omega
  have hl : 2*l ≤ j := by unfold l k; omega
  have hkl : k+l = r := by unfold l k; omega
  have hc' : (inc c) ≠ 0 := by
    exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (discrete hc))
  have hcst : ∀ d : R, IntegralFamily (a*c) (b*c) (fun _ _ => (inc d)) :=
    fun d => IntegralFamily.const d
  have h1 := (hcst n).pow (A-(i+j))
  have h2 := ((hcst 2).mul ((hcst s).add IntegralFamily.U)).pow i
  have h3 := ((hcst 2).mul ((hcst t).add IntegralFamily.V)).pow j
  have h4 := (((hcst a).pow k).mul ((hcst b).pow l)).mul (IntegralFamily.U.pow (i-2*k))
  have h5 := h4.mul (IntegralFamily.V.pow (j-2*l))
  apply (((h1.mul h2).mul h3).mul h5).congr
  intro U V hu hv
  rw [clear_n hn hs ht hu hv hij,clear_c hu hv hk hl,hkl,
    eq_div_iff (pow_ne_zero _ hc')]
  rw [map_ofNat]
  ring

end Dn.ConjugateInt
end
end

namespace Dn.Box
def Cheap (n c : D18.R) (N Q A k l : ℕ) : Prop :=
  ‖inc n‖^(2*(A+k)) * ((N:ℝ) * (l * (‖inc c‖^(32*Q)*‖inc c‖^(18*k)*2^(A+2*k)))) /
    ‖inc c‖^(40*k) < 1/10
end Dn.Box

end

section

open D18 (R)
open D18.Translate (inc discrete)

/-! Dn.AnchorPowers -/
section
/-!
The square E = (az-xU)^2 has a conjugate (az+xU)^2. Their sum is
linear in d and their product is constant. Thus every E^p has the form
A(d)+B(d)E with integral polynomials of degree at most p.
-/
noncomputable section
namespace Dn.Anchor

open Polynomial
local notation "sz" => D18.LocalMultiplicity.Size.embedded inc

def H (P : R[X]) : ℝ := ((sz).l1 P : ℝ)

lemma H_nonneg (P : R[X]) : 0 ≤ H P := by unfold H; positivity

lemma H_add (P Q : R[X]) : H (P+Q) ≤ H P + H Q :=
  NNReal.coe_le_coe.mpr ((sz).l1_add P Q)

lemma H_mul (P Q : R[X]) : H (P*Q) ≤ H P * H Q :=
  NNReal.coe_le_coe.mpr ((sz).l1_mul P Q)

lemma H_C (x : R) : H (C x) = ‖inc x‖ := by
  rw [H,← monomial_zero_left,D18.LocalMultiplicity.Size.l1_monomial]
  rfl

lemma H_X : H X = 1 := by
  rw [H,← monomial_one_one_eq_X,D18.LocalMultiplicity.Size.l1_monomial,
    D18.LocalMultiplicity.Size.one]
  rfl

lemma coeff_le_H (P : R[X]) (k : ℕ) : ‖inc (P.coeff k)‖ ≤ H P :=
  NNReal.coe_le_coe.mpr ((sz).coeff_le P k)

def traceP (a c n : R) : R[X] := C (4*a^2*c)*X + C (2*a*(a+c)*n)
def constP (a c n : R) : R[X] := C (-(a*(a-c)*n)^2)

def pair (a c n : R) : ℕ → R[X] × R[X]
  | 0 => (1,0)
  | p+1 =>
    let w := pair a c n p
    (constP a c n*w.2,w.1+traceP a c n*w.2)

variable {a c d n x z : R}

private theorem trace_H (hac : ‖inc a‖ ≤ ‖inc c‖) (hc : 3≤‖inc c‖) (hn : ‖inc n‖≤‖inc c‖) :
    1+H (traceP a c n) ≤ ‖inc c‖^50 := by
  have hc' : 0<‖inc c‖ := by linarith
  have h₁ : H (C (4*a^2*c)*X) ≤ 4*‖inc c‖^3 := by
    refine (H_mul _ _).trans ?_
    rw [H_C,H_X,mul_one,map_mul,map_mul,map_pow,map_ofNat,norm_mul,norm_mul,norm_pow,
      show ‖(4:ℂ)‖ = 4 by norm_num]
    calc
      _ ≤ 4*‖inc c‖^2*‖inc c‖ := by gcongr
      _ = _ := by ring
  have h₂ : H (C (2*a*(a+c)*n)) ≤ 4*‖inc c‖^3 := by
    rw [H_C,map_mul,map_mul,map_mul,map_add,map_ofNat,norm_mul,norm_mul,norm_mul,
      show ‖(2:ℂ)‖ = 2 by norm_num]
    have h : ‖inc a + inc c‖ ≤ ‖inc c‖ + ‖inc c‖ :=
      (norm_add_le _ _).trans (add_le_add hac le_rfl)
    calc
      _ ≤ 2*‖inc c‖*(‖inc c‖+‖inc c‖)*‖inc c‖ := by gcongr
      _ = _ := by ring
  have h₃ : 9*‖inc c‖^3 ≤ ‖inc c‖^5 := by
    rw [show (5:ℕ)=2+3 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hc]) (by positivity)
  have h₄ : 1 ≤ ‖inc c‖^3 := one_le_pow₀ (by linarith)
  apply le_trans _ (pow_le_pow_right₀ (show 1 ≤ ‖inc c‖ by linarith) (show 5 ≤ 50 by decide))
  unfold traceP
  linarith only [h₁,h₂,h₃,h₄,H_add (C (4*a^2*c)*X) (C (2*a*(a+c)*n))]

private theorem const_H (hac : ‖inc a‖ ≤ ‖inc c‖) (hc : 3≤‖inc c‖) (hn : ‖inc n‖≤‖inc c‖) :
    H (constP a c n) ≤ ‖inc c‖^50 := by
  rw [constP,H_C,map_neg,map_pow,map_mul,map_mul,map_sub,norm_neg,norm_pow,norm_mul,norm_mul]
  have h : ‖inc a-inc c‖ ≤ ‖inc c‖^2 :=
    (norm_sub_le _ _).trans (by nlinarith only [hac,hc])
  calc
    _ ≤ (‖inc c‖*‖inc c‖^2*‖inc c‖)^2 := by gcongr
    _ = ‖inc c‖^8 := by ring
    _ ≤ ‖inc c‖^50 := pow_le_pow_right₀ (by linarith) (by decide)

theorem pair_H (hac : ‖inc a‖ ≤ ‖inc c‖) (hc : 3≤‖inc c‖) (hn : ‖inc n‖≤‖inc c‖) (p : ℕ) :
    H (pair a c n p).1 ≤ ‖inc c‖^(50*p) ∧ H (pair a c n p).2 ≤ ‖inc c‖^(50*p) := by
  induction p with
  | zero =>
    rw [pair,Nat.mul_zero,pow_zero]
    exact ⟨le_of_eq (by rw [← C_1,H_C,map_one,norm_one]),by simp [H,D18.LocalMultiplicity.Size.l1]⟩
  | succ p ih =>
    let w := pair a c n p
    let B := ‖inc c‖^(50*p)
    have hB : 0≤B := by unfold B; positivity
    rw [Nat.mul_succ,pow_add,mul_comm]
    change H (constP a c n*w.2) ≤ ‖inc c‖^50 * B ∧ H (w.1+traceP a c n*w.2) ≤ ‖inc c‖^50 * B
    constructor
    · exact (H_mul _ _).trans
        (mul_le_mul (const_H hac hc hn) ih.2 (H_nonneg _) (by positivity))
    · have h₁ : H (traceP a c n*w.2) ≤ H (traceP a c n)*B :=
        (H_mul _ _).trans (mul_le_mul_of_nonneg_left ih.2 (H_nonneg _))
      refine (H_add _ _).trans ((add_le_add ih.1 h₁).trans ?_)
      change B + H (traceP a c n)*B ≤ ‖inc c‖^50*B
      exact (show B + H (traceP a c n)*B = (1+H (traceP a c n))*B by ring).le.trans
        (mul_le_mul_of_nonneg_right (trace_H hac hc hn) hB)

theorem pair_deg (a c n : R) (p : ℕ) :
    (pair a c n p).1.natDegree ≤ p ∧ (pair a c n p).2.natDegree ≤ p := by
  have ht : (traceP a c n).natDegree ≤ 1 := by
    unfold traceP
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X])) (by rw [natDegree_C];decide)
  have hc : (constP a c n).natDegree=0 := natDegree_C _
  induction p with
  | zero => simp [pair]
  | succ p ih =>
    simp only [pair]
    refine ⟨natDegree_mul_le.trans (by omega),(natDegree_add_le _ _).trans ?_⟩
    exact max_le (by omega) (natDegree_mul_le.trans (by omega))

def E (a x z : R) (U : ℂ) : ℂ := ((inc a)*inc z-inc x*U)^2
def value (d : R) : R[X] →+* ℂ := eval₂RingHom inc (inc d)

private theorem quadratic (hx : x^2=a*d+n) (hz : z^2=c*d+n) {U : ℂ} (hu : U^2=(inc a)*inc c) :
    E a x z U ^ 2 = value d (constP a c n) + value d (traceP a c n)*E a x z U := by
  have hx' : (inc x)^2=(inc a)*inc d+inc n := by rw [← map_pow,hx,map_add,map_mul]
  have hz' : (inc z)^2=(inc c)*inc d+inc n := by rw [← map_pow,hz,map_add,map_mul]
  let R := (inc a)*inc z
  let S := (inc x)*U
  have hr : R^2=(inc a)^2*((inc c)*inc d+inc n) := by unfold R; rw [mul_pow,hz']
  have hs : S^2=((inc a)*inc d+inc n)*((inc a)*inc c) := by unfold S; rw [mul_pow,hx',hu]
  have h₁ : R^2-S^2=(inc a)*(inc a-inc c)*inc n := by rw [hr,hs];ring
  have h₂ : (R-S)^2+(R+S)^2=value d (traceP a c n) := by
    simp only [value,traceP,coe_eval₂RingHom,eval₂_add,eval₂_mul,eval₂_X,eval₂_C,
      map_mul, map_add, map_pow, map_ofNat]
    linear_combination 2*hr + 2*hs
  have h₃ : (R-S)^2*(R+S)^2= -value d (constP a c n) := by
    rw [←mul_pow,show (R-S)*(R+S)=R^2-S^2 by ring,h₁]
    simp only [value,constP,coe_eval₂RingHom,eval₂_C,map_mul, map_neg, map_pow, map_sub, neg_neg]
  change ((R-S)^2)^2= _ + _ * (R-S)^2
  linear_combination (R-S)^2*h₂ - h₃

theorem pair_eval (hx : x^2=a*d+n) (hz : z^2=c*d+n) {U : ℂ} (hu : U^2=(inc a)*inc c) (p : ℕ) :
    ((inc a)*inc z-inc x*U)^(2*p) = value d (pair a c n p).1 + value d (pair a c n p).2*E a x z U := by
  rw [pow_mul]
  change E a x z U ^ p = _
  induction p with
  | zero => simp [pair]
  | succ p ih =>
    rw [pow_succ,ih]
    simp only [pair,map_add,map_mul]
    linear_combination value d (pair a c n p).2 * quadratic hx hz hu

end Dn.Anchor
end
end

/-! Dn.Anchor -/
section
/-!
The four components 1, E, F, E*F give one coefficient matrix for all
four choices of the two square roots. The coefficients do not depend
on the root signs or on the fourth entry.
-/
noncomputable section
namespace Dn.Anchor
open Polynomial Finset

abbrev Rows (Q : ℕ) := Fin (Q+1) × Fin (Q+1)
abbrev Cols (Q : ℕ) := Fin 4 × Fin (2*Q+1)

def four {R : Type} [Mul R] (u v : R × R) : Fin 4 → R :=
  ![u.1*v.1,u.2*v.1,u.1*v.2,u.2*v.2]

def polys (a b c n : R) {Q : ℕ} (i : Rows Q) :=
  four (pair a c n i.1.val) (pair b c n i.2.val)

def matrix (a b c n : R) {Q : ℕ} (i : Rows Q) (j : Cols Q) : R :=
  (polys a b c n i j.1).coeff j.2.val

def values (d : R) (e f : ℂ) {Q : ℕ} (j : Cols Q) : ℂ :=
  (inc d)^j.2.val * (![1,e,f,e*f] : Fin 4 → ℂ) j.1

variable {a b c d n x y z : R} {Q : ℕ}

theorem polys_bounds (hac : ‖inc a‖ ≤ ‖inc c‖) (hbc : ‖inc b‖ ≤ ‖inc c‖)
    (hc : 3 ≤ ‖inc c‖) (hn : ‖inc n‖ ≤ ‖inc c‖)
    (i : Rows Q) (j : Fin 4) :
    (polys a b c n i j).natDegree ≤ 2*Q ∧ H (polys a b c n i j) ≤ ‖inc c‖^(100*Q) := by
  have hu := pair_deg a c n i.1.val
  have hv := pair_deg b c n i.2.val
  have hu' := pair_H hac hc hn i.1.val
  have hv' := pair_H hbc hc hn i.2.val
  have hi := i.1.isLt
  have hi' := i.2.isLt
  have mul {P T : R[X]} (hp : P.natDegree ≤ i.1.val) (ht : T.natDegree ≤ i.2.val)
      (hp' : H P ≤ ‖inc c‖^(50*i.1.val)) (ht' : H T ≤ ‖inc c‖^(50*i.2.val)) :
      (P*T).natDegree ≤ 2*Q ∧ H (P*T) ≤ ‖inc c‖^(100*Q) := by
    refine ⟨natDegree_mul_le.trans (by omega),(H_mul _ _).trans ?_⟩
    refine (mul_le_mul hp' ht' (H_nonneg _) (by positivity)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  fin_cases j
  · exact mul hu.1 hv.1 hu'.1 hv'.1
  · exact mul hu.2 hv.1 hu'.2 hv'.1
  · exact mul hu.1 hv.2 hu'.1 hv'.2
  · exact mul hu.2 hv.2 hu'.2 hv'.2

theorem matrix_bound (hac : ‖inc a‖ ≤ ‖inc c‖) (hbc : ‖inc b‖ ≤ ‖inc c‖)
    (hc : 3 ≤ ‖inc c‖) (hn : ‖inc n‖ ≤ ‖inc c‖)
    (i : Rows Q) (j : Cols Q) : ‖inc (matrix a b c n i j)‖ ≤ ‖inc c‖^(100*Q) :=
  (coeff_le_H _ _).trans (polys_bounds hac hbc hc hn i j.1).2

private theorem sum_val (P : R[X]) (d : R) (e : ℂ) (hp : P.natDegree ≤ 2*Q) :
    (∑ j : Fin (2*Q+1), inc (P.coeff j.val) * ((inc d)^j.val * e)) = value d P * e := by
  rw [value,coe_eval₂RingHom,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp),
    ←Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  simp only [mul_assoc]

theorem matrix_eval (hac : ‖inc a‖ ≤ ‖inc c‖) (hbc : ‖inc b‖ ≤ ‖inc c‖)
    (hc : 3 ≤ ‖inc c‖) (hn : ‖inc n‖ ≤ ‖inc c‖)
    (hx : x^2=a*d+n) (hy : y^2=b*d+n) (hz : z^2=c*d+n)
    {U V : ℂ} (hu : U^2=(inc a)*inc c) (hv : V^2=(inc b)*inc c) (i : Rows Q) :
    ((inc a)*inc z-inc x*U)^(2*i.1.val) * ((inc b)*inc z-inc y*V)^(2*i.2.val) =
      ∑ j : Cols Q, inc (matrix a b c n i j) * values d (E a x z U) (E b y z V) j := by
  rw [pair_eval hx hz hu,pair_eval hy hz hv,Fintype.sum_prod_type]
  let e : Fin 4 → ℂ := ![1,E a x z U,E b y z V,E a x z U*E b y z V]
  have hr (k : Fin 4) :
      (∑ j : Fin (2*Q+1), inc (matrix a b c n i (k,j)) *
        values d (E a x z U) (E b y z V) (k,j)) = value d (polys a b c n i k)*e k :=
    sum_val _ _ _ (polys_bounds hac hbc hc hn i k).1
  simp only [hr,Fin.sum_univ_four]
  simp [polys,four,e,map_mul]
  ring
theorem values_integral (a b c d x y z : R) {Q : ℕ} (j : Cols Q) :
    IntegralFamily (a*c) (b*c) (fun U V => values d (E a x z U) (E b y z V) j) := by
  have C : ∀ t : R, IntegralFamily (a*c) (b*c) (fun _ _ => (inc t)) :=
    fun t => IntegralFamily.const t
  have h₁ : IntegralFamily (a*c) (b*c) (fun U _ => E a x z U) :=
    (((C a).mul (C z)).sub ((C x).mul IntegralFamily.U)).pow 2
  have h₂ : IntegralFamily (a*c) (b*c) (fun _ V => E b y z V) :=
    (((C b).mul (C z)).sub ((C y).mul IntegralFamily.V)).pow 2
  obtain ⟨k,j⟩ := j
  have hd := (C d).pow j.val
  fin_cases k
  · exact hd.mul IntegralFamily.one
  · exact hd.mul h₁
  · exact hd.mul h₂
  · exact hd.mul (h₁.mul h₂)

end Dn.Anchor
end
end

end

section

open D18 (R)
open D18.Translate (inc discrete)

noncomputable section
namespace Dn.ConjugateInt
open Polynomial Sylvester
/-- Apply the monomial argument to a polynomial supported in a strip
of total degrees. -/
theorem polynomial_integral {a b c n s t : R} {r A : ℕ} {P : (ℤ[X])[X]}
    (hn : n ≠ 0) (hc : c ≠ 0) (hs : s^2 = a*c+n) (ht : t^2 = b*c+n)
    (ho : HasOrder X (2*r+1) P) (hd : ∀ p ∈ bsupport P, p.1+p.2 ≤ A) :
    IntegralFamily (a*c) (b*c) (fun U V =>
      (inc n)^A * (graphHom (C (v n t V-1)) P).eval (u n s U-1) / (inc c)^r) := by
  let F (p : ℕ × ℕ) (U V : ℂ) :=
    ((P.coeff p.2).coeff p.1 : ℂ) *
      ((inc n)^A * (u n s U-1)^p.1 * (v n t V-1)^p.2 / (inc c)^r)
  have hf : ∀ p ∈ bsupport P, IntegralFamily (a*c) (b*c) (F p) := by
    intro p hp
    have hr : 2*r+1 ≤ p.1+p.2 := le_of_not_gt fun h =>
      mem_bsupport.mp hp (hasOrder_iff_coeff.mp ho _ _ h)
    unfold F
    rw [← map_intCast inc ((P.coeff p.2).coeff p.1)]
    exact (IntegralFamily.const _).mul (monomial_integral hn hc hs ht hr (hd p hp))
  apply (IntegralFamily.sum _ F hf).congr
  intro U V _ _
  rw [graph_eval_sum, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  unfold F
  ring

end Dn.ConjugateInt
end

/-! Dn.ConjugateJet -/
section
/-! Taylor coefficients at a pair of conjugate points. Translate first
by (1,1), then take both Hasse derivatives over the integers. This keeps
the total-order lower bound up to the exact loss of the derivative orders. -/
noncomputable section
namespace Dn.ConjugateInt
open Polynomial Sylvester
local notation "R₂" => (ℤ[X])[X]

/-- The Hasse derivative in the coefficient variable. -/
def innerHasse (i : ℕ) (P : R₂) : R₂ :=
  P.sum fun m a => monomial m (hasseDeriv i a)

theorem innerHasse_add (i : ℕ) (P Q : R₂) :
    innerHasse i (P+Q) = innerHasse i P + innerHasse i Q := by
  unfold innerHasse
  apply sum_add_index <;> simp

theorem innerHasse_monomial (i m : ℕ) (a : ℤ[X]) :
    innerHasse i (monomial m a) = monomial m (hasseDeriv i a) := by
  unfold innerHasse
  rw [sum_monomial_index]
  simp

theorem coeff_innerHasse (i m : ℕ) (P : R₂) :
    (innerHasse i P).coeff m = hasseDeriv i (P.coeff m) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [innerHasse_add, coeff_add, coeff_add, hp, hq, map_add]
  | monomial n a =>
    rw [innerHasse_monomial, (dnCompat% coeff_monomial coeff_monomial_apply), (dnCompat% coeff_monomial coeff_monomial_apply)]
    split <;> simp

def mixedHasse (i j : ℕ) (P : R₂) : R₂ := innerHasse i (hasseDeriv j P)

theorem coeff_mixedHasse (P : R₂) (i j k l : ℕ) :
    ((mixedHasse i j P).coeff l).coeff k =
    ((k+i).choose i : ℤ) * ((l+j).choose j * (P.coeff (l+j)).coeff (k+i)) := by
  rw [mixedHasse, coeff_innerHasse, hasseDeriv_coeff, hasseDeriv_coeff,
    ← C_eq_natCast, coeff_C_mul]

theorem mixedHasse_order {i j r m : ℕ} {P : R₂}
    (ho : HasOrder X r P) (h : i+j+m ≤ r) : HasOrder X m (mixedHasse i j P) := by
  apply hasOrder_iff_coeff.mpr
  intro k l hkl
  rw [coeff_mixedHasse, hasOrder_iff_coeff.mp ho (k+i) (l+j) (by omega),
    mul_zero, mul_zero]

theorem mixedHasse_support {A : ℕ} {P : R₂} (i j : ℕ)
    (hd : P.natDegree ≤ A) (hd' : ∀ l, (P.coeff l).natDegree ≤ A) :
    ∀ p ∈ bsupport (mixedHasse i j P), p.1 + p.2 ≤ 2*A := by
  intro p hp
  have hn := mem_bsupport.mp hp
  rw [coeff_mixedHasse] at hn
  have hz := right_ne_zero_of_mul (right_ne_zero_of_mul hn)
  have hlo := (le_natDegree_of_ne_zero hz).trans (hd' _)
  have hhi := (le_natDegree_of_ne_zero (show P.coeff (p.2+j) ≠ 0 from
    fun h => hz (by rw [h, coeff_zero]))).trans hd
  omega

private theorem hasse_map (a : ℤ[X]) (i : ℕ) :
    hasseDeriv i (a.map (Int.castRingHom ℂ)) = (hasseDeriv i a).map (Int.castRingHom ℂ) := by
  ext n
  rw [hasseDeriv_coeff, coeff_map, coeff_map, hasseDeriv_coeff, _root_.map_mul, map_natCast]

/-- An iterated Hasse derivative evaluated at a point extracts the
corresponding bivariate coefficient of the translated polynomial. -/
theorem mixedHasse_eval (x y : ℂ) (P : R₂) (i j : ℕ) :
    ((translate (Int.castRingHom ℂ) x y P).coeff j).coeff i =
      (graphHom (C y) (mixedHasse i j P)).eval x := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    unfold translate mixedHasse at *
    rw [Polynomial.map_add, add_comp, coeff_add, coeff_add, hp, hq,
      _root_.map_add, innerHasse_add, _root_.map_add, eval_add]
  | monomial m a =>
    let φ := (compRingHom (X+C x)).comp (mapRingHom (Int.castRingHom ℂ))
    change ((taylor (C y) ((monomial m a).map φ)).coeff j).coeff i = _
    rw [map_monomial, taylor_coeff, hasseDeriv_monomial, eval_monomial,
      ← C_pow, coeff_mul_C, ← C_eq_natCast, coeff_C_mul,
      mixedHasse, hasseDeriv_monomial, innerHasse_monomial, ← C_eq_natCast,
      ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    change ((m.choose j : ℂ) *
      (taylor x (a.map (Int.castRingHom ℂ))).coeff i) * y^(m-j) = _
    rw [taylor_coeff, hasse_map, graphHom, coe_eval₂RingHom, eval₂_monomial,
      coe_mapRingHom, Polynomial.map_mul, map_C, map_natCast, eval_mul, eval_mul,
      eval_C, eval_pow, eval_C]

/-- Composition of translations in the two different coefficient rings. -/
theorem recenter (x y : ℂ) (P : R₂) :
    translate (Int.castRingHom ℂ) (x-1) (y-1) (translate (RingHom.id ℤ) 1 1 P) =
    translate (Int.castRingHom ℂ) x y P := by
  let ψ := (compRingHom (X+C (1:ℤ))).comp (mapRingHom (RingHom.id ℤ))
  let φ (x : ℂ) := (compRingHom (X+C x)).comp (mapRingHom (Int.castRingHom ℂ))
  have he : (φ (x-1)).comp ψ = φ x := by
    apply RingHom.ext
    intro p
    simp only [φ, ψ, RingHom.coe_comp, Function.comp_apply,
      coe_mapRingHom, coe_compRingHom_apply, Polynomial.map_id, map_comp,
      Polynomial.map_add, map_X, map_one, comp_assoc, add_comp,
      X_comp, add_assoc]
    rw [Polynomial.map_one, one_comp, ← C_1, ← C_add, sub_add_cancel]
  change (((P.map ψ).comp (X+C (C 1))).map (φ (x-1))).comp (X+C (C (y-1))) =
    (P.map (φ x)).comp (X+C (C y))
  rw [map_comp, map_map, he, Polynomial.map_add, map_X, map_C, C_1, map_one,
    comp_assoc, add_comp, X_comp, C_comp, add_assoc, ← C_add, ← C_1, ← C_add,
    sub_add_cancel]

theorem degree_recenter {A : ℕ} {P : R₂} (hd : P.natDegree ≤ A)
    (hd' : ∀ i, (P.coeff i).natDegree ≤ A) :
    (translate (RingHom.id ℤ) 1 1 P).natDegree ≤ A ∧
    ∀ j, ((translate (RingHom.id ℤ) 1 1 P).coeff j).natDegree ≤ A := by
  let ψ := (compRingHom (X+C (1:ℤ))).comp (mapRingHom (RingHom.id ℤ))
  change (taylor (C 1) (P.map ψ)).natDegree ≤ A ∧
    ∀ j, ((taylor (C 1) (P.map ψ)).coeff j).natDegree ≤ A
  constructor
  · rw [natDegree_taylor]
    exact natDegree_map_le.trans hd
  intro j
  rw [taylor_coeff,eval_eq_sum_range]
  apply natDegree_sum_le_of_forall_le
  intro l _
  rw [hasseDeriv_coeff, coeff_map, ← C_pow, ← C_eq_natCast]
  apply (natDegree_mul_C_le _ _).trans
  apply (natDegree_C_mul_le _ _).trans
  change (taylor 1 ((P.coeff (l+j)).map (RingHom.id ℤ))).natDegree ≤ A
  rw [natDegree_taylor, Polynomial.map_id]
  exact hd' _

theorem jet_integral {a b c n s t : R} {k A i j : ℕ} {P : R₂}
    (hn : n ≠ 0) (hc : c ≠ 0) (hs : s^2 = a*c+n) (ht : t^2 = b*c+n)
    (hk : 0 < k) (hij : i+j ≤ 4*k)
    (ho : HasOrder X (100*k) (translate (RingHom.id ℤ) 1 1 P))
    (hd : P.natDegree ≤ A) (hd' : ∀ i, (P.coeff i).natDegree ≤ A) :
    IntegralFamily (a*c) (b*c) (fun U V => (inc n)^(2*A) *
      ((translate (Int.castRingHom ℂ) (u n s U) (v n t V) P).coeff j).coeff i /
        (inc c)^(40*k)) := by
  obtain ⟨hd₁,hd₂⟩ := degree_recenter hd hd'
  have hdeg := mixedHasse_support i j hd₁ hd₂
  have hord := mixedHasse_order (i:=i) (j:=j) (m:=2*(40*k)+1) ho (by omega)
  apply (polynomial_integral hn hc hs ht hord hdeg).congr
  intro U V _ _
  rw [← mixedHasse_eval, recenter]

end Dn.ConjugateInt
end
end

end

section

open D18 (R)
open D18.Translate (inc discrete)

/-! Dn.DirectArch -/
section
/-! Elementary bounds for the Taylor coefficients in the eigenvalue
variables, including all choices of the two signs. -/
noncomputable section
namespace Dn.Box
open Polynomial Sylvester Jet Finset Euler
local notation "R₂" => (ℤ[X])[X]
local notation "S₂" => (ℂ[X])[X]

def jet (i j : ℕ) (u v : ℂ) (P : R₂) : ℂ := ((tr u v P).coeff j).coeff i

theorem mono_jet (i j a b : ℕ) (u v : ℂ) :
    jet i j u v ((C X)^a * X^b) =
      (u^(a-i)*a.choose i)*(v^(b-j)*b.choose j) := by
  rw [jet,map_mul,map_pow,map_pow,tr_x,tr_y,← C_pow,coeff_C_mul,coeff_X_add_C_pow,
    ← C_pow,← C_eq_natCast,← C_mul,coeff_mul_C,coeff_X_add_C_pow]

theorem jet_const (i j : ℕ) (u v : ℂ) (a : ℤ) (P : R₂) :
    jet i j u v (C (C a)*P) = a*jet i j u v P := by
  have hc : tr u v (C (C a)) = C (C (a:ℂ)) := by simp [tr]
  rw [jet,map_mul,hc,coeff_C_mul,coeff_C_mul]
  rfl

theorem jet_sum {ι : Type} (i j : ℕ) (u v : ℂ) (s : Finset ι) (P : ι → R₂) :
    jet i j u v (∑ z ∈ s, P z) = ∑ z ∈ s, jet i j u v (P z) := by
  simp only [jet,map_sum,(dnCompat% finset_sum_coeff finsetSum_coeff)]

theorem expand (L : R₂) (a b : ℕ) :
    (C X)^a * X^b * L = ∑ p ∈ bsupport L,
      C (C ((L.coeff p.2).coeff p.1)) * ((C X)^(a+p.1) * X^(b+p.2)) := by
  rw [sum_bsupport]
  conv_lhs => rhs; rw [as_sum_support_C_mul_X_pow L]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  conv_lhs => rhs; lhs; arg 2; rw [as_sum_support_C_mul_X_pow (L.coeff j)]
  rw [map_sum,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [map_mul,map_pow,pow_add]
  ring

private theorem one_power {u : ℂ} {c : ℝ} (hc : 1 ≤ c) (hu : u ≠ 0)
    (hu' : ‖u‖ ≤ c^3) (hu'' : ‖u⁻¹‖ ≤ c^3) (a p i : ℕ) :
    ‖u^((a+p)-i) * (↑((a+p).choose i):ℂ)‖ ≤ ‖u^a‖ * c^(3*(p+i)) * 2^(a+p) := by
  have hv : ‖u^((a+p)-i)‖ ≤ ‖u^a‖ * c^(3*(p+i)) := by
    let r := min i (a+p)
    have he : u^((a+p)-i) = u^a*(u^p*(u⁻¹)^r) := by
      rw [← mul_assoc,← pow_add,inv_pow,← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ hu),
        ←pow_add,show (a+p-i)+r=a+p by unfold r; omega]
    rw [he,norm_mul,norm_mul,norm_pow u p,norm_pow _ r,pow_mul,pow_add]
    have h₀ : 0 ≤ c := by linarith
    have hr : r ≤ i := min_le_left _ _
    have h₁ : 1 ≤ c^3 := one_le_pow₀ hc
    gcongr
    exact (pow_le_pow_left₀ (norm_nonneg _) hu'' _).trans (pow_le_pow_right₀ h₁ hr)
  rw [norm_mul,Complex.norm_natCast]
  apply mul_le_mul hv _ (by positivity) (by have : 0 ≤ c := (by linarith); positivity)
  have he : (a+p).choose i ≤ 2^(a+p) := by
    by_cases hi : i ≤ a+p
    · rw [← Nat.sum_range_choose (a+p)]
      exact Finset.single_le_sum (f:=fun t => (a+p).choose t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _
  exact_mod_cast he

theorem jet_bound {i j a b A k l : ℕ} {u v e : ℂ} {c : ℝ} {L : R₂}
    (hc : 1 ≤ c) (hu : u ≠ 0) (hv : v ≠ 0)
    (hu' : ‖u‖ ≤ c^3) (hu'' : ‖u⁻¹‖ ≤ c^3) (hv' : ‖v‖ ≤ c^3) (hv'' : ‖v⁻¹‖ ≤ c^3)
    (hij : i+j ≤ 4*k) (hab : a+b ≤ A)
    (hl : Bound L k l) {Q : ℕ} (he : ‖e*u^a*v^b‖ ≤ c^(32*Q)) :
    ‖e*jet i j u v ((C X)^a * X^b * L)‖ ≤
      l * (c^(32*Q)*c^(18*k)*2^(A+2*k)) := by
  have hc' : 0 ≤ c := by linarith
  rw [expand,jet_sum,mul_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show (bheight L:ℝ) ≤ l by exact_mod_cast hl.size) (by positivity))
  rw [bheight_sum,Finset.sum_mul]
  refine sum_le_sum fun p hp => ?_
  have h₁ := (le_natDegree_of_ne_zero (mem_bsupport.mp hp)).trans (hl.inner _)
  have h₂ : p.2 ≤ k := by
    by_contra! h
    exact mem_bsupport.mp hp (by rw [coeff_eq_zero_of_natDegree_lt (hl.outer.trans_lt h),coeff_zero])
  rw [jet_const,mono_jet,norm_mul,norm_mul,norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul (one_power hc hu hu' hu'' a p.1 i)
      (one_power hc hv hv' hv'' b p.2 j) (norm_nonneg _) (by positivity))
    (norm_nonneg _)) (norm_nonneg _))
  calc
    _ = ‖((L.coeff p.2).coeff p.1:ℂ)‖ *
        (‖e*u^a*v^b‖ * c^(3*(p.1+i)+3*(p.2+j)) * 2^((a+p.1)+(b+p.2))) := by
        rw [norm_mul,norm_mul,pow_add,pow_add]; ring
    _ ≤ _ := by
      gcongr _ * (?_ * c^?_ * (2:ℝ)^?_) <;> first | omega | linarith

end Dn.Box
end
end

/-! Dn.DirectValue -/
section
/-! All four sign choices obey the same archimedean estimate. -/
noncomputable section
namespace Dn.Box
open Polynomial Sylvester Jet Finset ConjugateInt
local notation "R₂" => (ℤ[X])[X]

variable {Q k l i j : ℕ} {a b c d n x y z s t : R}

def factor (a b x y z : R) (U V : ℂ) (p : Idx Q) :=
  (inc a*inc z-inc x*U)^(2*p.1.val) * (inc b*inc z-inc y*V)^(2*p.2.val)

def shifted (i j : ℕ) (P : Idx Q → R₂) (p : Idx Q) :=
  (C X)^(2*i*p.1.val)*X^(2*j*p.2.val)*P p

theorem exponents (i j : ℕ) (p : Idx Q) :
    2*i*p.1.val+2*j*p.2.val ≤ 2*(i+j)*Q := by
  rw [mul_add,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ p.1.isLt))
    (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ p.2.isLt))

theorem shifted_bound (P : Idx Q → R₂) (hl : ∀ p, Bound (P p) k l) (i j : ℕ) (p : Idx Q) :
    Bound (shifted i j P p) (2*(i+j)*Q+k) l := by
  have pow {G : R₂} (h : Bound G 1 1) (m : ℕ) : Bound (G^m) m 1 := by
    induction m with
    | zero => simpa using Bound.nat 1
    | succ m ih => rw [pow_succ]; simpa using ih.mul h
  exact (((pow Bound.x _).mul (pow Bound.y _)).mul (hl p)).mono
    (Nat.add_le_add_right (exponents i j p) k) (by simp)

theorem factor_bound {U V u v : ℂ} (hc : 1 ≤ ‖inc c‖)
    (hu : ‖(inc a*inc z-inc x*U)*u^i‖ ≤ ‖inc c‖^8) (hv : ‖(inc b*inc z-inc y*V)*v^j‖ ≤ ‖inc c‖^8)
    (p : Idx Q) :
    ‖factor a b x y z U V p * u^(2*i*p.1.val) * v^(2*j*p.2.val)‖ ≤ ‖inc c‖^(32*Q) := by
  have he (r : ℂ) (i : ℕ) (p : Fin (Q+1)) :
      r^(2*i*p.val) = (r^i)^(2*p.val) := by rw [← pow_mul]; ring_nf
  rw [factor,he u,he v,mul_right_comm _ _ ((u^i)^(2*p.1.val)),←mul_pow,mul_assoc,
    ←mul_pow,norm_mul,norm_pow,norm_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu _) (pow_le_pow_left₀
    (norm_nonneg _) hv _) (by positivity) (pow_nonneg (by positivity) _)).trans (by
      rw [← pow_mul,← pow_mul,← pow_add]
      exact pow_le_pow_right₀ hc (by omega))

end Dn.Box
end
end

end

section

open D18 (R)
open D18.Translate (inc discrete)

/-! Dn.DirectInt -/
section
/-! Arithmetic of the direct auxiliary sum. The rows have large order
at (1,1) and integral jet values after scaling. Combining them with
the four radical components preserves that integrality simultaneously
for all choices of signs. -/
noncomputable section
namespace Dn.Box
open Polynomial Sylvester Finset ConjugateInt
local notation "R₂" => (ℤ[X])[X]

private theorem weighted_jets {α β : Type} [Fintype α] [Fintype β]
    (M : α → β → ℤ) (w : β → ℂ) (P : α → R₂) (i j : ℕ) (u v N D : ℂ) :
    (∑ q, w q * (N * jet i j u v (∑ p, C (C (M p q)) * P p) / D)) =
      N * (∑ p, (∑ q, (M p q:ℂ) * w q) * jet i j u v (P p)) / D := by
  simp only [jet_sum, jet_const, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

private theorem split_coeff (x : R) :
    inc x = (x.re : ℂ) + inc ⟨0,1⟩ * (x.im : ℂ) := by
  rw [← map_intCast inc x.re,← map_intCast inc x.im,← map_mul,← map_add]
  congr 1
  apply D18.R.ext <;> simp

private theorem projected_integral {Q k A i j : ℕ} {a b c d n x y z s t : R}
    (hn : n ≠ 0) (hc : c ≠ 0)
    (hs : s^2=a*c+n) (ht : t^2=b*c+n) (hk : 0<k) (hij : i+j ≤ 4*k)
    (P : Idx Q → R₂) (hd : ∀ i, (P i).natDegree ≤ A)
    (hd' : ∀ i j, ((P i).coeff j).natDegree ≤ A)
    (M : Idx Q → Row Q → ℤ)
    (ho : ∀ j : Row Q, HasOrder X (100*k) (translate (RingHom.id ℤ) 1 1
      (∑ i, C (C (M i j)) * P i))) :
    IntegralFamily (a*c) (b*c) (fun U V => (inc n)^(2*A) *
      (∑ p : Idx Q, (∑ q, (M p q:ℂ) * Anchor.values d (Anchor.E a x z U) (Anchor.E b y z V) q) *
        jet i j (u n s U) (v n t V) (P p)) / (inc c)^(40*k)) := by
  let T (q : Row Q) := ∑ p, C (C (M p q)) * P p
  let w (U V : ℂ) (q : Row Q) :=
    Anchor.values d (Anchor.E a x z U) (Anchor.E b y z V) q
  let F (q : Row Q) (U V : ℂ) :=
    w U V q * ((inc n)^(2*A) * jet i j (u n s U) (v n t V) (T q) / (inc c)^(40*k))
  have hf (q : Row Q) : IntegralFamily (a*c) (b*c) (F q) := by
    have h₁ : (T q).natDegree ≤ A := by
      apply natDegree_sum_le_of_forall_le
      intro p _
      exact (natDegree_C_mul_le _ _).trans (hd p)
    have h₂ : ∀ l, ((T q).coeff l).natDegree ≤ A := by
      intro l
      unfold T
      rw [(dnCompat% finset_sum_coeff finsetSum_coeff)]
      apply natDegree_sum_le_of_forall_le
      intro p _
      rw [coeff_C_mul]
      exact (natDegree_C_mul_le _ _).trans (hd' p l)
    exact (Anchor.values_integral a b c d x y z q).mul
      (jet_integral hn hc hs ht hk hij (ho q) h₁ h₂)
  apply (IntegralFamily.sum univ F (fun q _ => hf q)).congr
  intro U V hu hv
  dsimp only [F,T]
  rw [weighted_jets]

theorem integral {Q k A i j : ℕ} {a b c d n x y z s t : R}
    (hac : ‖inc a‖ ≤ ‖inc c‖) (hbc : ‖inc b‖ ≤ ‖inc c‖)
    (hc : 3 ≤ ‖inc c‖) (hn : n ≠ 0) (hnc : ‖inc n‖ ≤ ‖inc c‖)
    (hx : x^2=a*d+n) (hy : y^2=b*d+n) (hz : z^2=c*d+n)
    (hs : s^2=a*c+n) (ht : t^2=b*c+n) (hk : 0<k) (hij : i+j ≤ 4*k)
    (P : Idx Q → R₂) (hd : ∀ i, (P i).natDegree ≤ A)
    (hd' : ∀ i j, ((P i).coeff j).natDegree ≤ A)
    (ho₁ : ∀ j : Row Q, HasOrder X (100*k) (translate (RingHom.id ℤ) 1 1
      (∑ i, C (C (Anchor.matrix a b c n i j).re) * P i)))
    (ho₂ : ∀ j : Row Q, HasOrder X (100*k) (translate (RingHom.id ℤ) 1 1
      (∑ i, C (C (Anchor.matrix a b c n i j).im) * P i))) :
    IntegralFamily (a*c) (b*c) (fun U V => (inc n)^(2*A) *
      (∑ p : Idx Q, factor a b x y z U V p *
        jet i j (u n s U) (v n t V) (P p)) / (inc c)^(40*k)) := by
  have hc' : c ≠ 0 := by
    intro he
    rw [he,map_zero,norm_zero] at hc
    norm_num at hc
  have h₁ := projected_integral (d:=d) (x:=x) (y:=y) (z:=z) hn hc' hs ht hk hij P hd hd'
    (fun p q => (Anchor.matrix a b c n p q).re) ho₁
  have h₂ := projected_integral (d:=d) (x:=x) (y:=y) (z:=z) hn hc' hs ht hk hij P hd hd'
    (fun p q => (Anchor.matrix a b c n p q).im) ho₂
  apply (h₁.add ((IntegralFamily.const ⟨0,1⟩).mul h₂)).congr
  intro U V hu hv
  rw [map_mul] at hu hv
  have he (p : Idx Q) :
      factor a b x y z U V p = ∑ q, inc (Anchor.matrix a b c n p q) *
        Anchor.values d (Anchor.E a x z U) (Anchor.E b y z V) q :=
    Anchor.matrix_eval hac hbc hc hnc hx hy hz hu hv p
  have hsplit (p : Idx Q) (q : Row Q) := split_coeff (Anchor.matrix a b c n p q)
  simp only [he, hsplit, add_mul, mul_assoc, sum_add_distrib, ← Finset.mul_sum]
  ring

end Dn.Box
end
end

/-! Simultaneous vanishing at the two centers. -/
noncomputable section
namespace Dn.Box
open Polynomial Sylvester Jet Finset ConjugateInt
open D18 (R)
open D18.Translate (inc inc_norm discrete)
open D18.Uniform (Regime)
local notation "R₂" => (ℤ[X])[X]

private theorem small_value {n : R} (p : Regime n) {x y z : R}
    (hc : 3 ≤ ‖inc p.c‖)
    {Q l : ℕ} (P : Idx Q → R₂) (hl : ∀ t, Bound (P t) p.k l)
    (hcost : Cheap n p.c (Fintype.card (Idx Q)) Q (2*(p.x.i+p.y.i)*Q) p.k l)
    {d f : ℕ} (hdf : d+f ≤ 4*p.k) (U V : ℂ)
    (hx : let r := u n p.x.t U
          r ≠ 0 ∧ ‖r‖ ≤ ‖inc p.c‖^3 ∧ ‖r⁻¹‖ ≤ ‖inc p.c‖^3 ∧ inc p.a*inc z-inc x*U ≠ 0 ∧
            ‖(inc p.a*inc z-inc x*U)*r^p.x.i‖ ≤ ‖inc p.c‖^8)
    (hy : let r := v n p.y.t V
          r ≠ 0 ∧ ‖r‖ ≤ ‖inc p.c‖^3 ∧ ‖r⁻¹‖ ≤ ‖inc p.c‖^3 ∧ inc p.b*inc z-inc y*V ≠ 0 ∧
            ‖(inc p.b*inc z-inc y*V)*r^p.y.i‖ ≤ ‖inc p.c‖^8) :
    ‖(inc n)^(2*(2*(p.x.i+p.y.i)*Q+p.k)) *
      (∑ t, factor p.a p.b x y z U V t *
        jet d f (u n p.x.t U) (v n p.y.t V) (shifted p.x.i p.y.i P t)) /
          (inc p.c)^(40*p.k)‖ < 1/10 := by
  obtain ⟨hu,hu',hu'',_,hu₀⟩ := hx
  obtain ⟨hv,hv',hv'',_,hv₀⟩ := hy
  have hc' : (1:ℝ) ≤ ‖inc p.c‖ := by linarith
  rw [norm_div,norm_mul,norm_pow,norm_pow]
  apply lt_of_le_of_lt _ hcost
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact sum_le_sum fun t _ => jet_bound hc' hu hv hu' hu'' hv' hv'' hdf
    (exponents p.x.i p.y.i t) (hl t) (factor_bound hc' hu₀ hv₀ t)

theorem vanishing {n : R} (p : Regime n) (hc : 3 ≤ ‖inc p.c‖) (hnc : ‖inc n‖ ≤ ‖inc p.c‖)
    {Q l : ℕ} (P : Idx Q → R₂) (hl : ∀ t, Bound (P t) p.k l) (hk : 0 < p.k)
    (hcost : Cheap n p.c (Fintype.card (Idx Q)) Q (2*(p.x.i+p.y.i)*Q) p.k l)
    (ho₁ : ∀ w : Row Q, HasOrder X (100*p.k) (translate (RingHom.id ℤ) 1 1
      (∑ t, C (C (Anchor.matrix p.a p.b p.c n t w).re) * shifted p.x.i p.y.i P t)))
    (ho₂ : ∀ w : Row Q, HasOrder X (100*p.k) (translate (RingHom.id ℤ) 1 1
      (∑ t, C (C (Anchor.matrix p.a p.b p.c n t w).im) * shifted p.x.i p.y.i P t))) :
    ∃ e : Idx Q → ℂ, (∀ t, e t ≠ 0) ∧
      HasOrder X (4*p.k) (∑ t, C (C (e t)) * translate (Int.castRingHom ℂ)
        p.x.u p.y.u (shifted p.x.i p.y.i P t)) := by
  obtain ⟨⟨ha,hb,hc₀,_,_,hac',_,hbc',_,_⟩,_,_,had,_,hbd,z,hz⟩ := p.quad
  have hac : ‖inc p.a‖ ≤ ‖inc p.c‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [inc_norm, inc_norm]
    exact_mod_cast p.sorted.1.trans p.sorted.2.1
  have hbc : ‖inc p.b‖ ≤ ‖inc p.c‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [inc_norm, inc_norm]
    exact_mod_cast p.sorted.2.1
  have hz' : z^2 = p.c*p.d+n := by rw [sq,hz]
  obtain ⟨x,hx,h₁⟩ := Anchor.arch p ha hac hac' had hz' p.x
  obtain ⟨y,hy,h₂⟩ := Anchor.arch p hb hbc hbc' hbd hz' p.y
  have hs : p.x.t^2 = p.a*p.c+n := by rw [sq,p.x.root]
  have ht : p.y.t^2 = p.b*p.c+n := by rw [sq,p.y.root]
  have hU : p.x.r^2 = inc (p.a*p.c) := by rw [sq,p.x.radical]
  have hV : p.y.r^2 = inc (p.b*p.c) := by rw [sq,p.y.radical]
  let e : Idx Q → ℂ := factor p.a p.b x y z p.x.r p.y.r
  refine ⟨e,fun t => mul_ne_zero (pow_ne_zero _ (h₁ _ hU).2.2.2.1)
    (pow_ne_zero _ (h₂ _ hV).2.2.2.1),?_⟩
  apply hasOrder_iff_coeff.mpr
  intro d f hdf
  have hd := shifted_bound P hl p.x.i p.y.i
  have hi := integral hac hbc hc p.nonzero hnc hx hy hz' hs ht hk hdf.le
    (shifted p.x.i p.y.i P) (fun t => (hd t).outer) (fun t => (hd t).inner) ho₁ ho₂
  have he := hi.zero_of_small (fun U V hU' hV' =>
    small_value p hc P hl hcost hdf.le U V (h₁ U hU') (h₂ V hV')) _ _ hU hV
  have hn' : inc n ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (discrete p.nonzero))
  have hc' : inc p.c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (discrete hc₀))
  rw [_root_.div_eq_zero_iff, mul_eq_zero] at he
  have he' := (he.resolve_right (pow_ne_zero _ hc')).resolve_left (pow_ne_zero _ hn')
  have he₁ : u n p.x.t p.x.r = p.x.u := p.x.coord.symm
  have he₂ : v n p.y.t p.y.r = p.y.u := p.y.coord.symm
  rw [he₁,he₂] at he'
  simp only [(dnCompat% finset_sum_coeff finsetSum_coeff),coeff_C_mul]
  exact he'

end Dn.Box
end

end

section

/-! ### Explicit choices for the sparse auxiliary polynomial estimates -/
noncomputable section
namespace D18.Uniform.Regime
open Translate Real Dn
variable {n : R} (p : Regime n)

def numQ : ℕ := 10^8
def numN : ℕ := (numQ+1)^2
def numD : ℕ := 10^20
def numL : ℕ := 10^70
def numA := 2*(p.x.i+p.y.i)*numQ
def numB := ⌈exp (10^100*p.U/p.k)⌉₊
def numl := 4*numN*(p.k+1)^4*⌈‖inc p.c‖^(100*numQ)⌉₊*2^(p.numA+2*p.k)

set_option exponentiation.threshold 1024 in
theorem numK : 10^200 ≤ p.k := by
  have h : 10^210 ≤ p.J :=
    (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 210 ≤ 500)).trans p.minOrder
  rw [p.orders] at h
  norm_num at h ⊢
  omega

theorem numK_pos : 0 < p.k := lt_of_lt_of_le (by norm_num) p.numK

theorem numA_le : (p.numA:ℝ) ≤ 10^9*p.m := by
  unfold numA numQ
  push_cast
  linarith only [p.x.range.1,p.x.range.2,p.y.range.2,Nat.cast_nonneg (α := ℝ) p.x.i]

theorem numU : 10^100 ≤ p.U ∧ p.m ≤ p.U ∧ p.H ≤ p.U := by
  have hp := p.J_pos.trans_le p.J_le
  have h := mul_lt_mul_of_pos_left p.one hp
  unfold U
  constructor
  · linarith only [h,hp,p.H_big]
  constructor <;> linarith only [h,hp,p.H_big]

theorem numSaving : 10^200*p.U < p.k*p.H := by
  have h := p.saving
  rw [p.orders] at h
  push_cast at h
  change 10^490*p.U < 100*(p.k:ℝ)*p.H at h
  linarith only [h,p.numU.1]

private theorem ceil_exp_est {x : ℝ} (hx : 1 ≤ x) :
    (⌈exp x⌉₊:ℝ) ≤ exp (2*x) := by
  have h₂ : 2 ≤ exp x := by linarith only [hx, Real.add_one_le_exp x]
  rw [two_mul,exp_add]
  have h := Nat.ceil_lt_add_one (exp_pos x).le
  nlinarith only [h,h₂]

private theorem numB_scale : 1 ≤ 10^100*p.U/p.k := by
  rw [le_div_iff₀ (by exact_mod_cast p.numK_pos : (0:ℝ) < p.k)]
  linarith only [p.k_le,p.J_le_U,p.numU.1]

theorem numB_pos : 2 ≤ p.numB := by
  suffices (2:ℝ) ≤ p.numB by exact_mod_cast this
  unfold numB
  refine le_trans ?_ (Nat.le_ceil _)
  linarith only [p.numB_scale, Real.add_one_le_exp (10^100*p.U/p.k)]

theorem numRoots :
    (p.numB:ℝ)^(32*numD^2) < min ‖p.x.u‖ ‖p.y.u‖ - 1 := by
  have hk : (0:ℝ) < p.k := by exact_mod_cast p.numK_pos
  have hb : (p.numB:ℝ)^(32*numD^2) ≤ exp (p.H/4) := by
    refine (pow_le_pow_left₀ (by positivity) (ceil_exp_est p.numB_scale) _).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    unfold numD
    push_cast
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hk]
    linarith only [p.numSaving,p.numU.1]
  have hh : exp (p.H/4) + 1 < exp (p.H/2) := by
    rw [show p.H/2 = p.H/4+p.H/4 by ring,exp_add]
    have h : 3 ≤ exp (p.H/4) := by linarith only [p.H_big,Real.add_one_le_exp (p.H/4)]
    nlinarith only [h]
  have hl (x : ℂ) (hx : p.H/2 ≤ Real.log ‖x‖) : exp (p.H/2) ≤ ‖x‖ := by
    have h : 0 < ‖x‖ := (norm_nonneg _).lt_of_ne (by
      intro he
      rw [← he,Real.log_zero] at hx
      linarith only [hx,p.H_big])
    exact (Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log h)
  exact lt_sub_iff_add_lt.mpr ((add_le_add_right hb 1).trans_lt
    (hh.trans_le (le_min (hl _ p.x.lo) (hl _ p.y.lo))))

private theorem two_pow_exp (m : ℕ) : (2:ℝ)^m ≤ exp m := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (show (2:ℝ) ≤ exp 1 by linarith only [Real.add_one_le_exp 1]) m
  rw [← Real.exp_nat_mul,mul_one] at h
  exact h

theorem numl_le : (p.numl:ℝ) ≤ exp (10^20*p.U) := by
  have hn : (4:ℝ)*numN ≤ exp p.U := by
    unfold numN numQ
    push_cast
    linarith only [p.numU.1,Real.add_one_le_exp p.U]
  have hk : (p.k:ℝ)+1 ≤ exp p.U := by
    linarith only [p.k_le,p.J_le_U,Real.add_one_le_exp p.U]
  have hc : (⌈‖inc p.c‖^(100*numQ)⌉₊:ℝ) ≤ exp (2*((↑(100*numQ : ℕ):ℝ)*p.H)) := by
    rw [p.H_eq,← exp_nat_mul]
    apply ceil_exp_est
    unfold numQ
    push_cast
    linarith only [p.H_big]
  unfold numl
  push_cast
  calc
    _ ≤ exp p.U*(exp p.U)^4*exp (2*((↑(100*numQ : ℕ):ℝ)*p.H))*exp (↑(p.numA+2*p.k : ℕ)) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul hn (pow_le_pow_left₀ (by positivity) hk _)
          (by positivity) (by positivity)) hc (by positivity) (by positivity))
        (two_pow_exp _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
      unfold numQ
      push_cast
      linarith only [p.numU.1,p.numU.2.1,p.numU.2.2,p.numA_le,p.k_le,p.J_le_U]

theorem numCheap : Box.Cheap n p.c numN numQ p.numA p.k p.numl := by
  have hn : (numN:ℝ) ≤ exp p.U := by
    unfold numN numQ
    push_cast
    linarith only [p.numU.1,Real.add_one_le_exp p.U]
  have ht : (10:ℝ) ≤ exp p.U := by linarith only [p.numU.1,Real.add_one_le_exp p.U]
  have hz : ‖inc n‖ ≤ exp p.L := by linarith only [p.L_le]
  have hc : 0 < ‖inc p.c‖ := p.H_eq.symm ▸ exp_pos p.H
  have hp := two_pow_exp (p.numA+2*p.k)
  unfold Box.Cheap
  rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul]
  calc
    _ ≤ exp p.L ^ (2*(p.numA+p.k)) * (exp p.U * (exp (10^20*p.U) *
         (‖inc p.c‖^(32*numQ)*‖inc p.c‖^(18*p.k)*exp (↑(p.numA+2*p.k : ℕ))))) * exp p.U := by
       have hl := p.numl_le
       gcongr
    _ < _ := by
      rw [p.H_eq,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,
        ← exp_add,← exp_add,← exp_add,← exp_add,← exp_add,← exp_add,exp_lt_exp]
      unfold numQ
      push_cast
      have hA := mul_le_mul_of_nonneg_right p.numA_le (by linarith only [p.one] : 0 ≤ p.L)
      have hk := mul_le_mul_of_nonneg_right (p.k_le.trans p.J_le)
        (by linarith only [p.one] : 0 ≤ p.L)
      have he : p.m*p.L ≤ p.U := by unfold U; linarith only [p.H_big]
      linarith only [hA,hk,he,p.numU.1,p.numU.2.1,p.numU.2.2,p.numA_le,p.k_le,p.J_le_U,p.numSaving]

end D18.Uniform.Regime
end

end

section

noncomputable section
namespace D18.Uniform.Regime
open Translate Real Dn
variable {n : R} (p : Regime n)
theorem numl_pos : 1 ≤ p.numl := by
  have hc : 0 < ‖inc p.c‖ := by rw [p.H_eq]; exact exp_pos _
  unfold numl numN numQ
  change 0 < _
  positivity

private theorem numExp {m x : ℕ} (hm : m ≤ numN) (hx : (x:ℝ) ≤ exp (4*p.U)) :
    m*(x^m*(2^(8*p.k)*p.numl)) ≤ p.numB^p.k := by
  have hm' : (m:ℝ) ≤ 10^17 := by
    exact_mod_cast hm.trans (show numN ≤ 10^17 by norm_num [numN,numQ])
  have he : (m:ℝ) ≤ exp p.U := by
    linarith only [hm',p.numU.1,Real.add_one_le_exp p.U]
  have hB : exp (10^100*p.U/p.k) ≤ (p.numB:ℝ) := Nat.le_ceil _
  have ht : (2:ℝ)^(8*p.k) ≤ exp (↑(8*p.k : ℕ)) := by
    rw [← mul_one (↑(8*p.k : ℕ) : ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
  have hl := p.numl_le
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ exp p.U*((exp (4*p.U))^m*(exp (↑(8*p.k : ℕ))*exp (10^20*p.U))) := by gcongr
    _ ≤ exp (10^100*p.U/p.k)^p.k := by
      rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp,
        mul_div_cancel₀ _ (by exact_mod_cast p.numK_pos.ne' : (p.k:ℝ) ≠ 0)]
      push_cast
      have hh := mul_le_mul_of_nonneg_right hm' (by linarith only [p.numU.1] : 0 ≤ p.U)
      linarith only [hh,p.k_le,p.J_le_U,p.numU.1]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hB _

private theorem numExp_lit {m : ℕ} (hm : m ≤ numN) :
    (m:ℝ) ≤ p.U ∧ (10^90:ℝ)*(p.U+1) ≤ exp (2*p.U) := by
  have hm' : (m:ℝ) ≤ 10^17 := by
    exact_mod_cast hm.trans (show numN ≤ 10^17 by norm_num [numN,numQ])
  constructor
  · linarith only [hm',p.numU.1]
  rw [two_mul,exp_add]
  have h := Real.add_one_le_exp p.U
  exact mul_le_mul (by linarith only [p.numU.1,h]) h
    (by linarith only [p.numU.1]) (by positivity)

private theorem numEuler {m : ℕ} (hm : m ≤ numN) :
    (Euler.eulerCost (p.numA+p.k+1) p.numA p.k m : ℝ) ≤ exp (4*p.U) := by
  have hh := p.numExp_lit hm
  have he : (10^15:ℝ)*(p.U+1) ≤ exp (2*p.U) := by linarith only [hh.2,p.numU.1]
  have h₁ : (p.numA:ℝ)+p.k+1+1+1 ≤ exp (2*p.U) := by
    linarith only [p.numA_le,p.numU.1,p.numU.2.1,p.k_le,p.J_le_U,he]
  have h₂ : (p.numA:ℝ)+p.k+m+1 ≤ exp (2*p.U) := by
    linarith only [p.numA_le,p.numU.1,p.numU.2.1,p.k_le,p.J_le_U,he,hh.1]
  unfold Euler.eulerCost
  push_cast
  rw [show 4*p.U = 2*p.U+2*p.U by ring, Real.exp_add]
  refine le_trans ?_ (mul_le_mul h₁ h₂ ?_ (Real.exp_pos _).le)
  linarith only [Nat.cast_nonneg (α := ℝ) p.numA,Nat.cast_nonneg (α := ℝ) p.k,
    Nat.cast_nonneg (α := ℝ) m]
  linarith only [Nat.cast_nonneg (α := ℝ) p.numA,Nat.cast_nonneg (α := ℝ) p.k,
    Nat.cast_nonneg (α := ℝ) m]

private theorem numCost {m : ℕ} (hm : m ≤ numN) :
    (Jet.cost m numD 1 p.k p.numA : ℝ) ≤ exp (4*p.U) := by
  have hh := p.numExp_lit hm
  apply le_trans _ (exp_le_exp.mpr (show 2*p.U ≤ 4*p.U by linarith only [p.numU.1]))
  apply le_trans _ hh.2
  unfold Jet.cost numD
  push_cast
  linarith only [hh.1,p.numA_le,p.numU.2.1,p.k_le,p.J_le_U,p.numU.1]

private theorem numSizes {m : ℕ} (hm : m ≤ numN) : m*(2*numD+4) ≤ p.k ∧ 2*numD*m ≤ p.k := by
  have hh := p.numK
  unfold numN numQ at hm
  unfold numD
  norm_num at hm hh ⊢
  omega

private theorem numGap {m : ℕ} (hm : m ≤ numN) :
    Curve.spread numD (Curve.degCost m numD p.k) ≤ numL*p.k := by
  have hh := p.numSizes hm
  have h₁ : Curve.degCost m numD p.k ≤ numN*(p.k+p.k) :=
    Nat.mul_le_mul hm (Nat.add_le_add_left hh.1 _)
  have hk := p.numK
  unfold Curve.spread numD numL
  unfold numN numQ numD at h₁
  norm_num at h₁ hk ⊢
  omega

private theorem numHeight {m : ℕ} (hm : m ≤ numN) :
    (m*(Euler.eulerCost (p.numA+p.k+1) p.numA p.k m ^ m * p.numl))^m ≤ p.numB^((numN+1)*p.k) := by
  have h := p.numExp hm (p.numEuler hm)
  have hl : p.numl ≤ 2^(8*p.k)*p.numl := Nat.le_mul_of_pos_left _ (by positivity)
  have hh := Nat.mul_le_mul_left m (Nat.mul_le_mul_left
    (Euler.eulerCost (p.numA+p.k+1) p.numA p.k m ^m) hl)
  refine (Nat.pow_le_pow_left (hh.trans h) m).trans ?_
  rw [← pow_mul,mul_comm p.k]
  exact Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) p.numB_pos)
    (Nat.mul_le_mul_right _ (hm.trans (Nat.le_succ _)))

private theorem numCost_b {m k A B : ℕ} (hb : 2 ≤ B) :
    Jet.cost m numD (B^numD) k A ≤ B^(2*numD) * Jet.cost m numD 1 k A := by
  have h : 1 ≤ B^(2*numD) := Nat.one_le_pow _ _ (by omega)
  unfold Jet.cost
  rw [mul_add _ _ 1,mul_one,mul_one,mul_pow,← pow_mul,mul_comm numD 2]
  apply Nat.add_le_add _ h
  exact le_of_eq (by ring)

private theorem numSmall {m : ℕ} (hm : m ≤ numN) :
    expense m numD (p.numB^numD) p.k (2^(8*p.k)*p.numl) p.numA <
    (p.numB^(32*numD^2))^p.k := by
  have hh := p.numExp hm (p.numCost hm)
  have hc := numCost_b (m:=m) (k:=p.k) (A:=p.numA) p.numB_pos
  have he : m*(Jet.cost m numD (p.numB^numD) p.k p.numA ^ m * (2^(8*p.k)*p.numl))
      ≤ p.numB^(2*numD*m+p.k) := by
    refine (Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc m))).trans ?_
    rw [mul_pow,pow_add,pow_mul _ _ m]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left ((p.numB^(2*numD))^m) hh)
  unfold expense
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left he m) numD)) ?_
  rw [← pow_mul,← pow_mul,← pow_mul,←pow_add,← pow_mul]
  apply Nat.pow_lt_pow_right p.numB_pos
  have hs := p.numSizes hm
  have h₁ := Nat.mul_le_mul_left numD (Nat.mul_le_mul hm (Nat.add_le_add_left hs.1 p.k))
  have h₂ := Nat.mul_le_mul_right numD (Nat.mul_le_mul (Nat.add_le_add_right hs.2 p.k) hm)
  rw [← Nat.mul_assoc _ m numD]
  refine lt_of_le_of_lt (Nat.add_le_add h₁ h₂) ?_
  unfold numD numN numQ
  linarith only [p.numK_pos]

theorem numBudget : Curve.Budget numN p.k p.numA p.numl numL p.numB numD where
  positive := p.numB_pos
  degree := by norm_num [numD,numN,numQ]
  size := le_trans (by norm_num [numN,numQ]) p.numK
  scale := p.numK_pos
  coeff := p.numl_pos
  wide := by norm_num [numL]
  gap := fun _ h => p.numGap h
  height := fun _ h => p.numHeight h
  small := fun _ h => p.numSmall h

end D18.Uniform.Regime
end

end

section

/-! The integer coefficient system over the two coordinates of the ring.
The Boolean index selects the real or the radical coefficient. -/
noncomputable section
namespace D18.Uniform.Regime
open Dn Dn.Box Dn.Jet Dn.Sylvester Polynomial Translate
variable {n : R} (p : Regime n)

theorem index_separation : numL * p.k < min p.x.i p.y.i := by
  have hh := p.sep
  rw [p.orders] at hh
  push_cast at hh
  have h : (numL:ℝ) * p.k < p.m/8 := by
    unfold numL
    push_cast
    linarith only [hh,Nat.cast_nonneg (α := ℝ) p.k]
  exact lt_min (by exact_mod_cast h.trans_le p.x.range.1)
    (by exact_mod_cast h.trans_le p.y.range.1)

theorem numCard : Fintype.card (Idx numQ) = numN := by
  simp only [Idx, Fintype.card_prod, Fintype.card_fin, numN, sq]

private def coordMatrix {Q : ℕ} (i : Idx Q) (w : Bool × Box.Row Q) : ℤ :=
  let v := Anchor.matrix p.a p.b p.c n i w.2
  if w.1 then v.re else v.im

private theorem coordBound {Q : ℕ} (i : Idx Q) (w : Bool × Box.Row Q) :
    |p.coordMatrix i w| ≤ (⌈‖inc p.c‖^(100*Q)⌉₊:ℤ) := by
  obtain ⟨_,hc,hnc⟩ := Anchor.growth p
  have h := AuxLinear.coordinate_bounds (Anchor.matrix_bound p.le_c.1 p.le_c.2
    (by linarith) hnc i w.2)
  apply le_trans _ (Int.ofNat_le.mpr (Nat.floor_le_ceil _))
  unfold coordMatrix
  dsimp only
  split
  · exact h.1
  · exact h.2

/-- Nonzero auxiliary polynomials of bounded degree and size,
with all required low coefficients zero in both coordinates. -/
theorem auxiliary :
    ∃ P : Idx numQ → (ℤ[X])[X], (∃ i, P i ≠ 0) ∧
      (∀ i, Bound (P i) p.k p.numl) ∧
      ∀ w : Bool × Box.Row numQ, HasOrder X (100*p.k) (translate (RingHom.id ℤ) 1 1
        (∑ i, C (C (p.coordMatrix i w)) *
          ((C X)^(2*p.x.i*i.1.val)*X^(2*p.y.i*i.2.val)*P i))) := by
  have hc : 1 ≤ ‖inc p.c‖ := discrete p.quad.1.2.2.1
  have hH : 1 ≤ ⌈‖inc p.c‖^(100*numQ)⌉₊ :=
    Nat.ceil_pos.mpr (pow_pos (zero_lt_one.trans_le hc) _)
  have he (t : Idx numQ) : 2*p.x.i*t.1.val+2*p.y.i*t.2.val ≤ p.numA := by
    unfold numA
    rw [mul_add,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ t.1.isLt))
      (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ t.2.isLt))
  have hs := Box.select (Q := numQ) le_rfl p.numK_pos hH
    (fun t => 2*p.x.i*t.1.val) (fun t => 2*p.y.i*t.2.val) he p.coordMatrix p.coordBound
  rw [numCard] at hs
  exact hs

end D18.Uniform.Regime
end

end

section

/-! ## Unconditional uniform power bound

The direct auxiliary family uses integer polynomials and the two
coordinates of the coefficient equations separately. Its high vanishing
order contradicts the sparse polynomial estimate. This argument excludes
the input to the earlier construction interface independently of that
interface and of the proposed power bound.
-/
noncomputable section
namespace D18.Uniform
open Translate Dn
variable {n : R}

/-- The large-height data alone are inconsistent. The two order
estimates below apply to precisely the same translated polynomial. -/
theorem regime_empty (p : Regime n) : False := by
  obtain ⟨hl,hc,hnc⟩ := Anchor.growth p
  obtain ⟨P,hP,hsize,horder⟩ := p.auxiliary
  have cheap := p.numCheap
  have budget := p.numBudget
  rw [← Regime.numCard] at cheap budget
  obtain ⟨e,he,hhigh⟩ := Box.vanishing p (by linarith only [hc]) hnc P hsize
    p.numK_pos cheap (fun w => horder (true,w)) (fun w => horder (false,w))
  exact Box.sparse_order (p.hInv hl) p.index_separation budget p.numRoots P e hP he hsize hhigh

/-- The original record has an empty input domain. The independent
contradiction supplies the entire record without any further hypothesis. -/
def construction (p : Regime n) : Construction p :=
  (regime_empty p).elim

theorem construction_exists (p : Regime n) : Nonempty (Construction p) :=
  ⟨construction p⟩

/-- At the integral norm threshold, no auxiliary hypothesis is required. -/
theorem power_bound (hn : n ≠ 0) : PowerBound n (threshold n exponent) exponent :=
  power_of_construction hn construction_exists

/-- Zero is the unique exception, even allowing arbitrary finite choices
of threshold and exponent. -/
theorem power_bound_iff (n : R) : (∃ T M, PowerBound n T M) ↔ n ≠ 0 := by
  constructor
  · rintro ⟨T,M,h⟩ rfl
    exact zero_exception T M h
  · exact fun hn => ⟨_,_,power_bound hn⟩

/-- The sharper version in terms of complex absolute values. -/
theorem power_bound_complex {a b c d : R} (hn : n ≠ 0) (hq : Quad n a b c d)
    (hs : Sorted a b c d) (hc : (3+‖inc n‖)^exponent < ‖inc c‖) :
    ‖inc d‖ ≤ ‖inc c‖^exponent := by
  by_contra! hd
  obtain ⟨p⟩ := regime_of_violation hn hq hs hc hd
  exact regime_empty p

/-- Only the descent and extension estimates remain in the classifier. -/
theorem complete_after_power (n : R) (H N : ℕ)
    (bounds : ResidualInput n →
      DescentBound n exponent H ∧ ExtensionBound n (max (threshold n exponent) H) N) :
    classify n N = some true ↔ HasQuad n := by
  apply complete_from_construction n H N
  exact fun hr => ⟨construction_exists, bounds hr⟩

end D18.Uniform
end

end
