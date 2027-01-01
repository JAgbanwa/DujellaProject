import D18.Basic
import Mathlib.Tactic.FieldSimp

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
