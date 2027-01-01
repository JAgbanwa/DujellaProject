import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases

/-!
# Problem 1.8 over ℤ[√-2]

Write N(x) = x.re² + 2 x.im². Heights in this file are squared moduli.
For every parameter n and k ≥ 1, D18.Subcubic.test_iff decides existence
with N(d)^k N(c) ≤ (N(c)³)^k after sorting. No external estimate is used.
Other unconditional results include D18.Gap.cubic_gap,
D18.Power.center_multiplicative_independence, D18.Four.upper,
D18.Small.extension, D18.conicSearch_iff and D18.outside_residual_iff.

The unrestricted decision theorem D18.complete_with_estimates is conditional.
The general uniform power estimate, descent for arbitrary natural exponents
and effective unit-equation estimate are not proved here. Read the types of
PowerBound, DescentBound, ExtensionBound and Extensions.DivisorBound.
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
    by simp [had, squareB_iff, sab, sac, sbc]⟩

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
