import D18.Domain
import D18.Search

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
