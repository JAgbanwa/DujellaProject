-- Problem 1.7(d), second route. Lean formalization.
-- Lean 4.19.0 with mathlib v4.19.0.
-- This file and its companion duplicate common declarations. Compile separately.
import Std
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring 
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.GCongr
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.Tactic.FinCases

/-! Source module Dn.Basic -/
section
/-! The integer formulation of D(n) used in both parts of the manuscript.
The witnesses for the squares can be zero. Ordering removes all permutations. -/
namespace Dn

def Square (x : Int) : Prop := ∃ r : Int, r ^ 2 = x

structure Quad where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

structure Valid (n : Int) (q : Quad) : Prop where
  pos : 0 < q.a
  ab  : q.a < q.b
  bc  : q.b < q.c
  cd  : q.c < q.d
  sab : Square (q.a * q.b + n)
  sac : Square (q.a * q.c + n)
  sad : Square (q.a * q.d + n)
  sbc : Square (q.b * q.c + n)
  sbd : Square (q.b * q.d + n)
  scd : Square (q.c * q.d + n)

theorem nonsquare_ne_zero {n : Int} (hn : ¬ Square n) : n ≠ 0 := by
  rintro rfl
  exact hn ⟨0, by decide⟩

namespace Valid
variable {n : Int} {q : Quad}
theorem c_three (h : Valid n q) : 3 ≤ q.c := by
  have := h.pos
  have := h.ab
  have := h.bc
  omega

theorem d_four (h : Valid n q) : 4 ≤ q.d := by
  have := h.c_three
  have := h.cd
  omega
end Valid

theorem test_quad : Valid 7 ⟨1,18,29,93⟩ := by
  exact ⟨by decide, by decide, by decide, by decide,
    ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨10, by decide⟩,
    ⟨23, by decide⟩, ⟨41, by decide⟩, ⟨52, by decide⟩⟩

end Dn
end

/-! Source module Dn.Counting -/
section
/-! Exact counting statement, quantifiers and sequence reductions for §§3 and 9. -/
noncomputable section
namespace Dn
open Set Filter

def solutions (n : ℤ) := {q : Quad | Valid n q}
def window (n : ℤ) (N : ℕ) := {q : Quad | Valid n q ∧ q.d ≤ N}
def count (n : ℤ) (N : ℕ) := (window n N).ncard
def BoundedCount (n : ℤ) : Prop := ∃ B : ℕ, ∀ N : ℕ, count n N ≤ B

theorem finite_window (n : ℤ) (N : ℕ) : (window n N).Finite := by
  let I := Icc (1 : ℤ) (N : ℤ)
  have hi : I.Finite := finite_Icc _ _
  let f : ℤ × ℤ × ℤ × ℤ → Quad := fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
  apply ((hi.prod (hi.prod (hi.prod hi))).image f).subset
  rintro q ⟨h, hd⟩
  have ha := h.pos
  have hab := h.ab
  have hbc := h.bc
  have hcd := h.cd
  refine ⟨(q.a,q.b,q.c,q.d), ?_, rfl⟩
  simp only [mem_prod, I, mem_Icc]
  omega

theorem count_mono (n : ℤ) : Monotone (count n) := by
  intro i j hij
  exact ncard_le_ncard (fun _ h => ⟨h.1, le_trans h.2 (Int.ofNat_le.mpr hij)⟩)
    (finite_window n j)

theorem bounded_iff_finite {n : ℤ} : BoundedCount n ↔ (solutions n).Finite := by
  constructor
  · rintro ⟨B,hB⟩
    by_contra hi
    obtain ⟨s,hsub,hs,hcard⟩ := Set.Infinite.exists_subset_ncard_eq hi (B+1)
    obtain ⟨N,hN⟩ := (hs.image fun q => q.d.toNat).bddAbove
    have le : s ⊆ window n N := by
      intro q hq
      exact ⟨hsub hq, Int.toNat_le.mp (hN ⟨q,hq,rfl⟩)⟩
    have hh := (ncard_le_ncard le (finite_window n N)).trans (hB N)
    omega
  · intro h
    exact ⟨_, fun _ => ncard_le_ncard (fun _ hq => hq.1) h⟩

theorem eventually_constant {n : ℤ} (h : BoundedCount n) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M → count n M = (solutions n).ncard := by
  obtain ⟨N,hN⟩ := ((bounded_iff_finite.mp h).image fun q => q.d.toNat).bddAbove
  refine ⟨N, fun M hm => congrArg Set.ncard ?_⟩
  exact Set.Subset.antisymm (fun _ hq => hq.1)
    (fun q hq => ⟨hq, Int.toNat_le.mp (le_trans (hN ⟨q,hq,rfl⟩) hm)⟩)

/-- The only particular integral-point statement used from Siegel's theorem. -/
def CubicFibers (n : ℤ) : Prop :=
  ∀ a b c : ℤ, 0 < a → a < b → b < c →
    {d : ℤ | Square ((a*d+n)*(b*d+n)*(c*d+n))}.Finite

theorem finite_small_c {n : ℤ} (hf : CubicFibers n) (C : ℕ) :
    {q : Quad | Valid n q ∧ q.c ≤ C}.Finite := by
  let s := {p : ℤ × ℤ × ℤ |
    0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 ≤ C}
  let I := Icc 1 (C : ℤ)
  have hi : I.Finite := finite_Icc _ _
  have hs : s.Finite := by
    apply (hi.prod (hi.prod hi)).subset
    rintro ⟨a,b,c⟩ h
    simp only [s, mem_setOf_eq] at h
    simp only [I, mem_prod, mem_Icc]
    omega
  let t (p : ℤ × ℤ × ℤ) :=
    (fun d => Quad.mk p.1 p.2.1 p.2.2 d) ''
      {d | Square ((p.1*d+n)*(p.2.1*d+n)*(p.2.2*d+n))}
  have ht : ∀ p ∈ s, (t p).Finite := by
    intro p hp
    exact (hf _ _ _ hp.1 hp.2.1 hp.2.2.1).image _
  apply (hs.biUnion ht).subset
  rintro q ⟨h,hc⟩
  simp only [Set.mem_iUnion]
  refine ⟨(q.a,q.b,q.c), ⟨h.pos,h.ab,h.bc,hc⟩, q.d, ?_, rfl⟩
  obtain ⟨x,hx⟩ := h.sad
  obtain ⟨y,hy⟩ := h.sbd
  obtain ⟨z,hz⟩ := h.scd
  exact ⟨x*y*z, by dsimp; rw [mul_pow,mul_pow,hx,hy,hz]⟩

def slice (n : ℤ) (M : ℕ) := {q : Quad | Valid n q ∧ q.d ≤ q.c^M}

/-- Integral exponents suffice by monotonicity in the exponent. -/
def FiniteSlices (n : ℤ) : Prop := ∀ M, (slice n M).Finite

def PolyUpper (n : ℤ) : Prop :=
  ∃ C M : ℕ, ∀ q : Quad, Valid n q → (C : ℤ) ≤ q.c → q.d ≤ q.c^M

/-- This records the actual sequence in Theorem 8, including both limits. -/
structure Escape (n : ℤ) (s : ℕ → Quad) : Prop where
  valid : ∀ i, Valid n (s i)
  c_top : Tendsto (fun i => (s i).c) atTop atTop
  ratio_top : Tendsto (fun i => Real.log (s i).d / Real.log (s i).c) atTop atTop

theorem ratio_lt_iff {n : ℤ} {q : Quad} (h : Valid n q) (M : ℕ) :
    (M : ℝ) < Real.log q.d / Real.log q.c ↔ q.c ^ M < q.d := by
  have hc : (1:ℝ) < q.c := by exact_mod_cast (show (1:ℤ) < q.c from by have := h.c_three; omega)
  have hd : (0:ℝ) < q.d := by exact_mod_cast (show (0:ℤ) < q.d from by have := h.d_four; omega)
  rw [lt_div_iff₀ (Real.log_pos hc), ← Real.log_pow,
    Real.log_lt_log_iff (pow_pos (lt_trans zero_lt_one hc) _) hd]
  exact_mod_cast Iff.rfl

theorem polyUpper_iff {n : ℤ} : PolyUpper n ↔ ¬ ∃ s, Escape n s := by
  constructor
  · rintro ⟨C,M,h⟩ ⟨s,hs⟩
    obtain ⟨i,hi,hi'⟩ := ((hs.c_top.eventually (eventually_ge_atTop (C : ℤ))).and
      (hs.ratio_top.eventually (eventually_gt_atTop (M : ℝ)))).exists
    exact (not_lt.mpr (h _ (hs.valid i) hi)) ((ratio_lt_iff (hs.valid i) M).mp hi')
  · intro h
    by_contra hn
    unfold PolyUpper at hn
    push_neg at hn
    choose s hv hc hd using fun i => hn i i
    apply h
    refine ⟨s,hv,tendsto_atTop.mpr ?_,tendsto_atTop.mpr ?_⟩
    · intro b
      filter_upwards [eventually_ge_atTop b.toNat] with i hi
      have hh := hc i
      omega
    · intro b
      obtain ⟨N,hN⟩ := exists_nat_gt b
      filter_upwards [eventually_ge_atTop N] with i hi
      exact (hN.le.trans (Nat.cast_le.mpr hi)).trans ((ratio_lt_iff (hv i) i).mpr (hd i)).le

/-- Conclusion of §9 with all three outstanding inputs visible. -/
theorem finish {n : ℤ} (hf : CubicFibers n) (hs : FiniteSlices n)
    (hu : PolyUpper n) : BoundedCount n := by
  obtain ⟨C,M,h⟩ := hu
  apply bounded_iff_finite.mpr
  apply ((finite_small_c hf C).union (hs M)).subset
  intro q hq
  rcases le_total q.c C with hq'|hq'
  · exact Or.inl ⟨hq,hq'⟩
  · exact Or.inr ⟨hq,h _ hq hq'⟩

end Dn
end
end

/-! Source module Dn.Explicit -/
section
/-! The finiteness statement with all six square conditions expanded.
The target no longer refers to the project definitions. -/
namespace Dn

theorem explicit_of_bounded {n : ℤ} (h : BoundedCount n) :
    {p : ℤ × ℤ × ℤ × ℤ |
      let (a,b,c,d) := p
      0 < a ∧ a < b ∧ b < c ∧ c < d ∧
      (∃ r : ℤ, r^2 = a*b+n) ∧ (∃ r : ℤ, r^2 = a*c+n) ∧
      (∃ r : ℤ, r^2 = a*d+n) ∧ (∃ r : ℤ, r^2 = b*c+n) ∧
      (∃ r : ℤ, r^2 = b*d+n) ∧ (∃ r : ℤ, r^2 = c*d+n)}.Finite := by
  apply ((bounded_iff_finite.mp h).image (fun q => (q.a,q.b,q.c,q.d))).subset
  rintro ⟨a,b,c,d⟩ ⟨ha,hab,hbc,hcd,h₁,h₂,h₃,h₄,h₅,h₆⟩
  exact ⟨⟨a,b,c,d⟩,⟨ha,hab,hbc,hcd,h₁,h₂,h₃,h₄,h₅,h₆⟩,rfl⟩

end Dn
end

/-! Source module Dn.Directions -/
section
/-!
Sections 14–16. The dynamical part of Corollary 19.

The input `Admissible` is the positivity and continuation property supplied by
Proposition 17 and Theorem 18 in the manuscript. This file proves the full
abstract dichotomy from it. Rational independence of every infinite path is
proved directly and does not require the admissibility hypothesis.
-/

namespace Dn.Direction

structure Triple (α : Type) where
  x : α
  y : α
  z : α

abbrev Point := Triple ℝ
abbrev Coeff := Triple ℤ

inductive Axis where
  | x | y | z
  deriving DecidableEq

def coord {α : Type} (p : Triple α) : Axis → α
  | .x => p.x
  | .y => p.y
  | .z => p.z

def Pos (p : Point) : Prop := 0 < p.x ∧ 0 < p.y ∧ 0 < p.z

def Tie (p : Point) : Prop :=
  (p.x = p.y ∧ p.z ≤ p.x) ∨ (p.y = p.z ∧ p.x ≤ p.y) ∨ (p.z = p.x ∧ p.y ≤ p.z)

noncomputable def step (p : Point) : Axis → Point
  | .x => ⟨p.x - p.y - p.z, p.y, p.z⟩
  | .y => ⟨p.x, p.y - p.x - p.z, p.z⟩
  | .z => ⟨p.x, p.y, p.z - p.x - p.y⟩

/-- Only steps with positive output are allowed. -/
inductive Reach (p : Point) : Point → Prop
  | start : Reach p p
  | next {q : Point} (i : Axis) : Reach p q → Pos (step q i) → Reach p (step q i)

def FiniteTie (p : Point) : Prop := ∃ q, Reach p q ∧ Tie q

def Admissible (p : Point) : Prop :=
  ∀ q, Reach p q → Pos q ∧ (Tie q ∨ ∃ i, Pos (step q i))

structure Path (p : Point) where
  state : ℕ → Point
  pick : ℕ → Axis
  initial : state 0 = p
  pos : ∀ k, Pos (state k)
  next : ∀ k, state (k+1) = step (state k) (pick k)

def Recurrent {p : Point} (w : Path p) : Prop :=
  ∀ i m, ∃ n ≥ m, w.pick n = i

def InfinitePath (p : Point) : Prop := ∃ w : Path p, Recurrent w

theorem path_of_no_finite_tie {p : Point} (ha : Admissible p) (h : ¬FiniteTie p) :
    Nonempty (Path p) := by
  let S := {q : Point // Reach p q}
  have he : ∀ q : S, ∃ i, Pos (step q.val i) := by
    intro q
    exact (ha q.val q.property).2.resolve_left (fun ht => h ⟨q.val, q.property, ht⟩)
  let pick : S → Axis := fun q => Classical.choose (he q)
  let nxt : S → S := fun q => ⟨step q.val (pick q),
    Reach.next (pick q) q.property (Classical.choose_spec (he q))⟩
  let s : ℕ → S := Nat.rec ⟨p, Reach.start⟩ (fun _ q => nxt q)
  exact ⟨⟨fun k => (s k).val, fun k => pick (s k), rfl,
          fun k => (ha _ (s k).property).1, fun _ => rfl⟩⟩

noncomputable def total (p : Point) := p.x + p.y + p.z

theorem Pos.coord_pos {p : Point} (h : Pos p) (i : Axis) : 0 < coord p i := by
  rcases h with ⟨a,b,c⟩
  cases i <;> assumption

theorem Pos.total_pos {p : Point} (h : Pos p) : 0 < total p :=
  add_pos (add_pos h.1 h.2.1) h.2.2

theorem other_axis {p : Point} (hp : Pos p) {i j : Axis} (hne : j ≠ i) :
    coord (step p j) i = coord p i ∧ total (step p j) + coord p i ≤ total p := by
  rcases hp with ⟨hx,hy,hz⟩
  cases i <;> cases j <;> simp [step, coord, total] at * <;> linarith

/-- If an axis were never picked again, the total would lose at least that
    coordinate, which stays fixed and positive, at each further step. -/
theorem Path.recurrent {p : Point} (w : Path p) : Recurrent w := by
  intro i m
  by_contra h
  have fixed : ∀ n : ℕ,
      coord (w.state (m+n)) i = coord (w.state m) i ∧
      total (w.state (m+n)) + (n : ℝ) * coord (w.state m) i ≤ total (w.state m) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : w.pick (m+n) ≠ i := fun e => h ⟨_, Nat.le_add_right m n, e⟩
      have hh := other_axis (w.pos (m+n)) hn
      rw [Nat.add_succ, w.next]
      refine ⟨hh.1.trans ih.1, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [ih.1, ih.2, hh.2]
  have hi := (w.pos m).coord_pos i
  obtain ⟨n, hn⟩ := exists_nat_gt (total (w.state m) / coord (w.state m) i)
  have hlo := (div_lt_iff₀ hi).mp hn
  linarith only [hlo, (fixed n).2, (w.pos (m+n)).total_pos]

/-- Transpose of the inverse matrix of a subtraction. -/
def update (v : Coeff) : Axis → Coeff
  | .x => ⟨v.x, v.y + v.x, v.z + v.x⟩
  | .y => ⟨v.x + v.y, v.y, v.z + v.y⟩
  | .z => ⟨v.x + v.z, v.y + v.z, v.z⟩

def zeroVec : Coeff := ⟨0,0,0⟩

noncomputable def dot (v : Coeff) (p : Point) : ℝ :=
  (v.x : ℝ) * p.x + (v.y : ℝ) * p.y + (v.z : ℝ) * p.z

def Indep (p : Point) : Prop := ∀ v, dot v p = 0 → v = zeroVec

def RatIndep (p : Point) : Prop :=
  ∀ a b c : ℚ, (a : ℝ)*p.x + (b : ℝ)*p.y + (c : ℝ)*p.z = 0 → a = 0 ∧ b = 0 ∧ c = 0

def Mixed (v : Coeff) : Prop :=
  (v.x < 0 ∨ v.y < 0 ∨ v.z < 0) ∧ (0 < v.x ∨ 0 < v.y ∨ 0 < v.z)

theorem dot_update (v : Coeff) (p : Point) (i : Axis) :
    dot (update v i) (step p i) = dot v p := by
  cases i <;> simp only [dot, update, step, Int.cast_add] <;> ring

theorem eq_zeroVec_iff (v : Coeff) : v = zeroVec ↔ v.x = 0 ∧ v.y = 0 ∧ v.z = 0 := by
  cases v
  simp [zeroVec]

theorem update_ne_zero {v : Coeff} (hv : v ≠ zeroVec) (i : Axis) :
    update v i ≠ zeroVec := by
  cases i <;> simp only [ne_eq, eq_zeroVec_iff, update] at * <;> omega

theorem update_at_zero {v : Coeff} {i : Axis} (h : coord v i = 0) : update v i = v := by
  cases v
  cases i <;> simp only [coord] at h <;> simp [update,h]

private theorem vanish_same_sign {x y z a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : x*a + y*b + z*c = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hxa := mul_nonneg hx ha.le
  have hyb := mul_nonneg hy hb.le
  have hzc := mul_nonneg hz hc.le
  exact ⟨(mul_eq_zero.mp (show x*a = 0 by linarith)).resolve_right ha.ne',
    (mul_eq_zero.mp (show y*b = 0 by linarith)).resolve_right hb.ne',
    (mul_eq_zero.mp (show z*c = 0 by linarith)).resolve_right hc.ne'⟩

theorem mixed_of_relation {p : Point} {v : Coeff} (hp : Pos p) (hv : v ≠ zeroVec)
    (he : dot v p = 0) : Mixed v := by
  rw [ne_eq, eq_zeroVec_iff] at hv
  rcases hp with ⟨a,b,c⟩
  unfold dot at he
  constructor
  · by_contra h
    have hh := vanish_same_sign a b c
      (show (0:ℝ) ≤ v.x by exact_mod_cast (show 0 ≤ v.x by omega))
      (show (0:ℝ) ≤ v.y by exact_mod_cast (show 0 ≤ v.y by omega))
      (show (0:ℝ) ≤ v.z by exact_mod_cast (show 0 ≤ v.z by omega)) he
    exact hv (by exact_mod_cast hh)
  · by_contra h
    have hx : (v.x : ℝ) ≤ 0 := by exact_mod_cast (show v.x ≤ 0 by omega)
    have hy : (v.y : ℝ) ≤ 0 := by exact_mod_cast (show v.y ≤ 0 by omega)
    have hz : (v.z : ℝ) ≤ 0 := by exact_mod_cast (show v.z ≤ 0 by omega)
    have hh := vanish_same_sign a b c (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)
      (neg_nonneg.mpr hz) (by linarith only [he])
    simp only [neg_eq_zero] at hh
    exact hv (by exact_mod_cast hh)

/-- Twice the range, expressed as a sum of distances. -/
def score (v : Coeff) : ℕ :=
  (v.x - v.y).natAbs + (v.y - v.z).natAbs + (v.z - v.x).natAbs

theorem score_nonincrease (v : Coeff) (i : Axis) (h : Mixed v) :
    score (update v i) ≤ score v := by
  cases i <;> simp only [Mixed, update, score] at * <;> omega

/- A nonzero chosen coordinate may be strictly interior. Even in this
case, if the range does not decrease then the next choice is forced to be
the very same axis, on pain of strictly decreasing the range. -/
set_option maxHeartbeats 1500000 in
theorem choice_forced (v : Coeff) (i j : Axis)
    (h' : Mixed (update v i)) (hn : coord v i ≠ 0)
    (h1 : score v ≤ score (update v i))
    (h2 : score (update v i) ≤ score (update (update v i) j)) :
    j = i := by
  cases i <;> cases j <;> first | rfl | (simp only [Mixed, coord, update, score] at *; exfalso; omega)

theorem updated_coord (v : Coeff) (i : Axis) : coord (update v i) i = coord v i := by
  cases i <;> rfl

def along {p : Point} (w : Path p) (v : Coeff) : ℕ → Coeff
  | 0 => v
  | k+1 => update (along w v k) (w.pick k)

theorem along_relation {p : Point} (w : Path p) (v : Coeff) (h : dot v p = 0)
    (k : ℕ) : dot (along w v k) (w.state k) = 0 := by
  induction k with
  | zero => simpa [along, w.initial] using h
  | succ k ih => rw [along, w.next, dot_update, ih]

theorem along_ne_zero {p : Point} (w : Path p) (v : Coeff) (h : v ≠ zeroVec)
    (k : ℕ) : along w v k ≠ zeroVec := by
  induction k with
  | zero => exact h
  | succ k ih => exact update_ne_zero ih _

/-- Every infinite positive orbit gives three integer-linearly independent coordinates. -/
theorem Path.indep {p : Point} (w : Path p) : Indep p := by
  classical
  intro v hv
  by_contra hn
  have mixed : ∀ k, Mixed (along w v k) :=
    fun k => mixed_of_relation (w.pos k) (along_ne_zero w v hn k) (along_relation w v hv k)
  have hex : ∃ r : ℕ, ∃ k, score (along w v k) = r := ⟨_,0,rfl⟩
  obtain ⟨m, hm⟩ := Nat.find_spec hex
  have hmin (k : ℕ) : score (along w v m) ≤ score (along w v k) := by
    rw [hm]
    exact Nat.find_min' hex ⟨k, rfl⟩
  have chosen_zero (k : ℕ) (hk : along w v k = along w v m) :
      coord (along w v k) (w.pick k) = 0 := by
    by_contra hh
    let i := w.pick k
    have forced : ∀ t, w.pick (k+t) = i ∧ coord (along w v (k+t)) i ≠ 0 ∧
        score (along w v (k+t)) = score (along w v m) := by
      intro t
      induction t with
      | zero => exact ⟨rfl,hh,congrArg score hk⟩
      | succ t ih =>
        rw [Nat.add_succ]
        let n := k + t
        have h1 : score (along w v n) ≤ score (along w v (n+1)) :=
          ih.2.2.le.trans (hmin _)
        have h3 : score (along w v (n+1)) = score (along w v m) :=
          le_antisymm ((score_nonincrease (along w v n) (w.pick n) (mixed n)).trans
            ih.2.2.le) (hmin _)
        have h2 : score (along w v (n+1)) ≤ score (along w v (n+2)) :=
          h3.le.trans (hmin _)
        have hcoord : coord (along w v n) (w.pick n) ≠ 0 := by
          rw [show w.pick n = i from ih.1]
          exact ih.2.1
        refine ⟨(choice_forced (along w v n) (w.pick n) (w.pick (n+1))
          (mixed (n+1)) hcoord h1 h2).trans ih.1, ?_, h3⟩
        rw [along, ih.1, updated_coord]
        exact ih.2.1
    have same (j : Axis) : j = i := by
      obtain ⟨l, hl, hle⟩ := w.recurrent j k
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hl
      exact hle.symm.trans (forced t).1
    exact Axis.noConfusion ((same .x).trans (same .y).symm)
  have stable (n : ℕ) : along w v (m+n) = along w v m := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.add_succ, along, update_at_zero (chosen_zero _ ih), ih]
  have hzero (i : Axis) : coord (along w v m) i = 0 := by
    obtain ⟨k, hk, hi⟩ := w.recurrent i m
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    simpa only [hi, stable n] using chosen_zero _ (stable n)
  exact along_ne_zero w v hn m ((eq_zeroVec_iff _).mpr ⟨hzero .x,hzero .y,hzero .z⟩)

theorem dichotomy {p : Point} (h : Admissible p) :
    FiniteTie p ∨ (InfinitePath p ∧ Indep p) := by
  by_cases ht : FiniteTie p
  · exact Or.inl ht
  obtain ⟨w⟩ := path_of_no_finite_tie h ht
  exact Or.inr ⟨⟨w,w.recurrent⟩, w.indep⟩


private theorem cast_den_num (q : ℚ) : (q.num : ℝ) = (q : ℝ) * q.den :=
  (div_eq_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp (Rat.cast_def q).symm

/-- Clearing a common rational denominator explicitly. -/
theorem Indep.ratIndep {p : Point} (h : Indep p) : RatIndep p := by
  intro a b c e
  let v : Coeff := ⟨a.num * b.den * c.den, b.num * a.den * c.den, c.num * a.den * b.den⟩
  have hh : dot v p = 0 := by
    simp only [dot, v, Int.cast_mul, Int.cast_natCast, cast_den_num]
    calc
      _ = ((a:ℝ) * p.x + (b:ℝ)*p.y + (c:ℝ)*p.z) * a.den * b.den * c.den := by ring
      _ = 0 := by rw [e]; ring
  have hv := (eq_zeroVec_iff v).mp (h v hh)
  have ha : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hb : (b.den : ℤ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  have hc : (c.den : ℤ) ≠ 0 := by exact_mod_cast c.den_ne_zero
  simpa only [v, mul_eq_zero, ha, hb, hc, or_false, Rat.num_eq_zero] using hv

theorem Path.ratIndep {p : Point} (w : Path p) : RatIndep p := w.indep.ratIndep

/-- All finite descendants of an independent triple remain independent. -/
theorem Indep.step {p : Point} (h : Indep p) (i : Axis) : Indep (step p i) := by
  intro u hu
  let v : Coeff := match i with
    | .x => ⟨u.x,u.y-u.x,u.z-u.x⟩
    | .y => ⟨u.x-u.y,u.y,u.z-u.y⟩
    | .z => ⟨u.x-u.z,u.y-u.z,u.z⟩
  have hback : update v i = u := by
    cases i <;> simp [v, update]
  have hdot := dot_update v p i
  rw [hback, hu] at hdot
  have he := h v hdot.symm
  rw [← hback, he]
  cases i <;> rfl

theorem Indep.reachable {p q : Point} (h : Indep p) (hr : Reach p q) : Indep q := by
  induction hr with
  | start => exact h
  | next i _ _ ih => exact ih.step i

theorem Indep.no_tie {p : Point} (h : Indep p) : ¬Tie p := by
  rintro (⟨he,_⟩|⟨he,_⟩|⟨he,_⟩)
  · have hh := h ⟨1,-1,0⟩ (by simp [dot, he])
    simp [zeroVec] at hh
  · have hh := h ⟨0,1,-1⟩ (by simp [dot, he])
    simp [zeroVec] at hh
  · have hh := h ⟨-1,0,1⟩ (by simp [dot, he])
    simp [zeroVec] at hh

theorem Indep.no_finite_tie {p : Point} (h : Indep p) : ¬FiniteTie p :=
  fun ⟨_,hr,ht⟩ => (h.reachable hr).no_tie ht

theorem finiteTie_iff {p : Point} (h : Admissible p) : FiniteTie p ↔ ¬Indep p := by
  constructor
  · exact fun ht hi => hi.no_finite_tie ht
  · intro hn
    exact (dichotomy h).resolve_right (fun hh => hn hh.2)

theorem infinitePath_iff {p : Point} (h : Admissible p) : InfinitePath p ↔ Indep p := by
  constructor
  · exact fun ⟨w,_⟩ => w.indep
  · exact fun hi => ((dichotomy h).resolve_left hi.no_finite_tie).1

end Dn.Direction
end

/-! Source module Dn.Terminal -/
section
/-! Twisted triples and logarithmic subtraction, sections 14 and 16.
The parameter H is a fixed logarithmic normalization along the sequence.
All asymptotics are along one sequence, with the three twists fixed.
-/

open Filter Topology Real

noncomputable section
namespace Dn.Direction

abbrev Seq := ℕ → ℤ
def Level (H : ℕ → ℝ) (A : Seq) (x : ℝ) : Prop :=
  (∀ᶠ k in atTop, 0 < A k) ∧ Tendsto (fun k => Real.log (A k) / H k) atTop (𝓝 x)

structure Witness (H : ℕ → ℝ) (p : Point) where
  A : Seq
  B : Seq
  C : Seq
  r : Seq
  s : Seq
  t : Seq
  u : ℤ
  v : ℤ
  w : ℤ
  hu : u ≠ 0
  hv : v ≠ 0
  hw : w ≠ 0
  a : Level H A p.x
  b : Level H B p.y
  c : Level H C p.z
  eqs : ∀ᶠ k in atTop, 0 ≤ r k ∧ 0 ≤ s k ∧ 0 ≤ t k ∧
    (r k)^2 = A k * B k + u ∧ (s k)^2 = A k * C k + v ∧ (t k)^2 = B k * C k + w

def PositiveBoundary (p : Point) : Prop :=
  Pos p ∧ ∀ q, Reach p q → ∀ i, 0 ≤ coord (step q i) i → 0 < coord (step q i) i

variable {H : ℕ → ℝ} {p q : Point} {x y : ℝ} {A B C : Seq}

theorem Level.grows (ha : Level H A x) (hH : Tendsto H atTop atTop) (hx : 0 < x) :
    Tendsto (fun k => (A k : ℝ)) atTop atTop := by
  apply (Real.tendsto_exp_atTop.comp (ha.2.pos_mul_atTop hx hH)).congr'
  filter_upwards [ha.1, hH.eventually (eventually_gt_atTop 0)] with k hA hK
  simp only [Function.comp_apply, div_mul_cancel₀ _ hK.ne']
  exact exp_log (by exact_mod_cast hA)

theorem Level.mul (ha : Level H A x) (hb : Level H B y) : Level H (A * B) (x+y) := by
  constructor
  · filter_upwards [ha.1,hb.1] with k a b
    exact mul_pos a b
  apply (ha.2.add hb.2).congr'
  filter_upwards [ha.1, hb.1] with k a b
  rw [Pi.mul_apply, Int.cast_mul, Real.log_mul
    (by exact_mod_cast a.ne' : (A k : ℝ) ≠ 0)
    (by exact_mod_cast b.ne' : (B k : ℝ) ≠ 0), add_div]

theorem Level.ratio (ha : Level H A x) (hb : Level H B y)
    (hH : Tendsto H atTop atTop) (h : x < y) :
    Tendsto (fun k => (A k : ℝ) / B k) atTop (𝓝 0) := by
  apply (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((hb.2.sub ha.2).pos_mul_atTop (sub_pos.mpr h) hH))).congr'
  filter_upwards [ha.1, hb.1, hH.eventually (eventually_gt_atTop 0)] with k a b hK
  have ha' : 0 < (A k : ℝ) := by exact_mod_cast a
  have hb' : 0 < (B k : ℝ) := by exact_mod_cast b
  simp only [Function.comp_apply, ← sub_div, div_mul_cancel₀ _ hK.ne', neg_sub,
    ← Real.log_div ha'.ne' hb'.ne', exp_log (div_pos ha' hb')]

theorem Level.nonneg (ha : Level H A x) (hH : Tendsto H atTop atTop) : 0 ≤ x := by
  apply ge_of_tendsto ha.2
  filter_upwards [ha.1, hH.eventually (eventually_gt_atTop 0)] with k a hK
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ A k by omega))) hK.le

theorem Level.from_ratio {F G : Seq} {L : ℝ} (hg : Level H G x)
    (hH : Tendsto H atTop atTop) (hL : 0 < L)
    (ht : Tendsto (fun k => (F k : ℝ) / G k) atTop (𝓝 L)) :
    Level H F x := by
  have hp : ∀ᶠ k in atTop, 0 < F k := by
    filter_upwards [hg.1,ht.eventually_const_lt hL] with k hG h
    have hg' : 0 < (G k : ℝ) := by exact_mod_cast hG
    have hf' := (lt_div_iff₀ hg').mp h
    rw [zero_mul] at hf'
    exact_mod_cast hf'
  refine ⟨hp, ?_⟩
  have hh := (((Real.continuousAt_log hL.ne').tendsto.comp ht).div_atTop hH).add hg.2
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [hp, hg.1] with k a b
  simp only [Function.comp_apply, Real.log_div
    (by exact_mod_cast a.ne' : (F k : ℝ) ≠ 0) (by exact_mod_cast b.ne' : (G k : ℝ) ≠ 0),
    sub_div, sub_add_cancel]

def Eminus (a b c u v w r s t : ℤ) := 2*a*b*c + w*a + v*b + u*c - 2*r*s*t
def Eplus  (a b c u v w r s t : ℤ) := 2*a*b*c + w*a + v*b + u*c + 2*r*s*t

theorem twisted_identities (a b c u v w r s t : ℤ) (hr : r^2 = a*b+u)
    (hs : s^2 = a*c+v) (ht : t^2 = b*c+w) :
    Eminus a b c u v w r s t * Eplus a b c u v w r s t =
      (w*a+v*b+u*c)^2 - 4*(a*b*v*w+a*c*u*w+b*c*u*v+u*v*w) ∧
    (r*s-a*t)^2 = a * Eminus a b c u v w r s t + u*v ∧
    (r*t-b*s)^2 = b * Eminus a b c u v w r s t + u*w := by
  unfold Eminus Eplus
  refine ⟨?_,?_,?_⟩
  · linear_combination -4*s^2*t^2*hr -4*(a*b+u)*t^2*hs -4*(a*b+u)*(a*c+v)*ht
  · linear_combination s^2*hr + (a*b+u)*hs + a^2*ht
  · linear_combination t^2*hr + (a*b+u)*ht + b^2*hs

namespace Witness

def e (d : Witness H p) : Seq := fun k =>
  Eminus (d.A k) (d.B k) (d.C k) d.u d.v d.w (d.r k) (d.s k) (d.t k)
def f (d : Witness H p) : Seq := fun k =>
  Eplus (d.A k) (d.B k) (d.C k) d.u d.v d.w (d.r k) (d.s k) (d.t k)

theorem limits (d : Witness H p) (hH : Tendsto H atTop atTop) (hp : Pos p) :
    Tendsto (fun k => (d.A k : ℝ)) atTop atTop ∧
    Tendsto (fun k => (d.B k : ℝ)) atTop atTop ∧
    Tendsto (fun k => (d.C k : ℝ)) atTop atTop :=
  ⟨d.a.grows hH hp.1, d.b.grows hH hp.2.1, d.c.grows hH hp.2.2⟩

private theorem squares_normalized (a b c u v w r s t : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hr : r^2 = a*b+u) (hs : s^2 = a*c+v) (ht : t^2 = b*c+w) :
    (r*s*t/(a*b*c))^2 = (1 + u/(a*b))*(1 + v/(a*c))*(1 + w/(b*c)) := by
  rw [div_pow, mul_pow, mul_pow, hr, hs, ht]
  field_simp
  left
  ring

private theorem norm_eplus (a b c u v w r s t : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    2 + w/(b*c) + v/(a*c) + u/(a*b) + 2*(r*s*t/(a*b*c)) =
    (2*a*b*c + w*a + v*b + u*c + 2*r*s*t)/(a*b*c) := by
  field_simp
  ring

/-- All three limiting exponents positive suffice for this asymptotic. -/
theorem f_limit (d : Witness H p) (hH : Tendsto H atTop atTop) (hp : Pos p) :
    Tendsto (fun k => (d.f k : ℝ) / (d.A k * (d.B k : ℝ) * d.C k)) atTop (𝓝 4) := by
  obtain ⟨ta,tb,tc⟩ := d.limits hH hp
  have U := (tendsto_const_nhds (x := (d.u : ℝ))).div_atTop (ta.atTop_mul_atTop₀ tb)
  have V := (tendsto_const_nhds (x := (d.v : ℝ))).div_atTop (ta.atTop_mul_atTop₀ tc)
  have W := (tendsto_const_nhds (x := (d.w : ℝ))).div_atTop (tb.atTop_mul_atTop₀ tc)
  have rr : Tendsto (fun k => (d.r k : ℝ)*d.s k*d.t k /
      (d.A k * (d.B k : ℝ) * d.C k)) atTop (𝓝 1) := by
    have hh := (((U.const_add 1).mul (V.const_add 1)).mul (W.const_add 1)).sqrt
    norm_num at hh
    apply hh.congr'
    filter_upwards [d.a.1, d.b.1, d.c.1, d.eqs] with k a b c e
    obtain ⟨r,s,t,hr,hs,ht⟩ := e
    have ha : 0 < (d.A k : ℝ) := by exact_mod_cast a
    have hb : 0 < (d.B k : ℝ) := by exact_mod_cast b
    have hc : 0 < (d.C k : ℝ) := by exact_mod_cast c
    rw [← squares_normalized _ _ _ _ _ _ (d.r k) (d.s k) (d.t k) ha.ne' hb.ne' hc.ne'
      (by exact_mod_cast hr) (by exact_mod_cast hs) (by exact_mod_cast ht)]
    apply Real.sqrt_sq
    positivity
  have hh := (((W.const_add 2).add V).add U).add (rr.const_mul 2)
  norm_num at hh
  apply hh.congr'
  filter_upwards [d.a.1, d.b.1, d.c.1] with k a b c
  simp only [f,Eplus]
  push_cast
  exact norm_eplus _ _ _ _ _ _ _ _ _ (by exact_mod_cast a.ne')
    (by exact_mod_cast b.ne') (by exact_mod_cast c.ne')

private theorem norm_product (a b c u v w : ℝ) (hc : c ≠ 0) :
    (w*(a/c) + v*(b/c) + u)^2 - 4*((a/c)*(b/c)*(v*w)+(a/c)*(u*w)+
       (b/c)*(u*v)+(u*v*w)/(c*c)) =
    ((w*a+v*b+u*c)^2 - 4*(a*b*v*w+a*c*u*w+b*c*u*v+u*v*w))/(c*c) := by
  field_simp
  ring

theorem product (d : Witness H p) :
    ∀ᶠ k in atTop, (d.e k : ℝ) * d.f k =
      (d.w * (d.A k : ℝ) + d.v * (d.B k : ℝ) + d.u * (d.C k : ℝ))^2 -
      4*((d.A k : ℝ)*d.B k*d.v*d.w + (d.A k : ℝ)*d.C k*d.u*d.w +
         (d.B k : ℝ)*d.C k*d.u*d.v + (d.u : ℝ)*d.v*d.w) := by
  filter_upwards [d.eqs] with k ek
  obtain ⟨_,_,_,hr,hs,ht⟩ := ek
  unfold e f
  exact_mod_cast (twisted_identities _ _ _ _ _ _ _ _ _ hr hs ht).1

theorem product_limit (d : Witness H p) (hH : Tendsto H atTop atTop) (hp : Pos p)
    (hx : p.x < p.z) (hy : p.y < p.z) :
    Tendsto (fun k => (d.e k : ℝ) * d.f k / ((d.C k : ℝ) * d.C k))
      atTop (𝓝 ((d.u : ℝ)^2)) := by
  have a := d.a.ratio d.c hH hx
  have b := d.b.ratio d.c hH hy
  have c := d.c.grows hH hp.2.2
  have t := (tendsto_const_nhds (x := (d.u : ℝ)*d.v*d.w)).div_atTop (c.atTop_mul_atTop₀ c)
  have f1 := (((a.const_mul (d.w : ℝ)).add (b.const_mul (d.v : ℝ))).add_const (d.u : ℝ)).pow 2
  have f2 := ((((a.mul b).mul_const ((d.v:ℝ)*d.w)).add
    (a.mul_const ((d.u:ℝ)*d.w))).add (b.mul_const ((d.u:ℝ)*d.v))).add t
  have hh := f1.sub (f2.const_mul 4)
  simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero] at hh
  apply hh.congr'
  filter_upwards [d.product, d.c.1] with k ek ck
  rw [ek]
  exact norm_product _ _ _ _ _ _ (by exact_mod_cast ck.ne')

private theorem ratio_cancel {a b c e f : ℝ}
    (hc : c ≠ 0) (hf : f ≠ 0) :
    e*f/(c*c)/(f/(a*b*c)) = e*a*b/c := by
  field_simp
  ring

theorem e_limit (d : Witness H p) (hH : Tendsto H atTop atTop) (hp : Pos p)
    (hx : p.x < p.z) (hy : p.y < p.z) :
    Tendsto (fun k => ((d.e * d.A * d.B) k : ℝ) / d.C k)
      atTop (𝓝 ((d.u : ℝ)^2 / 4)) := by
  have hf := d.f_limit hH hp
  apply ((d.product_limit hH hp hx hy).div hf (by norm_num)).congr'
  filter_upwards [d.c.1, hf.eventually_const_lt (by norm_num : (0:ℝ) < 4)]
    with k c fk
  have hn : (d.f k : ℝ) ≠ 0 := by
    intro he
    rw [he, zero_div] at fk
    exact lt_irrefl _ fk
  simp only [Pi.mul_apply, Int.cast_mul]
  exact ratio_cancel
    (by exact_mod_cast c.ne') hn

theorem e_level (d : Witness H p) (hH : Tendsto H atTop atTop) (hp : Pos p)
    (hx : p.x < p.z) (hy : p.y < p.z) : Level H d.e (p.z - p.x - p.y) := by
  have hu : (d.u : ℝ) ≠ 0 := by exact_mod_cast d.hu
  have ha := d.c.from_ratio hH (by positivity) (d.e_limit hH hp hx hy)
  have ep : ∀ᶠ k in atTop, 0 < d.e k := by
    filter_upwards [ha.1,d.a.1,d.b.1] with k a ak bk
    simp only [Pi.mul_apply] at a
    exact pos_of_mul_pos_left (pos_of_mul_pos_left a bk.le) ak.le
  refine ⟨ep, ?_⟩
  apply ((ha.2.sub d.a.2).sub d.b.2).congr'
  filter_upwards [ep,d.a.1,d.b.1] with k e a b
  have a' : (d.A k : ℝ) ≠ 0 := by exact_mod_cast a.ne'
  have b' : (d.B k : ℝ) ≠ 0 := by exact_mod_cast b.ne'
  have e' : (d.e k : ℝ) ≠ 0 := by exact_mod_cast e.ne'
  simp only [Pi.mul_apply, Int.cast_mul, Real.log_mul (mul_ne_zero e' a') b', Real.log_mul e' a']
  ring

/-- The transformation along the third axis including its exact new twists. -/
def subtractZ (d : Witness H p) (hH : Tendsto H atTop atTop) (hp : Pos p)
    (hx : p.x < p.z) (hy : p.y < p.z) : Witness H (step p .z) where
  A := d.A
  B := d.B
  C := d.e
  r := d.r
  s := fun k => |d.r k*d.s k - d.A k*d.t k|
  t := fun k => |d.r k*d.t k - d.B k*d.s k|
  u := d.u
  v := d.u * d.v
  w := d.u * d.w
  hu := d.hu
  hv := mul_ne_zero d.hu d.hv
  hw := mul_ne_zero d.hu d.hw
  a := d.a
  b := d.b
  c := d.e_level hH hp hx hy
  eqs := by
    filter_upwards [d.eqs] with k ek
    obtain ⟨r,_,_,hr,hs,ht⟩ := ek
    refine ⟨r, abs_nonneg _, abs_nonneg _, hr, ?_⟩
    rw [sq_abs, sq_abs]
    exact (twisted_identities _ _ _ _ _ _ _ _ _ hr hs ht).2

def rotate (d : Witness H p) : Witness H ⟨p.y,p.z,p.x⟩ where
  A := d.B
  B := d.C
  C := d.A
  r := d.t
  s := d.r
  t := d.s
  u := d.w
  v := d.u
  w := d.v
  hu := d.hw
  hv := d.hu
  hw := d.hv
  a := d.b
  b := d.c
  c := d.a
  eqs := by
    filter_upwards [d.eqs] with k ek
    obtain ⟨r,s,t,hr,hs,ht⟩ := ek
    refine ⟨t,r,s,ht,?_,?_⟩
    · rw [mul_comm (d.B k),hr]
    · rw [mul_comm (d.C k),hs]

/-- A strict maximum is taken at axis i. -/
def Strict (p : Point) : Axis → Prop
  | .x => p.y < p.x ∧ p.z < p.x
  | .y => p.x < p.y ∧ p.z < p.y
  | .z => p.x < p.z ∧ p.y < p.z

def subtract (d : Witness H p) (hH : Tendsto H atTop atTop) (hp : Pos p)
    (i : Axis) (hi : Strict p i) : Witness H (step p i) := by
  rcases hp with ⟨a,b,c⟩
  cases i with
  | z => exact d.subtractZ hH ⟨a,b,c⟩ hi.1 hi.2
  | x => exact (d.rotate.subtractZ hH ⟨b,c,a⟩ hi.1 hi.2).rotate.rotate
  | y =>
    have hh := (d.rotate.rotate.subtractZ hH ⟨c,a,b⟩ hi.2 hi.1).rotate
    have eq : (⟨p.x, p.y - p.z - p.x, p.z⟩ : Point) = step p .y := by
      simp only [step, Triple.mk.injEq, true_and, and_true]
      ring
    exact eq ▸ (show Witness H ⟨p.x, p.y - p.z - p.x, p.z⟩ from hh)

theorem nonnegative (d : Witness H p) (hH : Tendsto H atTop atTop) (i : Axis) :
    0 ≤ coord p i := by
  cases i
  · exact d.a.nonneg hH
  · exact d.b.nonneg hH
  · exact d.c.nonneg hH

theorem strict_if_step {i : Axis} (hp : Pos p) (hi : Pos (step p i)) : Strict p i := by
  rcases hp with ⟨a,b,c⟩
  cases i <;> simp only [Pos,step,Strict] at * <;> rcases hi with ⟨d,e,f⟩ <;> constructor <;> linarith

theorem reachable (d : Witness H p) (hH : Tendsto H atTop atTop) (hp : Pos p)
    (hr : Reach p q) : Pos q ∧ Nonempty (Witness H q) := by
  induction hr with
  | start => exact ⟨hp,⟨d⟩⟩
  | next i _ hi ih =>
    obtain ⟨hq,⟨w⟩⟩ := ih
    exact ⟨hi, ⟨w.subtract hH hq i (strict_if_step hq hi)⟩⟩

theorem strict_or_tie (p : Point) : Tie p ∨ ∃ i, Strict p i := by
  by_cases h : Tie p
  · exact Or.inl h
  right
  rcases lt_trichotomy p.x p.y with e|e|e
  · rcases lt_trichotomy p.y p.z with f|f|f
    · exact ⟨.z, e.trans f,f⟩
    · exact (h (Or.inr (Or.inl ⟨f,e.le⟩))).elim
    · exact ⟨.y,e,f⟩
  · have hh : p.x < p.z := lt_of_not_ge (fun hh => h (Or.inl ⟨e,hh⟩))
    exact ⟨.z, hh, e ▸ hh⟩
  · rcases lt_trichotomy p.x p.z with f|f|f
    · exact ⟨.z,f,e.trans f⟩
    · exact (h (Or.inr (Or.inr ⟨f.symm, by linarith⟩))).elim
    · exact ⟨.x,e,f⟩

end Witness

/-- Proposition 17 together with the positivity input of Theorem 18. -/
theorem admissible (hH : Tendsto H atTop atTop) (hw : Witness H p)
    (h0 : PositiveBoundary p) : Admissible p := by
  intro q hq
  obtain ⟨hp,⟨w⟩⟩ := hw.reachable hH h0.1 hq
  refine ⟨hp, ?_⟩
  rcases Witness.strict_or_tie q with h|⟨i,hi⟩
  · exact Or.inl h
  have hn := (w.subtract hH hp i hi).nonnegative hH i
  have hpos := h0.2 q hq i hn
  refine Or.inr ⟨i, ?_⟩
  rcases hp with ⟨x,y,z⟩
  cases i
  · exact ⟨hpos,y,z⟩
  · exact ⟨x,hpos,z⟩
  · exact ⟨x,y,hpos⟩

theorem twisted_dichotomy (hH : Tendsto H atTop atTop) (hw : Witness H p)
    (h0 : PositiveBoundary p) :
    FiniteTie p ∨ (InfinitePath p ∧ Indep p ∧ RatIndep p) := by
  rcases dichotomy (admissible hH hw h0) with h|⟨w,hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨w, hi, hi.ratIndep⟩

namespace Witness

private theorem norm_tie (a b c u v w : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a/(b*c))*w^2 + (b/(a*c))*v^2 + (c/(a*b))*u^2 -
      2*((v*w)/c + (u*w)/b + (u*v)/a) - 4*(u*v*w)/(a*b*c) =
    ((w*a+v*b+u*c)^2 - 4*(a*b*v*w+a*c*u*w+b*c*u*v+u*v*w))/(a*b*c) := by
  field_simp
  ring

theorem tie_product_limit (d : Witness H p) (hH : Tendsto H atTop atTop) (hp : Pos p)
    (ht : Tie p) :
    Tendsto (fun k => (d.e k : ℝ) * d.f k / ((d.A k : ℝ) * d.B k * d.C k))
      atTop (𝓝 0) := by
  obtain ⟨ta,tb,tc⟩ := d.limits hH hp
  have hh : p.x < p.y+p.z ∧ p.y < p.x+p.z ∧ p.z < p.x+p.y := by
    rcases hp with ⟨x,y,z⟩
    rcases ht with (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩) <;> exact ⟨by linarith, by linarith, by linarith⟩
  have a := (d.a.ratio (d.b.mul d.c) hH hh.1).mul_const ((d.w:ℝ)^2)
  have b := (d.b.ratio (d.a.mul d.c) hH hh.2.1).mul_const ((d.v:ℝ)^2)
  have c := (d.c.ratio (d.a.mul d.b) hH hh.2.2).mul_const ((d.u:ℝ)^2)
  have r := (tendsto_const_nhds (x := (d.v:ℝ)*d.w)).div_atTop tc
  have s := (tendsto_const_nhds (x := (d.u:ℝ)*d.w)).div_atTop tb
  have t := (tendsto_const_nhds (x := (d.u:ℝ)*d.v)).div_atTop ta
  have e := (tendsto_const_nhds (x := 4*((d.u:ℝ)*d.v*d.w))).div_atTop
    ((ta.atTop_mul_atTop₀ tb).atTop_mul_atTop₀ tc)
  have h := (((a.add b).add c).sub (((r.add s).add t).const_mul 2)).sub e
  simp only [zero_mul, mul_zero, add_zero, sub_zero, Pi.mul_apply, Int.cast_mul] at h
  apply h.congr'
  filter_upwards [d.product,d.a.1,d.b.1,d.c.1] with k ek ak bk ck
  rw [ek]
  exact norm_tie _ _ _ _ _ _ (by exact_mod_cast ak.ne')
    (by exact_mod_cast bk.ne') (by exact_mod_cast ck.ne')

/-- Integrality of the lowered entry forces eventual equality to zero at a tie. -/
theorem tie_zero (d : Witness H p) (hH : Tendsto H atTop atTop) (hp : Pos p)
    (ht : Tie p) : ∀ᶠ k in atTop, d.e k = 0 := by
  have hf := d.f_limit hH hp
  have tl : Tendsto (fun k => (d.e k : ℝ)) atTop (𝓝 0) := by
    have hh := (d.tie_product_limit hH hp ht).div hf (by norm_num)
    rw [zero_div] at hh
    apply hh.congr'
    filter_upwards [hf.eventually_const_lt (by norm_num : (0:ℝ) < 4)] with k fk
    rw [Pi.div_apply,mul_div_assoc, mul_div_cancel_right₀ _ fk.ne']
  filter_upwards [tl.eventually_lt_const zero_lt_one,
    tl.eventually_const_lt (neg_lt_zero.mpr zero_lt_one)] with k h1 h2
  have : d.e k < 1 := by exact_mod_cast h1
  have : -1 < d.e k := by exact_mod_cast h2
  omega

/-- Terminal square conditions and the relation used at the start of Theorem 20. -/
theorem terminal_equation (d : Witness H p) (hH : Tendsto H atTop atTop) (hp : Pos p)
    (ht : Tie p) : Square (d.u * d.v) ∧ Square (d.u * d.w) ∧
    ∀ᶠ k in atTop, (d.u*d.C k - d.w*d.A k - d.v*d.B k)^2 = 4*d.v*d.w*(d.A k*d.B k+d.u) := by
  have hev := (d.tie_zero hH hp ht).and d.eqs
  have identities : ∀ᶠ k in atTop,
      (d.r k*d.s k - d.A k*d.t k)^2 = d.u*d.v ∧
      (d.r k*d.t k - d.B k*d.s k)^2 = d.u*d.w ∧
      (d.u*d.C k - d.w*d.A k - d.v*d.B k)^2 = 4*d.v*d.w*(d.A k*d.B k+d.u) := by
    filter_upwards [hev] with k hk
    obtain ⟨he,_,_,_,hr,hs,ht⟩ := hk
    have h := twisted_identities _ _ _ _ _ _ _ _ _ hr hs ht
    unfold e at he
    rw [he, zero_mul, mul_zero, mul_zero, zero_add, zero_add] at h
    exact ⟨h.2.1, h.2.2, by linear_combination -h.1⟩
  obtain ⟨k, k1, k2, _⟩ := identities.exists
  exact ⟨⟨_, k1⟩, ⟨_, k2⟩, identities.mono (fun _ z => z.2.2)⟩

/-- The nonzero mod-2 vector of exponents is tracked even at n = −1,
    where the actual exponents cannot be recovered from the twist values. -/
def Powers (d : Witness H p) (n : ℤ) := ∃ i j k : ℕ,
    d.u = n^i ∧ d.v = n^j ∧ d.w = n^k ∧ (i%2=1 ∨ j%2=1 ∨ k%2=1)

variable {n : ℤ} {d : Witness H p}

theorem powers_initial (h1 : d.u = n) (h2 : d.v = n) (h3 : d.w = n) : d.Powers n :=
  ⟨1,1,1, by simpa using h1, by simpa using h2, by simpa using h3, Or.inl rfl⟩

theorem Powers.rotate (hd : d.Powers n) : d.rotate.Powers n := by
  obtain ⟨i,j,k,h1,h2,h3,h4⟩ := hd
  exact ⟨k,i,j,h3,h1,h2,by omega⟩

theorem Powers.subtractZ (hd : d.Powers n) (hH : Tendsto H atTop atTop) (hp : Pos p)
    (hx : p.x < p.z) (hy : p.y < p.z) : (d.subtractZ hH hp hx hy).Powers n := by
  obtain ⟨i,j,k,h1,h2,h3,h4⟩ := hd
  refine ⟨i,i+j,i+k,h1,?_,?_,by omega⟩
  · change d.u * d.v = _
    rw [h1,h2,pow_add]
  · change d.u * d.w = _
    rw [h1,h3,pow_add]

theorem Powers.reachable (hd : d.Powers n) (hH : Tendsto H atTop atTop) (hp : Pos p)
    (hr : Reach p q) : Pos q ∧ ∃ w : Witness H q, w.Powers n := by
  induction hr with
  | start => exact ⟨hp,d,hd⟩
  | next i _ hi ih =>
    obtain ⟨hq,w,hw⟩ := ih
    have hs := strict_if_step hq hi
    rcases hq with ⟨a,b,c⟩
    refine ⟨hi,?_⟩
    cases i with
    | z => exact ⟨_, hw.subtractZ hH ⟨a,b,c⟩ hs.1 hs.2⟩
    | x => exact ⟨_, (hw.rotate.subtractZ hH ⟨b,c,a⟩ hs.1 hs.2).rotate.rotate⟩
    | y =>
      simp only [step]
      rw [sub_right_comm]
      exact ⟨_, (hw.rotate.rotate.subtractZ hH ⟨c,a,b⟩ hs.2 hs.1).rotate⟩

private theorem power_even {m : ℕ} (hn : ¬Square n) (hp : Square (n^m)) : m%2 = 0 := by
  by_contra he
  obtain ⟨r,h⟩ := hp
  have hm : m = 2*(m/2) + 1 := by omega
  have hh : r^2 = n*(n^(m/2))^2 := by
    conv_lhs => rw [h,hm]
    rw [pow_succ, Nat.mul_comm 2, pow_mul, mul_comm]
  have h0 : ¬ IsSquare n := by
    rintro ⟨x,hx⟩
    exact hn ⟨x,by rw [sq,hx]⟩
  apply h0
  rw [← Rat.isSquare_intCast_iff]
  have hne : (↑(n^(m/2)) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero _ (nonsquare_ne_zero hn)
  refine ⟨(r:ℚ) / ↑(n^(m/2)), ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hne hne), ← sq, ← sq]
  exact_mod_cast hh.symm

theorem Powers.odd_at_tie (hd : d.Powers n) (hn : ¬Square n) (hH : Tendsto H atTop atTop)
    (hp : Pos p) (ht : Tie p) :
    ∃ i j k : ℕ, d.u = n^(2*i+1) ∧ d.v = n^(2*j+1) ∧ d.w = n^(2*k+1) := by
  obtain ⟨i,j,k,h1,h2,h3,h4⟩ := hd
  obtain ⟨s1,s2,_⟩ := d.terminal_equation hH hp ht
  rw [h1,h2,← pow_add] at s1
  rw [h1,h3,← pow_add] at s2
  have p1 := power_even hn s1
  have p2 := power_even hn s2
  exact ⟨i/2,j/2,k/2,h1.trans (congrArg (n^·) (by omega)),
    h2.trans (congrArg (n^·) (by omega)),h3.trans (congrArg (n^·) (by omega))⟩

theorem Powers.terminal (hd : d.Powers n) (hn : ¬Square n) (hH : Tendsto H atTop atTop)
    (hp : Pos p) (ht : Tie p) :
    ¬Square d.u ∧ ∃ P Q : ℚ, 0 < P ∧ 0 < Q ∧
      (d.v:ℚ) = d.u * P^2 ∧ (d.w:ℚ) = d.u * Q^2 := by
  obtain ⟨i,j,k,h1,h2,h3⟩ := hd.odd_at_tie hn hH hp ht
  constructor
  · rw [h1]
    intro h
    have := power_even hn h
    omega
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast nonsquare_ne_zero hn
  refine ⟨|((n:ℚ)^j)/(n:ℚ)^i|, |((n:ℚ)^k)/(n:ℚ)^i|, ?_, ?_, ?_, ?_⟩
  · exact abs_pos.mpr (div_ne_zero (pow_ne_zero _ hn') (pow_ne_zero _ hn'))
  · exact abs_pos.mpr (div_ne_zero (pow_ne_zero _ hn') (pow_ne_zero _ hn'))
  · rw [h1,h2,sq_abs]
    push_cast
    rw [pow_succ, Nat.mul_comm 2, pow_mul, pow_succ _ (2*i), Nat.mul_comm 2, pow_mul]
    field_simp
    ring
  · rw [h1,h3,sq_abs]
    push_cast
    rw [pow_succ, Nat.mul_comm 2, pow_mul, pow_succ _ (2*i), Nat.mul_comm 2, pow_mul]
    field_simp
    ring

end Witness
end Dn.Direction
end

/- Section 17 and 18 additions -/

noncomputable section
namespace Dn.Direction

/-! Initial algebra of the two exclusion arguments. -/

/-- The smaller signed terminal solution cannot be the largest scaled entry
once the other entries have large product. The formulas give the positive roots. -/
theorem terminal_plus (A B C T U V W P Q : ℚ)
    (hu : U ≠ 0) (hv : V = U*P^2) (hw : W = U*Q^2)
    (ha : 0 < A) (hb : 0 < B) (hp : 0 < P) (hq : 0 < Q) (ht : 0 ≤ T)
    (hab : 2*|U| < A*B) (h1 : Q^2*A ≤ P^2*B) (h2 : P^2*B ≤ C)
    (he : (U*C - W*A - V*B)^2 = 4*V*W*(A*B+U))
    (hr : T^2 = A*B+U) :
    B = (T^2-U)/A ∧ C = Q^2*A + P^2*B + 2*P*Q*T ∧
    (P*T+Q*A)^2 = A*C+V ∧ (P*B+Q*T)^2 = B*C+W ∧ 0 < P*T+Q*A ∧ 0 < P*B+Q*T := by
  have h3 : 2*P*Q*T > Q^2*A := by
    have hl : A*B < 4*T^2 := by linarith only [neg_le_abs U, hab,hr, mul_pos ha hb]
    have hh := mul_lt_mul_of_pos_right hl (show 0 < P^2*Q^2 by positivity)
    have hxy := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Q^2*A by positivity)
    have lt : (Q^2*A)^2 < (2*P*Q*T)^2 := by linarith only [hh,hxy]
    exact lt_of_not_ge (fun h => (not_le_of_gt lt) (pow_le_pow_left₀ (by positivity) h 2))
  have hs : (C-Q^2*A-P^2*B)^2 = (2*P*Q*T)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    rw [hv,hw] at he
    linear_combination he - 4*U^2*P^2*Q^2*hr
  have hC : C = Q^2*A + P^2*B + 2*P*Q*T := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h <;> linarith only [h,h2,h3]
  refine ⟨?_,hC,?_,?_,by positivity,by positivity⟩
  · rw [eq_div_iff ha.ne']
    linarith only [hr]
  · rw [hv,hC]
    linear_combination P^2 * hr
  · rw [hw,hC]
    linear_combination Q^2 * hr

/-- Cleared inverse square identities in an arbitrary commutative ring.
They therefore hold for the polynomial and function-field substitutions. -/
theorem inverse_squares {R : Type*} [CommRing R] (D E K U V W r S J : R)
    (hr : r^2 = D*E+U) (hs : S^2 = D*K+U*V) (hj : J^2 = E*K+U*W) :
    (r*S+D*J)^2 - U^2*V = D*(2*D*E*K+U*V*E+U*W*D+U*K+2*r*S*J) ∧
    (E*S+r*J)^2 - U^2*W = E*(2*D*E*K+U*V*E+U*W*D+U*K+2*r*S*J) := by
  constructor
  · linear_combination S^2*hr + (D*E+U)*hs + D^2*hj
  · linear_combination J^2*hr + E^2*hs + (D*E+U)*hj

/-- Recovery of the old integer entries with either sign of the fixed twist.
The two sign hypotheses correspond to the asymptotic comparison at a strict step. -/
theorem inverse_step (D E F U V W r s t : ℤ)
    (hD : D ≠ 0) (hr : r^2 = D*E+U) (hs : s^2 = D*F+V) (ht : t^2 = E*F+W)
    (hS : 0 ≤ U * (r*s-D*t)) (hJ : 0 ≤ U * (r*t-E*s)) (hu : U ≠ 0) :
    let K := Eminus D E F U V W r s t
    let S := |r*s-D*t|
    let J := |r*t-E*s|
    r*S+D*J = |U| *s ∧ E*S+r*J = |U| *t ∧
      2*D*E*K+U*V*E+U*W*D+U*K+2*r*S*J = U^2*F := by
  intro K S J
  have signs : r*S+D*J = |U| *s ∧ E*S+r*J = |U| *t := by
    have h1 : |U| * S = U * (r*s-D*t) := (abs_mul _ _).symm.trans (abs_of_nonneg hS)
    have h2 : |U| * J = U * (r*t-E*s) := (abs_mul _ _).symm.trans (abs_of_nonneg hJ)
    have h3 : |U|^2 = U^2 := sq_abs _
    constructor
    · apply mul_left_cancel₀ (abs_ne_zero.mpr hu)
      linear_combination r*h1 + D*h2 + s*U*hr - s*h3
    · apply mul_left_cancel₀ (abs_ne_zero.mpr hu)
      linear_combination E*h1 + r*h2 + t*U*hr - t*h3
  have htw := (twisted_identities _ _ _ _ _ _ _ _ _ hr hs ht).2
  have hsq := (inverse_squares D E K U V W r S J hr
    ((sq_abs _).trans htw.1) ((sq_abs _).trans htw.2)).1
  refine ⟨signs.1,signs.2,?_⟩
  apply mul_left_cancel₀ hD
  rw [signs.1, mul_pow, sq_abs, hs] at hsq
  linear_combination -hsq


open Filter Topology

private theorem diff_product (a b c u v w r s t : ℝ)
    (ha : a ≠ 0) (hc : c ≠ 0)
    (hr : r^2 = a*b+u) (hs : s^2 = a*c+v) (ht : t^2 = b*c+w) :
    (u + v*(b/c) - w*(a/c) + (u*v)/(a*c)) * (a*c) = (r*s-a*t)*(r*s+a*t) := by
  rw [mul_comm (r*s-a*t), ← sq_sub_sq, mul_pow, mul_pow, hr,hs,ht]
  field_simp
  ring

private theorem strict_sign {A B C R S T : Seq} {U V W : ℤ}
    (hu : U ≠ 0) (ha : Tendsto (fun k => (A k:ℝ)) atTop atTop)
    (hc : Tendsto (fun k => (C k:ℝ)) atTop atTop)
    (hx : Tendsto (fun k => (A k:ℝ)/C k) atTop (𝓝 0))
    (hy : Tendsto (fun k => (B k:ℝ)/C k) atTop (𝓝 0))
    (he : ∀ᶠ k in atTop, 0 ≤ R k ∧ 0 ≤ S k ∧ 0 ≤ T k ∧
        (R k)^2 = A k * B k + U ∧ (S k)^2 = A k * C k + V ∧ (T k)^2 = B k * C k + W) :
    ∀ᶠ k in atTop, 0 ≤ U * (R k*S k - A k*T k) := by
  have t := (tendsto_const_nhds (x := (U:ℝ)*V)).div_atTop (ha.atTop_mul_atTop₀ hc)
  have lim := ((((hy.const_mul (V:ℝ)).const_add (U:ℝ)).sub
    (hx.const_mul (W:ℝ))).add t).const_mul (U:ℝ)
  simp only [mul_zero,add_zero,sub_zero] at lim
  have hpos : 0 < (U:ℝ)*U := mul_self_pos.mpr (by exact_mod_cast hu)
  filter_upwards [lim.eventually_const_lt hpos, ha.eventually (eventually_gt_atTop 0),
    hc.eventually (eventually_gt_atTop 0), he] with k h a c hh
  obtain ⟨r,s,t,hr,hs,ht⟩ := hh
  have hp := mul_pos h (mul_pos a c)
  rw [mul_assoc, diff_product _ _ _ _ _ _ (R k) (S k) (T k) a.ne' c.ne'
      (by exact_mod_cast hr) (by exact_mod_cast hs) (by exact_mod_cast ht), ← mul_assoc] at hp
  have h' := pos_of_mul_pos_left hp (by positivity)
  exact_mod_cast h'.le

variable {H : ℕ → ℝ} {p : Point}

/-- Both differences have the sign of the fixed twist, also for negative U. -/
theorem Witness.signs (d : Witness H p) (hH : Tendsto H atTop atTop) (hp : Pos p)
    (hx : p.x < p.z) (hy : p.y < p.z) :
    ∀ᶠ k in atTop, 0 ≤ d.u * (d.r k*d.s k - d.A k*d.t k) ∧
                     0 ≤ d.u * (d.r k*d.t k - d.B k*d.s k) := by
  obtain ⟨a,b,c⟩ := d.limits hH hp
  have hx' := d.a.ratio d.c hH hx
  have hy' := d.b.ratio d.c hH hy
  refine (strict_sign d.hu a c hx' hy' d.eqs).and
    (strict_sign (V:=d.w) (W:=d.v) d.hu b c hy' hx' ?_)
  filter_upwards [d.eqs] with k h
  obtain ⟨r,s,t,hr,hs,ht⟩ := h
  exact ⟨r,t,s,by rw [mul_comm (d.B k),hr],ht,hs⟩


/-- Exact recovery on the positive branch after a strict subtraction. -/
theorem Witness.recover (d : Witness H p) (hH : Tendsto H atTop atTop) (hp : Pos p)
    (hx : p.x < p.z) (hy : p.y < p.z) :
    let w := d.subtractZ hH hp hx hy
    ∀ᶠ k in atTop,
      d.r k*w.s k+d.A k*w.t k = |d.u| *d.s k ∧
      d.B k*w.s k+d.r k*w.t k = |d.u| *d.t k ∧
      2*d.A k*d.B k*w.C k+d.u*d.v*d.B k+d.u*d.w*d.A k+d.u*w.C k+
        2*d.r k*w.s k*w.t k = d.u^2*d.C k := by
  intro w
  filter_upwards [d.signs hH hp hx hy,d.a.1,d.eqs] with k es a h
  obtain ⟨_,_,_,hr,hs,ht⟩ := h
  exact inverse_step _ _ _ _ _ _ _ _ _ a.ne' hr hs ht es.1 es.2 d.hu

end Dn.Direction
end

noncomputable section
namespace Dn.Direction.Weight

/-! The two weights for Theorem 20. A packet holds the primary weight
and the fraction of it lost per unit of perturbation. -/

structure Packet where
  d : ℝ
  θ : ℝ

abbrev Weights := Triple Packet

def blend (P Q : Packet) : Packet :=
  ⟨P.d + Q.d, (P.d * P.θ + Q.d * Q.θ) / (P.d + Q.d)⟩

def secondary (ζ : ℝ) (P : Packet) := P.d * (1 - ζ * P.θ)

def advance (w : Weights) : Axis → Weights
  | .x => ⟨w.x,blend w.x w.y,blend w.x w.z⟩
  | .y => ⟨blend w.y w.x,w.y,blend w.y w.z⟩
  | .z => ⟨blend w.z w.x,blend w.z w.y,w.z⟩

def run (w : Weights) (word : List Axis) := word.foldl advance w

def Inside (l : ℝ) (P : Packet) : Prop := 0 < P.d ∧ l ≤ P.θ ∧ P.θ ≤ 2*l

def Wide (l : ℝ) (P Q : Packet) : Prop := l < P.θ ∨ l < Q.θ

structure Band (l : ℝ) (w : Weights) : Prop where
  x : Inside l w.x
  y : Inside l w.y
  z : Inside l w.z
  xy : Wide l w.x w.y
  xz : Wide l w.x w.z
  yz : Wide l w.y w.z

variable {l : ℝ} {w : Weights} {P Q : Packet}

theorem secondary_add (ζ : ℝ) (hp : 0 < P.d) (hq : 0 < Q.d) :
    secondary ζ (blend P Q) = secondary ζ P + secondary ζ Q := by
  have hh := add_pos hp hq
  simp only [secondary,blend]
  field_simp
  ring

theorem Wide.flip (h : Wide l P Q) : Wide l Q P := Or.symm h

theorem blend_bounds (hp : Inside l P) (hq : Inside l Q) (hh : Wide l P Q) :
    Inside l (blend P Q) ∧ l < (blend P Q).θ := by
  obtain ⟨a,b,c⟩ := hp
  obtain ⟨d,e,f⟩ := hq
  have ha := add_pos a d
  have h : l < (blend P Q).θ := by
    apply (lt_div_iff₀ ha).mpr
    rcases hh with h|h
    · linarith only [mul_lt_mul_of_pos_left h a,mul_le_mul_of_nonneg_left e d.le]
    · linarith only [mul_le_mul_of_nonneg_left b a.le,mul_lt_mul_of_pos_left h d]
  refine ⟨⟨ha,h.le,?_⟩,h⟩
  apply (div_le_iff₀ ha).mpr
  linarith only [mul_le_mul_of_nonneg_left c a.le,mul_le_mul_of_nonneg_left f d.le]

theorem Band.advance (h : Band l w) (i : Axis) : Band l (advance w i) := by
  cases i with
  | x =>
    obtain ⟨a,b⟩ := blend_bounds h.x h.y h.xy
    obtain ⟨c,d⟩ := blend_bounds h.x h.z h.xz
    exact ⟨h.x,a,c,Or.inr b,Or.inr d,Or.inl b⟩
  | y =>
    obtain ⟨a,b⟩ := blend_bounds h.y h.x h.xy.flip
    obtain ⟨c,d⟩ := blend_bounds h.y h.z h.yz
    exact ⟨a,h.y,c,Or.inl b,Or.inl b,Or.inr d⟩
  | z =>
    obtain ⟨a,b⟩ := blend_bounds h.z h.x h.xz.flip
    obtain ⟨c,d⟩ := blend_bounds h.z h.y h.yz.flip
    exact ⟨a,c,h.z,Or.inl b,Or.inl b,Or.inl d⟩

theorem Band.run (h : Band l w) (word : List Axis) : Band l (run w word) := by
  induction word generalizing w with
  | nil => exact h
  | cons i t ih => exact ih (h.advance i)

def slack (w : Weights) : Axis → ℝ
  | .x => w.y.θ + w.z.θ - w.x.θ
  | .y => w.x.θ + w.z.θ - w.y.θ
  | .z => w.x.θ + w.y.θ - w.z.θ

private theorem pair (hp : Inside l P) (hq : Inside l Q) (hh : Wide l P Q) :
    2*l < P.θ + Q.θ := by
  rcases hh with h|h <;> linarith only [h,hp.2.1,hq.2.1]

theorem Band.strict (h : Band l w) (i : Axis) : 0 < slack w i := by
  cases i with
  | x => exact sub_pos.mpr (h.x.2.2.trans_lt (pair h.y h.z h.yz))
  | y => exact sub_pos.mpr (h.y.2.2.trans_lt (pair h.x h.z h.xz))
  | z => exact sub_pos.mpr (h.z.2.2.trans_lt (pair h.x h.y h.xy))

theorem Band.margin (h : Band l w) {ζ : ℝ} (hz : 0 < ζ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ i, 2 * τ ≤ ζ * slack w i := by
  let m := min (slack w .x) (min (slack w .y) (slack w .z))
  have hm : 0 < m := lt_min (h.strict .x) (lt_min (h.strict .y) (h.strict .z))
  refine ⟨ζ * m / 2, by positivity, ?_⟩
  intro i
  have le : m ≤ slack w i := by
    cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_left le hz.le]

def unbalanced (α : ℝ) : Weights :=
  let p : Packet := ⟨(1+α)/2,1/(1+α)⟩
  ⟨p,p,⟨1,1⟩⟩

def balanced : Weights := ⟨⟨1,1/2⟩,⟨1,1/2⟩,⟨1,0⟩⟩

/-- The empty inverse word is allowed if the limiting exponents are unequal. -/
theorem unbalanced_band {α : ℝ} (ha : 0 < α) (h1 : α < 1) (word : List Axis) :
    Band (1/2) (run (unbalanced α) word) := by
  have hl : (1:ℝ)/2 < 1/(1+α) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hu : (1:ℝ)/(1+α) ≤ 2*(1/2) := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hp : Inside (1/2) ⟨(1+α)/2,1/(1+α)⟩ := ⟨by positivity,hl.le,hu⟩
  exact Band.run (w := unbalanced α)
    ⟨hp,hp,⟨by norm_num [unbalanced], by norm_num [unbalanced], by norm_num [unbalanced]⟩,
      Or.inl hl,Or.inl hl,Or.inl hl⟩ word

/-- With all exponents equal, the first inverse step keeps either AB or AC fixed. -/
theorem balanced_band (i : Axis) (hi : i ≠ .z) (word : List Axis) :
    Band (1/4) (run balanced (i :: word)) := by
  apply Band.run (w := advance balanced i)
  cases i
  · constructor <;> norm_num [Inside,Wide,advance,balanced,blend]
  · constructor <;> norm_num [Inside,Wide,advance,balanced,blend]
  · contradiction

end Dn.Direction.Weight
end

noncomputable section
namespace Dn.Direction.Persistent

/-! Section 18. Optimization of the box-volume expression and the surplus.
We write s for the positive square root of 1 + θ − μ and take the sorted
weights to be 1, θ, μ. The lattice point asymptotics are a separate step. -/

def V (I J D : ℝ) : ℝ :=
  (I-J)*(J+D)^2 + (2/3)*(J+D)^3 - (4/3)*D^3

def μ (θ s : ℝ) := 1 + θ - s^2

def den (θ s : ℝ) := 1 + 3*θ - s^3

def factor (θ s : ℝ) := 8*θ*μ θ s / (den θ s)^2

/-- Sorting the bounds oppositely to the weights minimizes their scalar product. -/
theorem rearrange {a b c I J D : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hji : J ≤ I) (hdj : D ≤ J) :
    let B := a*I+b*J+c*D
    B ≤ a*I+b*D+c*J ∧ B ≤ a*J+b*I+c*D ∧ B ≤ a*J+b*D+c*I ∧
    B ≤ a*D+b*I+c*J ∧ B ≤ a*D+b*J+c*I := by
  intro B
  have t1 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hji)
  have t2 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hdj)
  have t3 := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hji)
  have t4 := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hdj)
  dsimp only [B]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

variable {θ s : ℝ}

theorem den_pos (ht : 1 ≤ θ) (hs : 0 < s) (hu : s ≤ 1) : 0 < den θ s := by
  have h := pow_le_pow_left₀ hs.le hu 3
  unfold den
  linarith

theorem mu_le (hs : 0 < s) (hu : s ≤ 1) : θ ≤ μ θ s := by
  have h := pow_le_pow_left₀ hs.le hu 2
  unfold μ
  linarith

theorem factor_lower (ht : 1 ≤ θ) (hs : 0 < s) (hu : s ≤ 1) :
    8/9 ≤ factor θ s := by
  have hd := den_pos ht hs hu
  have eq : 9*θ*μ θ s - (den θ s)^2 =
      (1-s)^2 * (3*θ*(1+2*s) - (1+s+s^2)^2) := by
    unfold den μ
    ring
  have hl : 1+s+s^2 ≤ 1+2*s := by nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) hl 2
  have h3 := mul_le_mul_of_nonneg_right (show 1+2*s ≤ 3*θ by linarith)
    (show 0 ≤ 1+2*s by positivity)
  have hh : 0 ≤ 9*θ*μ θ s - (den θ s)^2 := by
    rw [eq]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  unfold factor
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- A sum of nonnegative terms measures the complete deficit from the optimum. -/
theorem deficit (I J D θ s : ℝ) :
    let d := den θ s
    let B := I + θ*J + μ θ s*D
    let k := J + D
    4*B^3 - 3*d^2*V I J D =
    (d*k - 2*B)^2 * (d*k+B) + d^2 * (2*D-s*k)^2 * (D+s*k) := by
  dsimp only [den,μ,V]
  ring

theorem upper (ht : 1 ≤ θ) (hs : 0 < s) (hu : s ≤ 1)
    {I J D : ℝ} (hi : 0 ≤ I) (hj : 0 ≤ J) (hd : 0 ≤ D) :
    6*θ*μ θ s * V I J D ≤ factor θ s * (I + θ*J + μ θ s*D)^3 := by
  have hden := den_pos ht hs hu
  have ht' : 0 < θ := by linarith
  have hm := ht'.trans_le (mu_le hs hu)
  have hl : 0 ≤ 4*(I + θ*J + μ θ s*D)^3 - 3*(den θ s)^2*V I J D := by
    rw [deficit]
    positivity
  have hh := mul_nonneg (show 0 ≤ 2*θ*μ θ s by positivity) hl
  unfold factor
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hh]

theorem maximum (ht : 1 ≤ θ) (hs : 0 < s) (hu : s ≤ 1) {B : ℝ} (hb : 0 < B) :
    ∃ I J D : ℝ, 0 < D ∧ D ≤ J ∧ J ≤ I ∧
      I + θ*J + μ θ s*D = B ∧ 6*θ*μ θ s*V I J D = factor θ s*B^3 := by
  have hd := den_pos ht hs hu
  let k := 2*B/den θ s
  let D := s*k/2
  let J := k-D
  let I := J+(θ-1)*k/2
  have hk : 0 < k := by unfold k; positivity
  have hk' : den θ s*k = 2*B := mul_div_cancel₀ _ hd.ne'
  have hg : I + θ*J + μ θ s*D = B := by
    unfold I J D μ
    unfold den at hk'
    linarith only [hk']
  have hkd : J+D = k := sub_add_cancel _ _
  have hD : 2*D-s*k = 0 := by unfold D; ring
  refine ⟨I,J,D, by unfold D; positivity, ?_, ?_, hg, ?_⟩
  · unfold J D
    linarith only [mul_le_mul_of_nonneg_right hu hk.le]
  · unfold I
    linarith only [mul_le_mul_of_nonneg_right ht hk.le]
  · have h := deficit I J D θ s
    simp only [hg,hkd,hk',sub_self,hD,zero_pow (by decide : 2 ≠ 0),
      zero_mul,mul_zero,add_zero] at h
    unfold factor
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination -2*θ*μ θ s*h

theorem surplus {C : ℝ} (hc : 8/9 ≤ C) :
    7/10 < C*(4*(12/10)^3 - (161/100)^3) - (101/100)^3 - 3*(61/100)^3 := by
  linarith only [hc]

end Dn.Direction.Persistent
end

noncomputable section
namespace Dn.Direction.Persistent

/-- The transformation from entry to Laurent exponents. -/
def shift {R : Type} [Add R] [Sub R] (q : Triple R) : Triple R :=
  ⟨q.y+q.z-q.x, q.x+q.z-q.y, q.x+q.y-q.z⟩

theorem shift_injective : Function.Injective (shift (R := ℤ)) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simp only [shift, Triple.mk.injEq] at *
  omega

def unshift (q : Point) : Point :=
  ⟨(q.y+q.z)/2,(q.x+q.z)/2,(q.x+q.y)/2⟩

theorem shift_left (q : Point) : unshift (shift q) = q := by
  cases q
  simp only [unshift,shift,Triple.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem shift_right (q : Point) : shift (unshift q) = q := by
  cases q
  simp only [unshift,shift,Triple.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem cone (q : Point) :
    (∃ p : Point, 0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z ∧ shift p = q) ↔
      0 ≤ q.y+q.z ∧ 0 ≤ q.x+q.z ∧ 0 ≤ q.x+q.y := by
  constructor
  · rintro ⟨p,h1,h2,h3,rfl⟩
    simp only [shift]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨unshift q,div_nonneg h1 (by norm_num),div_nonneg h2 (by norm_num),
      div_nonneg h3 (by norm_num),shift_right _⟩

def weights (p : Point) : Point := ⟨p.y+p.z,p.x+p.z,p.x+p.y⟩
def scalar (p q : Point) := p.x*q.x + p.y*q.y + p.z*q.z

theorem weight_shift (p q : Point) : scalar (weights p) (shift q) = 2*scalar p q := by
  simp only [scalar,weights,shift]
  ring

theorem weight_indep {p : Point} (hi : Indep p) : Indep (weights p) := by
  intro v hv
  have hh : dot ⟨v.y+v.z,v.x+v.z,v.x+v.y⟩ p = 0 := by
    dsimp only [dot,weights] at hv ⊢
    push_cast
    linarith only [hv]
  have h := hi _ hh
  simp only [eq_zeroVec_iff] at h ⊢
  omega

theorem weight_triangle {p : Point} (hp : Pos p) :
    0 < (weights p).x ∧ 0 < (weights p).y ∧ 0 < (weights p).z ∧
    (weights p).x < (weights p).y + (weights p).z ∧
    (weights p).y < (weights p).x + (weights p).z ∧
    (weights p).z < (weights p).x + (weights p).y := by
  obtain ⟨a,b,c⟩ := hp
  simp only [weights]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem scale_indep {p : Point} (hi : Indep p) {s : ℝ} (hs : s ≠ 0) :
    Indep ⟨s*p.x,s*p.y,s*p.z⟩ := by
  intro v hv
  apply hi
  apply mul_left_cancel₀ hs
  dsimp only [dot] at hv ⊢
  linarith only [hv]

/-- Every strict infinite path gives independent Laurent weights after any
finite sequence of positive steps and any positive common rescaling. -/
theorem later_indep {p q : Point} (w : Path p) (h : Reach p q) {s : ℝ} (hs : 0 < s) :
    RatIndep (weights ⟨s*q.x,s*q.y,s*q.z⟩) :=
  (weight_indep (scale_indep (w.indep.reachable h) hs.ne')).ratIndep

section Averages

variable {K : Type*} [Field K] [CharZero K]

/-- The four sign patterns with sign product one. -/
def compatible (a b c d : K) (i j : Bool) : K :=
  a + (if i then b else -b) + (if j then c else -c) + (if i = j then d else -d)

theorem projection (a b c d : K) :
    (compatible a b c d true true - compatible a b c d true false -
     compatible a b c d false true + compatible a b c d false false)/4 = d := by
  simp only [compatible, if_true,Bool.true_eq_false,Bool.false_eq_true,if_false]
  field_simp
  ring

/-- Independent signs for the eight radical layers. Each input is the
already weighted value of its own layer. -/
def signs (f : Bool → K) (i : Bool) : K := if i then f false + f true else f false - f true

def average (g : Bool → K) (b : Bool) : K :=
  if b then (g true - g false)/2 else (g true + g false)/2

theorem average_signs (f : Bool → K) (i : Bool) : average (signs f) i = f i := by
  cases i <;> simp only [average,signs,if_true,Bool.false_eq_true,if_false] <;> field_simp

def eval8 (f : Bool → Bool → Bool → K) (i j k : Bool) : K :=
  signs (fun a => signs (fun b => signs (f a b) k) j) i

theorem recover8 (f : Bool → Bool → Bool → K) (a b c : Bool) :
    average (fun k => average (fun j => average (fun i => eval8 f i j k) a) b) c = f a b c := by
  simp only [eval8,average_signs]

end Averages

/-- A fixed truncation at 4m is safely below both targeted thresholds.
This is the weighted inequality for one omitted Laurent term. -/
theorem truncation {m W x y z u v w : ℝ} (hm : 0 < m)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : 4*m < x+y+z) (hW : W ≤ 121/100*m) :
    W - (u*x+v*y+w*z) < 19/100*m := by
  linarith only [hm,ht,hW,mul_le_mul_of_nonneg_right hu hx,
    mul_le_mul_of_nonneg_right hv hy,mul_le_mul_of_nonneg_right hw hz]

theorem volume_surplus (θ s : ℝ) (ht : 1 ≤ θ) (hs : 0 < s) (hu : s ≤ 1) :
    7/10 < factor θ s * (4*(12/10)^3 - (161/100)^3) - (101/100)^3 - 3*(61/100)^3 :=
  surplus (factor_lower ht hs hu)

end Dn.Direction.Persistent
end

noncomputable section
namespace Dn.Direction.Weight

/-! Section 18 also uses the same weighted means for the normalized columns
of the matrix product. A packet now describes a column sum and one chosen
entry divided by the sum. -/

variable {w : Weights} {i j : Axis}

def Mass (w : Weights) := 0 < w.x.d ∧ 0 < w.y.d ∧ 0 < w.z.d

def Triangle (w : Weights) :=
  w.x.d ≤ w.y.d+w.z.d ∧ w.y.d ≤ w.x.d+w.z.d ∧ w.z.d ≤ w.x.d+w.y.d

def Smallest (w : Weights) (i : Axis) := ∀ j, (coord w i).d ≤ (coord w j).d

def Interval (w : Weights) (l u : ℝ) :=
  ∀ i, l ≤ (coord w i).θ ∧ (coord w i).θ ≤ u

theorem Mass.coord_pos (h : Mass w) (i : Axis) : 0 < (coord w i).d := by
  rcases h with ⟨x,y,z⟩
  cases i <;> assumption

theorem masses_step (h : Mass w) (ht : Triangle w) (i : Axis) :
    Mass (advance w i) ∧ Triangle (advance w i) ∧ Smallest (advance w i) i := by
  rcases h with ⟨x,y,z⟩
  rcases ht with ⟨a,b,c⟩
  refine ⟨?_,?_,?_⟩
  · cases i <;> simp only [Mass,advance,blend] <;> exact ⟨by linarith, by linarith, by linarith⟩
  · cases i <;> simp only [Triangle,advance,blend] <;> exact ⟨by linarith, by linarith, by linarith⟩
  · intro j
    cases i <;> cases j <;> simp only [coord,advance,blend] <;> linarith

theorem change_bound (h : Mass w) (ht : Triangle w) (hi : Smallest w i) (hne : i ≠ j)
    (k : Axis) : (coord w k).d ≤ 2*(coord w j).d := by
  have sm := hi j
  rcases h with ⟨x,y,z⟩
  rcases ht with ⟨a,b,c⟩
  cases i <;> cases j <;> cases k <;> simp only [coord] at * <;> first | contradiction | linarith

theorem update_other (w : Weights) {j k : Axis} (h : j ≠ k) :
    coord (advance w j) k = blend (coord w j) (coord w k) := by
  cases j <;> cases k <;> first | rfl | contradiction

theorem update_same (w : Weights) (j : Axis) : coord (advance w j) j = coord w j := by
  cases j <;> rfl

theorem next_bound (h : Mass w) (ht : Triangle w) (hi : Smallest w i) (hne : i ≠ j)
    (k : Axis) : (coord (advance w j) k).d ≤ 3*(coord (advance w j) j).d := by
  rw [update_same]
  by_cases hk : j = k
  · subst k
    rw [update_same]
    linarith only [h.coord_pos j]
  · rw [update_other _ hk]
    simp only [blend]
    linarith only [change_bound h ht hi hne k]

theorem interval_step (h : Mass w) {l u : ℝ} (hw : Interval w l u) (j : Axis) :
    Interval (advance w j) l u := by
  intro k
  by_cases hk : j = k
  · subst k
    rw [update_same]
    exact hw j
  rw [update_other _ hk]
  have x := h.coord_pos j
  have y := h.coord_pos k
  simp only [blend]
  constructor
  · apply (le_div_iff₀ (add_pos x y)).mpr
    linarith only [mul_le_mul_of_nonneg_left (hw j).1 x.le,
      mul_le_mul_of_nonneg_left (hw k).1 y.le]
  · apply (div_le_iff₀ (add_pos x y)).mpr
    linarith only [mul_le_mul_of_nonneg_left (hw j).2 x.le,
      mul_le_mul_of_nonneg_left (hw k).2 y.le]

/-- At every change of label each column contains a proportion at least one third
of the newly selected column. Thus every common containing interval can be
replaced by one of width two thirds as large. -/
theorem contraction (h : Mass w) (ht : Triangle w) (hi : Smallest w i) (hne : i ≠ j)
    {l u : ℝ} (hw : Interval w l u) :
    ∃ a b : ℝ, Interval (advance w j) a b ∧ b-a = (2/3)*(u-l) := by
  refine ⟨((coord w j).θ + 2*l)/3,((coord w j).θ + 2*u)/3, ?_, by ring⟩
  intro k
  obtain ⟨hl,hu⟩ := hw j
  by_cases he : j = k
  · subst k
    rw [update_same]
    exact ⟨by linarith,by linarith⟩
  rw [update_other _ he]
  have h1 := sub_nonneg.mpr (change_bound h ht hi hne k)
  have x := h.coord_pos j
  have y := h.coord_pos k
  simp only [blend]
  constructor
  · apply (le_div_iff₀ (add_pos x y)).mpr
    linarith only [mul_nonneg h1 (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_left (hw k).1 y.le]
  · apply (div_le_iff₀ (add_pos x y)).mpr
    linarith only [mul_nonneg h1 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left (hw k).2 y.le]

end Dn.Direction.Weight
end

noncomputable section
namespace Dn.Direction.Weight
open Filter Topology

variable {p : Point}

theorem later_change (w : Path p) (m : ℕ) :
    ∃ k ≥ m, w.pick k ≠ w.pick (k+1) := by
  by_contra h
  have same (t : ℕ) : w.pick (m+t) = w.pick m := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Nat.add_succ]
      have h1 : w.pick (m+t) = w.pick (m+t+1) :=
        by_contra (fun he => h ⟨_,Nat.le_add_right m t,he⟩)
      exact h1.symm.trans ih
  have fixed (i : Axis) : i = w.pick m := by
    obtain ⟨k,hk,h1⟩ := w.recurrent i m
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    exact h1.symm.trans (same t)
  exact Axis.noConfusion ((fixed .x).trans (fixed .y).symm)

/-- Iterating the contraction along an infinite word, without any bound on
the lengths of runs of equal letters. The initial weights can represent
any one row of the identity matrix and unit column sums. -/
theorem narrow (w : Path p) (W : ℕ → Weights)
    (init : Mass (W 0)) (tri : Triangle (W 0)) (unit : Interval (W 0) 0 1)
    (stepW : ∀ k, W (k+1) = advance (W k) (w.pick k)) (n : ℕ) :
    ∃ k l u, (∀ j ≥ k, Interval (W j) l u) ∧ u-l = (2/3:ℝ)^n := by
  have inv (k : ℕ) : Mass (W k) ∧ Triangle (W k) := by
    induction k with
    | zero => exact ⟨init,tri⟩
    | succ k ih =>
      rw [stepW]
      have h := masses_step ih.1 ih.2 (w.pick k)
      exact ⟨h.1,h.2.1⟩
  have stays {l u : ℝ} {k : ℕ} (h : Interval (W k) l u) : ∀ j ≥ k, Interval (W j) l u := by
    intro j hj
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
    induction t with
    | zero => exact h
    | succ t ih =>
      rw [Nat.add_succ,stepW]
      exact interval_step (inv _).1 (ih (Nat.le_add_right k t)) _
  induction n with
  | zero => exact ⟨0,0,1,stays unit,by simp⟩
  | succ n ih =>
    obtain ⟨m,l,u,h,he⟩ := ih
    obtain ⟨k,hk,hk'⟩ := later_change w m
    have least : Smallest (W (k+1)) (w.pick k) := by
      rw [stepW]
      exact (masses_step (inv k).1 (inv k).2 _).2.2
    obtain ⟨a,b,hab,heq⟩ := contraction (inv (k+1)).1 (inv (k+1)).2 least hk'
      (h (k+1) (by omega))
    rw [← stepW] at hab
    exact ⟨_,a,b,stays hab,by rw [heq,he,pow_succ']⟩

/-- Each column converges to the entry common to the nested hulls. -/
theorem column_limit (w : Path p) (W : ℕ → Weights)
    (init : Mass (W 0)) (tri : Triangle (W 0)) (unit : Interval (W 0) 0 1)
    (stepW : ∀ k, W (k+1) = advance (W k) (w.pick k))
    (y : ℝ) (hull : ∀ k l u, Interval (W k) l u → l ≤ y ∧ y ≤ u) (i : Axis) :
    Tendsto (fun k => (coord (W k) i).θ) atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (show (2/3:ℝ) < 1 by norm_num)
  obtain ⟨k,l,u,h,heq⟩ := narrow w W init tri unit stepW n
  filter_upwards [eventually_ge_atTop k] with j hj
  obtain ⟨a,b⟩ := hull j l u (h j hj)
  obtain ⟨c,d⟩ := h j hj i
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith, by linarith⟩


def volume (w : Weights) (q : Point) := w.x.d*q.x + w.y.d*q.y + w.z.d*q.z
def row (w : Weights) (q : Point) :=
  w.x.d*w.x.θ*q.x + w.y.d*w.y.θ*q.y + w.z.d*w.z.θ*q.z

private theorem blend_id {P Q : Packet} (a : 0 < P.d) (b : 0 < Q.d) :
    (blend P Q).d*(blend P Q).θ = P.d*P.θ + Q.d*Q.θ :=
  mul_div_cancel₀ _ (add_pos a b).ne'

theorem preserve (w : Weights) (q : Point) (h : Mass w) (i : Axis) :
    volume (advance w i) (step q i) = volume w q ∧ row (advance w i) (step q i) = row w q := by
  rcases h with ⟨x,y,z⟩
  constructor
  · cases i <;> simp only [volume,step,advance,blend] <;> ring
  · cases i <;> simp only [row,step,advance,blend_id x y,blend_id x z,blend_id y x,
      blend_id y z,blend_id z x,blend_id z y] <;> ring

private theorem inside_ratio (w : Weights) (q : Point) (h : Mass w) (hp : Pos q)
    (l u : ℝ) (hw : Interval w l u) :
    l ≤ row w q / volume w q ∧ row w q / volume w q ≤ u := by
  obtain ⟨x,y,z⟩ := h
  obtain ⟨a,b,c⟩ := hp
  have hh : 0 < volume w q := by unfold volume; positivity
  obtain ⟨x1,x2⟩ := hw .x
  obtain ⟨y1,y2⟩ := hw .y
  obtain ⟨z1,z2⟩ := hw .z
  simp only [coord] at x1 x2 y1 y2 z1 z2
  rw [le_div_iff₀ hh, div_le_iff₀ hh]
  unfold row volume
  constructor
  · linarith only [mul_le_mul_of_nonneg_left x1 (mul_pos x a).le,
      mul_le_mul_of_nonneg_left y1 (mul_pos y b).le, mul_le_mul_of_nonneg_left z1 (mul_pos z c).le]
  · linarith only [mul_le_mul_of_nonneg_left x2 (mul_pos x a).le,
      mul_le_mul_of_nonneg_left y2 (mul_pos y b).le, mul_le_mul_of_nonneg_left z2 (mul_pos z c).le]

theorem normalized_limit (w : Path p) (W : ℕ → Weights)
    (init : Mass (W 0)) (tri : Triangle (W 0)) (unit : Interval (W 0) 0 1)
    (stepW : ∀ k, W (k+1) = advance (W k) (w.pick k)) (i : Axis) :
    Tendsto (fun k => (coord (W k) i).θ) atTop (𝓝 (row (W 0) p / volume (W 0) p)) := by
  apply column_limit w W init tri unit stepW
  intro k l u hw
  have h : Mass (W k) ∧ Triangle (W k) ∧ volume (W k) (w.state k) = volume (W 0) p ∧
      row (W k) (w.state k) = row (W 0) p := by
    clear hw
    induction k with
    | zero => rw [w.initial]; exact ⟨init,tri,rfl,rfl⟩
    | succ k ih =>
      rw [stepW,w.next]
      have h := masses_step ih.1 ih.2.1 (w.pick k)
      have e := preserve (W k) (w.state k) ih.1 (w.pick k)
      exact ⟨h.1,h.2.1,e.1.trans ih.2.2.1,e.2.trans ih.2.2.2⟩
  rw [← h.2.2.1, ← h.2.2.2]
  exact inside_ratio _ _ h.1 (w.pos k) l u hw


def initialRow : Axis → Weights
  | .x => ⟨⟨1,1⟩,⟨1,0⟩,⟨1,0⟩⟩
  | .y => ⟨⟨1,0⟩,⟨1,1⟩,⟨1,0⟩⟩
  | .z => ⟨⟨1,0⟩,⟨1,0⟩,⟨1,1⟩⟩

/-- Each column of the inverse matrix product, divided by its sum, converges
coordinatewise to the original normalized direction. Here j is the row and
i is the column. -/
theorem inverse_columns (w : Path p) (W : ℕ → Weights) (i j : Axis)
    (start : W 0 = initialRow j)
    (stepW : ∀ k, W (k+1) = advance (W k) (w.pick k)) :
    Tendsto (fun k => (coord (W k) i).θ) atTop (𝓝 (coord p j / total p)) := by
  have a : Mass (W 0) := by rw [start]; cases j <;> norm_num [Mass,initialRow]
  have b : Triangle (W 0) := by rw [start]; cases j <;> norm_num [Triangle,initialRow]
  have c : Interval (W 0) 0 1 := by
    rw [start]
    intro k
    cases j <;> cases k <;> norm_num [coord,initialRow]
  have h := normalized_limit w W a b c stepW i
  rw [start] at h
  cases j <;> simpa [volume,row,initialRow,coord,total] using h

end Dn.Direction.Weight
end
end

/-! Source module Dn.Gap -/
section
/-!
An effective form of the elementary gap in Section 1. Everything here uses
integer arithmetic, except for the standard transfer of a square from ℚ to ℤ.
The estimates also allow the first shifted product to be zero.
-/

namespace Dn
namespace Gap

set_option maxHeartbeats 1500000

private lemma unit_abs {x : ℤ} (h : x ≠ 0) : 1 ≤ |x| := by
  have hh := abs_pos.mpr h
  omega

private lemma small_mul {x y k : ℤ} (hy : k < y) (hk : 0 ≤ k)
    (h : |x * y| ≤ k) : x = 0 := by
  by_contra hn
  rw [abs_mul, abs_of_nonneg (show 0 ≤ y by omega)] at h
  have := mul_le_mul_of_nonneg_right (unit_abs hn) (show 0 ≤ y by omega)
  linarith

private lemma sq_cancel {n X r : ℤ} (h : X^2 = n * r^2) (hr : r ≠ 0) : IsSquare n := by
  rw [← Rat.isSquare_intCast_iff]
  have h' : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  refine ⟨(X : ℚ) / r, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h' h'), ← sq, ← sq]
  exact_mod_cast h.symm

private lemma big_powers {N : ℤ} (hp : 0 < N) : N ≤ N^2 ∧ N^2 ≤ N^4 ∧ N^4 ≤ N^5 := by
  have h : 1 ≤ N := by omega
  exact ⟨by simpa using pow_le_pow_right₀ h (show 1 ≤ 2 by decide),
    pow_le_pow_right₀ h (by decide), pow_le_pow_right₀ h (by decide)⟩

private lemma sq_lower {n a b z : ℤ} (ha : 0 < a) (hb : 2*|n| ≤ b)
    (hz : z^2 = a*b+n) : a*b ≤ 2*z^2 := by
  have hab := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (show 0 ≤ b by have := abs_nonneg n; omega)
  linarith only [hab,hb,neg_le_abs n,hz]

private lemma cross_sq {n p c d S X z : ℤ}
    (hS : S^2 = p*c+n) (hX : X^2 = p*d+n) (hz : z^2 = c*d+n) :
    (S*X-p*z)*(S*X+p*z) = n*(p*(c+d-p)+n) := by
  rw [mul_comm (S*X-p*z), ← sq_sub_sq, mul_pow, mul_pow, hS,hX,hz]
  ring

private lemma cross_id {n p c d S X z : ℤ}
    (hS : S^2 = p*c+n) (hX : X^2 = p*d+n) (hz : z^2 = c*d+n) :
    p*(2*z*(S*X-p*z) - n*(c+d-p)) = n^2-(S*X-p*z)^2 := by
  linear_combination cross_sq hS hX hz

/-- Distinct integer errors, including the zero-root case. -/
theorem errors_ne {n a b c d X Y r z : ℤ} (hn : ¬ IsSquare n)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hr : r^2 = a*b+n)
    (hX : a*(2*z*X - n*(c+d-a)) = n^2-X^2)
    (hY : b*(2*z*Y - n*(c+d-b)) = n^2-Y^2) : X ≠ Y := by
  intro h
  subst Y
  have h0 : (a-b)*(X^2 - n*(a*b+n)) = 0 := by
    linear_combination -b * hX + a * hY
  have he := (mul_eq_zero.mp h0).resolve_left (by omega)
  have he' : X^2 = n*r^2 := by rw [hr]; linarith only [he]
  by_cases hr0 : r = 0
  · have hX0 : X = 0 := by rw [hr0] at he'; nlinarith only [he']
    have hnn : n = -(a*b) := by rw [hr0] at hr; linarith only [hr]
    rw [hX0, hnn] at hX
    have hc : 0 < a^2*b*(c+d-a-b) :=
      mul_pos (mul_pos (by positivity) (by omega)) (by omega)
    linarith only [hX,hc]
  · exact hn (sq_cancel he' hr0)

private lemma err_bd {n p c d S X z : ℤ}
    (hp : 0 < p) (hpc : p < c) (hcd : c < d) (hn : |n| ≤ c)
    (hS : S^2 = p*c+n) (hX : X^2 = p*d+n) (hz : z^2 = c*d+n)
    (hS0 : 0 ≤ S) (hX0 : 0 ≤ X) (hz0 : 0 ≤ z)
    (hl : c*d ≤ 2*z^2) : (S*X-p*z)^2*c ≤ 18*|n|^2*d := by
  have hd : 0 < d := by omega
  have hab : |p*(c+d-p)+n| ≤ 3*p*d := by
    have h1 := mul_le_mul_of_nonneg_left (show 0 ≤ c+d-p by omega) hp.le
    have h2 := mul_le_mul_of_nonneg_left (show c+d-p ≤ 2*d by omega) hp.le
    have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ p by omega) hd.le
    rw [abs_le]
    constructor <;> linarith only [h1,h2,h3,le_abs_self n,neg_le_abs n,hn,hcd]
  have he : |S*X-p*z| *(p*z) ≤ 3*|n| *p*d := by
    calc
      _ ≤ |S*X-p*z| *|S*X+p*z| := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact le_trans (le_add_of_nonneg_left (mul_nonneg hS0 hX0)) (le_abs_self _)
      _ = |n| *|p*(c+d-p)+n| := by rw [← abs_mul,cross_sq hS hX hz,abs_mul]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hab (abs_nonneg n)]
  have he2 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (mul_nonneg hp.le hz0)) he 2
  rw [mul_pow, sq_abs] at he2
  have h1 := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (S*X-p*z)^2*p^2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < p^2*d by positivity)
  linarith only [he2,h1]

private lemma rem_bd {n a p c d X R : ℤ}
    (ha : 0 < a) (hap : a ≤ p) (hpc : p < c) (hcd : c < d)
    (hX : X^2*c ≤ 18*|n|^2*d) (hR : p*R = n^2-X^2) :
    |R| *a*c ≤ 19*|n|^2*d := by
  have hc : 0 < c := by omega
  calc
    _ ≤ |p*R| *c := by
      rw [abs_mul, abs_of_pos (show 0 < p by omega),mul_comm p]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hap (abs_nonneg _)) hc.le
    _ ≤ (n^2+X^2)*c := by
      rw [hR]
      apply mul_le_mul_of_nonneg_right _ hc.le
      have h := abs_sub (n^2) (X^2)
      rw [abs_of_nonneg (sq_nonneg n), abs_of_nonneg (sq_nonneg X)] at h
      exact h
    _ ≤ _ := by
      rw [sq_abs] at hX ⊢
      linarith only [hX, mul_le_mul_of_nonneg_left hcd.le (sq_nonneg n)]

private lemma crude_gap {n a b c d X Y z : ℤ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hz : 0 ≤ z) (hne : X ≠ Y)
    (hX : a*(2*z*X - n*(c+d-a)) = n^2-X^2)
    (hY : b*(2*z*Y - n*(c+d-b)) = n^2-Y^2)
    (h1 : X^2*c ≤ 18*|n|^2*d) (h2 : Y^2*c ≤ 18*|n|^2*d) :
    2*z*a*c ≤ |n| * b*a*c + 38*|n|^2*d := by
  let R := 2*z*X - n*(c+d-a)
  let S := 2*z*Y - n*(c+d-b)
  have he : 2*z*(X-Y) = R-S+n*(b-a) := by unfold R S; ring
  have hc : 0 < c := by omega
  have h3 : 2*z ≤ |R| + |S| + |n| * b := by
    calc
      _ ≤ |2*z*(X-Y)| := by
        rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*z by omega)]
        simpa using mul_le_mul_of_nonneg_left (unit_abs (sub_ne_zero.mpr hne))
          (show 0 ≤ 2*z by omega)
      _ ≤ _ := by
        rw [he]
        apply le_trans (abs_add_le _ _)
        apply add_le_add (abs_sub R S)
        rw [abs_mul,abs_of_nonneg (show 0 ≤ b-a by omega)]
        exact mul_le_mul_of_nonneg_left (by omega) (abs_nonneg n)
  have hr : |R| *a*c ≤ 19*|n|^2*d := rem_bd ha le_rfl (lt_trans hab hbc) hcd h1 hX
  have hs : |S| *a*c ≤ 19*|n|^2*d := rem_bd ha hab.le hbc hcd h2 hY
  linarith only [hr,hs,mul_le_mul_of_nonneg_right h3 (mul_pos ha hc).le]

private lemma finish_gap {N a b c d z : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hz : 0 ≤ z)
    (hl : c*d ≤ 2*z^2) (hb : N*b ≤ z)
    (h : 2*z*a*c ≤ N*b*a*c + 38*N^2*d) : a^2*c^3 ≤ 3000*N^4*d := by
  have hu : z*a*c ≤ 38*N^2*d := by
    linarith only [h,mul_le_mul_of_nonneg_right hb (mul_pos ha hc).le]
  have hu2 := pow_le_pow_left₀ (by positivity) hu 2
  have hl2 := mul_le_mul_of_nonneg_right hl (show 0 ≤ a^2*c^2 by positivity)
  apply le_of_mul_le_mul_right _ hd
  linarith only [hu2,hl2,show 0 ≤ N^4*d^2 by positivity]

/-- The nonzero factor of the defect controls its companion. -/
theorem defect_identity {n b c d t y z : ℤ}
    (ht : t^2 = b*c+n) (hy : y^2 = b*d+n) (hz : z^2 = c*d+n) :
    (n*(b+c+d)+2*b*c*d-2*t*y*z) * (n*(b+c+d)+2*b*c*d+2*t*y*z) =
      n^2*((b+c-d)^2-4*t^2) := by
  rw [mul_comm (_ - _),← sq_sub_sq, mul_pow, mul_pow, mul_pow, ht,hy,hz]
  ring

private lemma defect_regular {n b c d t y z : ℤ} (hn : 0 < |n|)
    (hbc : b < c) (hcd : c < d) (hb : 18*|n|^4 < b) (hc : 4*|n| < c)
    (hd : d ≤ 2*|n|^2*c) (ht0 : 0 ≤ t) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (ht : t^2 = b*c+n) (hy : y^2 = b*d+n) (hz : z^2 = c*d+n) :
    d = b+c+2*t := by
  have hb0 : 0 < b := by linarith only [hb, show 0 ≤ |n|^4 by positivity]
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  let P := n*(b+c+d)+2*b*c*d+2*t*y*z
  let M := n*(b+c+d)+2*b*c*d-2*t*y*z
  have hp : b*c*d ≤ P := by
    have h1 : |n*(b+c+d)| ≤ b*c*d := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ b+c+d by omega)]
      have h2 := mul_le_mul_of_nonneg_left (show b+c+d ≤ 3*d by omega) hn.le
      have h3 := mul_le_mul_of_nonneg_right (show 3*|n| ≤ c by omega) hd0.le
      have h4 := mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) (mul_pos hc0 hd0).le
      linarith only [h2,h3,h4]
    unfold P
    linarith only [neg_le_abs (n*(b+c+d)),h1,show 0 ≤ 2*t*y*z by positivity]
  have hq : |(b+c-d)^2-4*t^2| ≤ 9*d^2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (show |b+c-d| ≤ d by rw [abs_le]; omega) 2
    rw [sq_abs] at h1
    have h2 : b*c ≤ d*d := mul_le_mul (by omega) hcd.le hc0.le hd0.le
    have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) hd0.le
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (b+c-d),sq_nonneg t,ht,h1,h2,h3,
      le_abs_self n,hc,hcd]
  have hlarge : 9*|n|^2*d^2 < P := by
    have h1 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 9*|n|^2*d by positivity)
    have h2 := mul_lt_mul_of_pos_right hb (mul_pos hc0 hd0)
    linarith only [h1,h2,hp]
  have hM : M = 0 := by
    apply small_mul hlarge (by positivity)
    unfold M P
    rw [defect_identity ht hy hz,abs_mul,abs_pow]
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg |n|)]
  have he : n^2*((b+c-d)^2-4*t^2) = 0 := by
    rw [← defect_identity ht hy hz]
    change M*P=0
    rw [hM,zero_mul]
  have he' : (b+c-d-2*t)*(b+c-d+2*t) = 0 := by
    have hf := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 (abs_pos.mp hn))
    linarith only [hf]
  have ht2 : b < 2*t := by
    by_contra! h
    have h1 := pow_le_pow_left₀ (show 0 ≤ 2*t by omega) h 2
    have h2 := mul_lt_mul_of_pos_left hbc hb0
    linarith only [h1,h2,sq_nonneg b,sq_lower hb0 (show 2*|n| ≤ c by omega) ht]
  rcases mul_eq_zero.mp he' with h|h <;> omega

private lemma force_ratio {N b c d z t : ℤ} (hN : 0 < N)
    (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (hz0 : 0 ≤ z) (ht0 : 0 ≤ t) (hz : c*d ≤ 2*z^2) (ht : b*c ≤ 2*t^2)
    (hsmall : z < N*b) : c ≤ 2*N*b ∧ c ≤ 4*N*t ∧ d ≤ 2*N^2*c := by
  have hc : 0 < c := by omega
  have hc' : c ≤ 2*z := by
    by_contra! h
    have h1 := pow_le_pow_left₀ (show 0 ≤ 2*z by omega) h.le 2
    linarith only [h1,hz,mul_lt_mul_of_pos_left hcd hc,sq_nonneg z]
  have hb' : b ≤ 2*t := by
    by_contra! h
    have h1 := pow_le_pow_left₀ (show 0 ≤ 2*t by omega) h.le 2
    linarith only [h1,ht,mul_lt_mul_of_pos_left hbc hb,sq_nonneg t]
  have hz' : z ≤ N*c := le_trans hsmall.le (mul_le_mul_of_nonneg_left hbc.le hN.le)
  refine ⟨by linarith only [hc',hsmall],?_,?_⟩
  · linarith only [hc', hsmall, mul_le_mul_of_nonneg_left hb' hN.le]
  · apply le_of_mul_le_mul_left _ hc
    linarith only [hz,pow_le_pow_left₀ hz0 hz' 2]

private lemma cross_close {n a b c r s t : ℤ}
    (hn : 0 < |n|) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hc : 4*|n| < c) (hct : c ≤ 4*|n| *t)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hr : r^2 = a*b+n) (hs : s^2 = a*c+n) (ht : t^2 = b*c+n) :
    |a*t-r*s| ≤ 12*|n|^2 := by
  have hc0 : 0 < c := by omega
  have hh : |a*(b+c-a)+n| ≤ 3*a*c := by
    have h1 := mul_le_mul_of_nonneg_left (show 0 ≤ b+c-a by omega) ha.le
    have h2 := mul_le_mul_of_nonneg_left (show b+c-a ≤ 2*c by omega) ha.le
    have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hc0.le
    rw [abs_le]
    constructor <;> linarith only [h1,h2,h3,le_abs_self n,neg_le_abs n,hc,hn]
  have hb : |a*t-r*s| *(a*t) ≤ |n| *(3*a*c) := by
    calc
      _ ≤ |r*s-a*t| *|r*s+a*t| := by
        rw [abs_sub_comm (a*t)]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact le_trans (le_add_of_nonneg_left (mul_nonneg hr0 hs0)) (le_abs_self _)
      _ = |n| *|a*(b+c-a)+n| := by rw [← abs_mul,cross_sq hr hs ht,abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hn.le
  apply le_of_mul_le_mul_right _ (mul_pos ha hc0)
  linarith only [mul_le_mul_of_nonneg_left hct (mul_nonneg (abs_nonneg (a*t-r*s)) ha.le),
    mul_le_mul_of_nonneg_left hb hn.le]

private lemma impossible_regular {n a b c d r s t x : ℤ}
    (hn : 0 < |n|) (ha : 0 < a) (hab : a < b) (hcd : c < d)
    (hc : 2000*|n|^4 < c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hx0 : 0 ≤ x)
    (hr : r^2 = a*b+n) (hs : s^2 = a*c+n) (ht : t^2 = b*c+n) (hx : x^2 = a*d+n)
    (hclose : |a*t-r*s| ≤ 12*|n|^2) (hd : d = b+c+2*t) : False := by
  obtain ⟨h1,h2,_⟩ := big_powers hn
  have hxlarge : 25*|n|^2 < x := by
    by_contra! h
    have h3 := pow_le_pow_left₀ hx0 h 2
    have h4 := sq_lower ha (show 2*|n| ≤ d by omega) hx
    have h5 := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (show 0 ≤ d by omega)
    linarith only [h3,h4,h5,hcd,hc,show 0 ≤ |n|^4 by positivity]
  have he : (x-r-s)*(x+r+s) = 2*(a*t-r*s)-n := by
    linear_combination hx - hr - hs + a*hd
  have he' : x-r-s = 0 := by
    apply small_mul (k := 25*|n|^2) (y := x+r+s) (by omega) (by positivity)
    rw [he,abs_le]
    rw [abs_le] at hclose
    constructor <;> linarith only [hclose,h1,le_abs_self n,neg_le_abs n]
  rw [he',zero_mul] at he
  have H : n*(4*a*(b+c+t-a)+3*n) = 0 := by
    linear_combination -4 * cross_sq hr hs ht + 2 * (r*s+a*t) * he - n * he
  have H' := (mul_eq_zero.mp H).resolve_left (abs_pos.mp hn)
  have h4 := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (show 0 ≤ b+c+t-a by omega)
  linarith only [H',h4,hab,ht0,hc,h1,h2,hn,neg_le_abs n]

private lemma nonneg_root {q : ℤ} (h : Square q) : ∃ t : ℤ, 0 ≤ t ∧ t^2=q := by
  obtain ⟨t,ht⟩ := h
  exact ⟨|t|,abs_nonneg _,by rw [sq_abs,ht]⟩

private theorem cubic_aux {n a b c d : ℤ} (hn : ¬ Square n)
    (hq : Valid n ⟨a,b,c,d⟩) (hc : 2000*|n|^5 < c) : a^2*c^3 ≤ 3000*|n|^4*d := by
  have hn0 := abs_pos.mpr (nonsquare_ne_zero hn)
  have hn' : ¬ IsSquare n := by
    rintro ⟨m,hm⟩
    exact hn ⟨m,by rw [sq,← hm]⟩
  obtain ⟨h1,h2,h3⟩ := big_powers hn0
  have ha : 0 < a := hq.pos
  have hab : a < b := hq.ab
  have hbc : b < c := hq.bc
  have hcd : c < d := hq.cd
  have hb : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  obtain ⟨r, hr0, hr⟩ := nonneg_root hq.sab
  obtain ⟨s, hs0, hs⟩ := nonneg_root hq.sac
  obtain ⟨t, ht0, ht⟩ := nonneg_root hq.sbc
  obtain ⟨x, hx0, hx⟩ := nonneg_root hq.sad
  obtain ⟨y, hy0, hy⟩ := nonneg_root hq.sbd
  obtain ⟨z, hz0, hz⟩ := nonneg_root hq.scd
  change r^2 = a*b+n at hr
  change s^2 = a*c+n at hs
  change t^2 = b*c+n at ht
  change x^2 = a*d+n at hx
  change y^2 = b*d+n at hy
  change z^2 = c*d+n at hz
  have hl := sq_lower hc0 (show 2*|n| ≤ d by omega) hz
  by_cases h : |n| *b ≤ z
  · have hX := cross_id hs hx hz
    have hY := cross_id ht hy hz
    have hne := errors_ne hn' ha hab hbc hcd hr hX hY
    have hU := err_bd ha (lt_trans hab hbc) hcd (by omega) hs hx hz hs0 hx0 hz0 hl
    have hV := err_bd hb hbc hcd (by omega) ht hy hz ht0 hy0 hz0 hl
    exact finish_gap ha hc0 hd0 hz0 hl h (crude_gap ha hab hbc hcd hz0 hne hX hY hU hV)
  · obtain ⟨hcb,hct,hd⟩ := force_ratio hn0 hb hbc hcd hz0 ht0 hl
      (sq_lower hb (show 2*|n| ≤ c by omega) ht) (lt_of_not_ge h)
    have hbl : 18*|n|^4 < b := by
      by_contra! hsmall
      linarith only [mul_le_mul_of_nonneg_left hsmall hn0.le, hc,hcb,
        show 0 < |n|^5 by positivity]
    have hreg := defect_regular hn0 hbc hcd hbl (by omega) hd ht0 hy0 hz0 ht hy hz
    have hclose := cross_close hn0 ha hab hbc (by omega) hct hr0 hs0 hr hs ht
    exact False.elim (impossible_regular hn0 ha hab hcd (by omega)
      hr0 hs0 ht0 hx0 hr hs ht hx hclose hreg)

end Gap

/-- Lemma 1, with explicit constants. The condition on c is independent of the
other three entries. -/
theorem cubic_gap {n : ℤ} {q : Quad} (hn : ¬ Square n)
    (hq : Valid n q) (hc : 2000*|n|^5 < q.c) :
    q.a^2*q.c^3 ≤ 3000*|n|^4*q.d := by
  cases q
  exact Gap.cubic_aux hn hq hc

end Dn

namespace Dn.Gap

set_option maxHeartbeats 1500000

private lemma small_d_rem {n a p c d X R z K : ℤ}
    (ha : 0 < a) (hap : a ≤ p) (hpc : p < c) (hcd : c < d)
    (hX : X^2*c ≤ 18*|n|^2*d) (hR : p*R = n^2-X^2)
    (hz : 0 < z) (hk : 0 < K) (hd : d ≤ 2*K*c*z) :
    |R| ≤ 38*|n|^2*K*z := by
  have hh := rem_bd ha hap hpc hcd hX hR
  have hc : 0 < c := by omega
  apply le_of_mul_le_mul_right _ (mul_pos ha hc)
  linarith only [hh, mul_le_mul_of_nonneg_left hd (sq_nonneg |n|),
    mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (show 0 ≤ |n|^2*K*z*c by positivity)]

/-- In a cubic-size window, the difference of the two integer errors is
bounded independently of a and b. The last two equations give z and c+d
as polynomials in one variable after fixing a, b and h. -/
theorem cubic_data {n a b c d K : ℤ} (hn : ¬ Square n) (hk : 0 < K)
    (hq : Valid n ⟨a,b,c,d⟩) (hc : 2*|n| ≤ c) (hd : d ≤ K^2*c^3) :
    ∃ h X z : ℤ, h ≠ 0 ∧ |h| ≤ |n| + 38*|n|^2*K ∧ X^2 ≤ 18*|n|^2*K^2*c^2 ∧
      z^2=c*d+n ∧
      2*a*b*h*z = (b-a)*X^2 - 2*a*h*X - n*(a*b+n)*(b-a) - a*h^2 ∧
      a*n*(c+d) = 2*a*z*X + X^2 + a^2*n-n^2 := by
  have hn' : ¬ IsSquare n := by
    rintro ⟨m,hm⟩
    exact hn ⟨m,by rw [sq,← hm]⟩
  have ha : 0 < a := hq.pos
  have hab : a < b := hq.ab
  have hbc : b < c := hq.bc
  have hcd : c < d := hq.cd
  have hb : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  obtain ⟨r, hr⟩ := hq.sab
  obtain ⟨s, hs0, hs⟩ := nonneg_root hq.sac
  obtain ⟨t, ht0, ht⟩ := nonneg_root hq.sbc
  obtain ⟨x, hx0, hx⟩ := nonneg_root hq.sad
  obtain ⟨y, hy0, hy⟩ := nonneg_root hq.sbd
  obtain ⟨z, hz0, hz⟩ := nonneg_root hq.scd
  change r^2 = a*b+n at hr
  change s^2 = a*c+n at hs
  change t^2 = b*c+n at ht
  change x^2 = a*d+n at hx
  change y^2 = b*d+n at hy
  change z^2 = c*d+n at hz
  have hl := sq_lower hc0 (show 2*|n| ≤ d by omega) hz
  have hc' : c ≤ 2*z := by
    by_contra! h
    have h1 := pow_le_pow_left₀ (show 0 ≤ 2*z by omega) h.le 2
    linarith only [h1,hl,mul_lt_mul_of_pos_left hcd hc0,sq_nonneg z]
  have hz' : 0 < z := by omega
  have hd' : d ≤ 2*K*c*z := by
    by_contra! h
    have h1 := pow_le_pow_left₀ (by positivity) h.le 2
    linarith only [h1,mul_le_mul_of_nonneg_left hl (show 0 ≤ K^2*c^2 by positivity),
      mul_le_mul_of_nonneg_right hd hd0.le,show 0 < d^2 by positivity]
  let X := s*x-a*z
  let Y := t*y-b*z
  have hX : a*(2*z*X - n*(c+d-a)) = n^2-X^2 := cross_id hs hx hz
  have hY : b*(2*z*Y - n*(c+d-b)) = n^2-Y^2 := cross_id ht hy hz
  have hne := errors_ne hn' ha hab hbc hcd hr hX hY
  have hU : X^2*c ≤ 18*|n|^2*d := err_bd ha (lt_trans hab hbc) hcd
    (by have := abs_nonneg n; omega) hs hx hz hs0 hx0 hz0 hl
  have hV : Y^2*c ≤ 18*|n|^2*d := err_bd hb hbc hcd
    (by have := abs_nonneg n; omega) ht hy hz ht0 hy0 hz0 hl
  refine ⟨Y-X,X,z,sub_ne_zero.mpr hne.symm,?_,?_,hz,?_,?_⟩
  · have h1 := small_d_rem ha le_rfl (lt_trans hab hbc) hcd hU hX hz' hk hd'
    have h2 := small_d_rem ha hab.le hbc hcd hV hY hz' hk hd'
    rw [abs_le] at h1 h2 ⊢
    have h3 := mul_le_mul_of_nonneg_left (show b-a ≤ 2*z by omega) (abs_nonneg n)
    have h4 := mul_le_mul_of_nonneg_right (le_abs_self n) (show 0 ≤ b-a by omega)
    have h5 := mul_le_mul_of_nonneg_right (neg_le_abs n) (show 0 ≤ b-a by omega)
    constructor <;> apply le_of_mul_le_mul_left _ hz' <;>
      linarith only [h1,h2,h3,h4,h5]
  · apply le_of_mul_le_mul_right _ hc0
    linarith only [hU,mul_le_mul_of_nonneg_left hd (sq_nonneg |n|)]
  · linear_combination a*hY-b*hX
  · linear_combination -hX

end Dn.Gap
end

/-! Source module Dn.Descent -/
section
/-! Exact descent arguments from Sections 5 and 6.

The lemmas use the hypotheses from the various branches explicitly. The
asymptotic derivations of the branch hypotheses are separate obligations.
-/

namespace Dn.Descent

set_option maxHeartbeats 1500000

private lemma not_square_rat {n : ℤ} (hn : ¬ Square n) : ¬ IsSquare (n : ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  rintro ⟨m,hm⟩
  exact hn ⟨m,by rw [sq,← hm]⟩

private lemma rat_scaled_square {n : ℤ} (hn : ¬ Square n) {x y : ℚ}
    (h : x^2 = (n:ℚ)*y^2) : y=0 := by
  by_contra hy
  apply not_square_rat hn
  refine ⟨x/y,?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hy hy),← sq,← sq,h]

/-- A fixed rational polynomial value s(p) with s(p)^2 = pc+n
is impossible for p large. The polynomial is represented here by
its constant numerator t and an arbitrary multiple of p. -/
theorem polynomial_obstruction {n p s t c D q : ℤ}
    (hn : ¬ Square n) (hD : D ≠ 0) (hs : s^2=p*c+n)
    (ht : D*s=t+p*q) (hp : |D^2*n-t^2| < p) : False := by
  have he : D^2*n-t^2 = p*(2*t*q+p*q^2-D^2*c) := by
    linear_combination -(D^2)*hs + (D*s+t+p*q)*ht
  have hd : p ∣ D^2*n-t^2 := ⟨_,he⟩
  have h0 : D^2*n-t^2 = 0 := by
    by_contra h
    exact (not_le_of_gt hp) (Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr hd))
  have hz : (D : ℚ) = 0 := rat_scaled_square hn (x := (t:ℚ)) (by
    exact_mod_cast (show t^2=n*D^2 by linarith only [h0]))
  exact hD (by exact_mod_cast hz)

/-- The two equal offsets from the even-even reduction force a square. -/
theorem common_offset {n : ℤ} {a b c e L w r : ℚ}
    (hn : ¬ Square n) (hne : a ≠ b) (hr : r ≠ 0)
    (hrs : r^2=a*b+n) (hw : w^2=c*e+n)
    (ha : (c*e+n)*(a+L)^2=(a*c+n)*(a*e+n))
    (hb : (c*e+n)*(b+L)^2=(b*c+n)*(b*e+n)) : False := by
  have h0 : (b-a)*((L*w)^2-(n:ℚ)*r^2)=0 := by
    rw [mul_pow, hw, hrs]
    linear_combination b*ha-a*hb
  have hs := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne.symm)
  exact hr (rat_scaled_square hn (sub_eq_zero.mp hs))

/-- The residual identity obtained by reducing the squared even-seed
equation modulo the growing seed already identifies both indices. -/
theorem common_residual {n : ℤ} (hn : ¬ Square n) {J k l : ℚ}
    (h : J^2*(n:ℚ)=(k-l)^2*n^2/4) : J=0 ∧ k=l := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast nonsquare_ne_zero hn
  have hs : (2*J)^2 = n*(k-l)^2 := by
    apply mul_right_cancel₀ hn0
    linarith only [h]
  have he := rat_scaled_square hn hs
  rw [he] at hs
  exact ⟨by nlinarith only [hs],sub_eq_zero.mp he⟩

/-- Injectivity of the signed-index expression from the bounded seed. -/
theorem index_rigidity {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0)
    (h : k^2*(k+1)=l^2*(l+1)) : k=l := by
  have aux : ∀ i j : ℤ, i ≠ 0 → j ≠ 0 → i < j →
      0 < i^2+i*j+j^2+i+j := by
    intro i j hi hj hij
    rcases lt_or_gt_of_ne hi with hi'|hi'
    · rcases lt_or_gt_of_ne hj with hj'|hj'
      · have ht : 0 < i*j := mul_pos_of_neg_of_neg hi' hj'
        have hu : 0 ≤ i*(i+1) := mul_nonneg_of_nonpos_of_nonpos hi'.le (by omega)
        have hv : 0 ≤ j*(j+1) := mul_nonneg_of_nonpos_of_nonpos hj'.le (by omega)
        linarith only [ht,hu,hv]
      · have h1 := mul_nonneg_of_nonpos_of_nonpos hi'.le (show 1-j ≤ 0 by omega)
        linarith only [h1,hj',sq_nonneg (i+j)]
    · have h1 := mul_pos hi' (lt_trans hi' hij)
      linarith only [h1,hi',hij,sq_nonneg i,sq_nonneg j]
  have he : (k-l)*(k^2+k*l+l^2+k+l)=0 := by linear_combination h
  rcases mul_eq_zero.mp he with h0|h0
  · exact sub_eq_zero.mp h0
  · rcases lt_trichotomy k l with h'|h'|h'
    · linarith only [aux k l hk hl h',h0]
    · exact h'
    · linarith only [aux l k hl hk h',h0]

/-- The factorisation governing the limiting ratio of the two middle entries. -/
theorem ratio_identity {n a b c r s t : ℚ}
    (hr : r^2=a*b+n) (hs : s^2=a*c+n) (ht : t^2=b*c+n) :
    n*(r^2+s^2)-2*(r*s-a*t)*r*s+(r*s-a*t)^2-n^2-a^2*n=0 := by
  linear_combination (n-s^2)*hr - a*b*hs + a^2*ht

theorem rational_ratio_excluded {n : ℤ} (hn : ¬ Square n)
    {a h r s K : ℚ} (hl : 0 < K) (hu : K < 1)
    (hh : 2*h*K=n*(K^2+1)) (he : r=K*s)
    (hid : n*(r^2+s^2)-2*h*r*s+h^2-(n:ℚ)^2-a^2*n=0) : False := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast nonsquare_ne_zero hn
  subst r
  have h0 : h^2 = (n:ℚ)^2+a^2*n := by
    linear_combination hid + s^2 * hh
  have hf : (2*a*K)^2 = n*(1-K^2)^2 := by
    apply mul_right_cancel₀ hn0
    linear_combination (2*h*K+n*(K^2+1))*hh - 4*K^2*h0
  have := rat_scaled_square hn hf
  nlinarith only [this,mul_pos hl (sub_pos.mpr hu),hu]

/-- The nonzero translation in the small-coordinate case fixes the seed. -/
theorem shifted_seed {a n c s w e V J f : ℚ}
    (ha : 0 < a) (hn : n ≠ 0) (hc : 0 < c) (hs : s^2=a*c+n) (hw : w^2=c*e+n)
    (hs0 : 0 < s) (hw0 : 0 ≤ w) (hV : V^2=a*e) (hV' : s*V=a*w)
    (hU : (V+J*s)^2=a*f+n) (hW : (w+J*c)^2=c*f+n) :
    e=a ∧ w=s ∧ V=a ∧ J^2=1 := by
  have hres : a*n*(e-a)=0 := by
    linear_combination (s*V+a*w)*hV' - V^2*hs - (a*c+n)*hV + a^2*hw
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hres).resolve_left (mul_ne_zero ha.ne' hn))
  subst e
  have hws : w=s := by nlinarith only [hs,hw,hs0,hw0]
  subst w
  have hv : V=a := mul_left_cancel₀ hs0.ne' (by linarith only [hV'])
  subst V
  have hf : f=a+2*J*s+J^2*c := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination hs-hW
  rw [hf] at hU
  refine ⟨rfl,rfl,rfl,?_⟩
  apply mul_right_cancel₀ hn
  linear_combination hU-J^2*hs

/-- Exact error after extracting the affine approximation to s. -/
theorem affine_residual {a n r s t α β : ℚ}
    (he : s=α*r^2+β) (ht : (a*t)^2=(r^2-n)*(s^2-n)+a^2*n) :
    (a*t)^2-r^2*(s-α*n/2)^2 =
       n*(a^2+n-β^2)-n/4*(4+4*α*β+n*α^2)*r^2 := by
  subst s
  rw [ht]
  ring

/-- Two distinct values of r² suffice in the coefficient comparison. -/
theorem affine_compare {a n α β x y : ℚ} (hn : n ≠ 0) (hxy : x ≠ y)
    (hx : n*(a^2+n-β^2)-n/4*(4+4*α*β+n*α^2)*x=0)
    (hy : n*(a^2+n-β^2)-n/4*(4+4*α*β+n*α^2)*y=0) :
    β^2=a^2+n ∧ n*α^2+4*α*β+4=0 := by
  have hm : n*(x-y)*(4+4*α*β+n*α^2)=0 := by linear_combination 4*hy - 4*hx
  have he := (mul_eq_zero.mp hm).resolve_left (mul_ne_zero hn (sub_ne_zero.mpr hxy))
  rw [he] at hx
  constructor
  · apply mul_left_cancel₀ hn
    linarith only [hx]
  · linarith only [he]

private lemma den_succ {P Q : ℚ} (h : Q=P+1) : P.den = Q.den := by
  apply Nat.dvd_antisymm
  · have hh := Rat.add_den_dvd Q (-1)
    rw [show Q+-1=P by linarith only [h],Rat.den_neg_eq_den,Rat.den_one,mul_one] at hh
    exact hh
  · have hh := Rat.add_den_dvd P 1
    rw [← h,Rat.den_one,mul_one] at hh
    exact hh

private lemma den_same {P Q : ℚ} (h : P+Q=1 ∨ P-Q=1 ∨ Q-P=1) : P.den=Q.den := by
  rcases h with h|h|h
  · rw [← Rat.den_neg_eq_den]
    exact den_succ (by linarith only [h])
  · exact (den_succ (by linarith only [h])).symm
  · exact den_succ (by linarith only [h])

private lemma den_one {P Q : ℚ} {i j : ℕ} (hi : 0 < i)
    (hd : P.den=Q.den) (h : P^i*Q^j=1) : P.den=1 := by
  have he : (P.num:ℚ)^i*(Q.num:ℚ)^j=(P.den:ℚ)^i*(Q.den:ℚ)^j := by
    rw [← Rat.mul_den_eq_num,← Rat.mul_den_eq_num,mul_pow,mul_pow,
      mul_mul_mul_comm,h,one_mul]
  have He : P.num^i*Q.num^j=(P.den:ℤ)^i*(Q.den:ℤ)^j := by exact_mod_cast he
  have ht := congrArg Int.natAbs He
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  have hQ : Q.num.natAbs.Coprime P.den := hd.symm ▸ Q.reduced
  apply ((P.reduced.pow_left i).mul (hQ.pow_left j)).symm.eq_one_of_dvd
  rw [ht]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ hi.ne') _

/-- Rational rigidity of P^i Q^j at the end of Section 6, including j = 0. -/
theorem power_rigidity {P Q : ℚ} (hp : 0 < P) (hq : 0 < Q)
    (hs : P+Q=1 ∨ P-Q=1 ∨ Q-P=1)
    {i j : ℕ} (hi : 0 < i) (h : P^i*Q^j=1) : P=1 ∧ Q=2 ∧ j=0 := by
  have hd := den_same hs
  have hP := den_one hi hd h
  have one_le : ∀ X : ℚ, 0 < X → X.den=1 → 1 ≤ X := by
    intro X hX he
    have hh := Rat.coe_int_num_of_den_eq_one he
    rw [← hh] at hX ⊢
    have hx : 0 < X.num := by exact_mod_cast hX
    exact_mod_cast (show 1 ≤ X.num by omega)
  have hP' := one_le P hp hP
  have hQ' := one_le Q hq (hd.symm.trans hP)
  have he : P=1 := by
    by_contra he
    have hl := one_lt_pow₀ (lt_of_le_of_ne hP' (Ne.symm he)) hi.ne'
    have hm := mul_le_mul_of_nonneg_left (one_le_pow₀ hQ' (n:=j)) (pow_nonneg hp.le i)
    linarith only [h,hl,hm]
  have hf : Q=2 := by rcases hs with h'|h'|h' <;> linarith only [h',he,hQ']
  refine ⟨he,hf,?_⟩
  by_contra hj
  rw [he,one_pow,one_mul,hf] at h
  exact (one_lt_pow₀ (show (1:ℚ)<2 by norm_num) hj).ne h.symm

/-- The identities for the two positive rational scales before comparing
coefficients. In the paper these are P = lim b/s and Q = |n|/(4a²P). -/
structure Scales (a n α β P Q : ℚ) : Prop where
  a_pos : 0 < a
  n_ne : n ≠ 0
  alpha_pos : 0 < α
  intercept : β^2=a^2+n
  slope : n*α^2+4*α*β+4=0
  left : α*a*P=1
  right : 4*a*Q=|n| *α

namespace Scales
variable {a n α β P Q : ℚ}

theorem left_pos (h : Scales a n α β P Q) : 0 < P := by
  by_contra! h'
  linarith only [h.left,mul_nonpos_of_nonneg_of_nonpos (mul_pos h.alpha_pos h.a_pos).le h']

theorem right_pos (h : Scales a n α β P Q) : 0 < Q := by
  by_contra! h'
  linarith only [h.right,mul_nonpos_of_nonneg_of_nonpos h.a_pos.le h',
    mul_pos (abs_pos.mpr h.n_ne) h.alpha_pos]

private theorem branches (h : Scales a n α β P Q) :
    α*β+2=α*a ∨ α*β+2=-(α*a) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  linear_combination α^2*h.intercept+h.slope

theorem unit_relation (h : Scales a n α β P Q) :
    P+Q=1 ∨ P-Q=1 ∨ Q-P=1 := by
  have hh : α*a*(P-1) = α^2*n/4 ∨ α*a*(P+1) = α^2*n/4 := by
    rcases h.branches with hb|hb
    · left; linear_combination h.left + hb - h.slope/4
    · right; linear_combination h.left + hb - h.slope/4
  have hpos := mul_pos h.alpha_pos h.a_pos
  rcases lt_or_gt_of_ne h.n_ne with hn|hn
  · have hq := h.right
    rw [abs_of_neg hn] at hq
    have hu : α*a*Q = -(α^2*n/4) := by linear_combination α*hq/4
    rcases hh with hh|hh
    · left; apply mul_left_cancel₀ hpos.ne'; linarith only [hh,hu]
    · exfalso
      linarith only [hh,hu,mul_pos hpos h.right_pos,mul_pos hpos h.left_pos,hpos]
  · have hq := h.right
    rw [abs_of_pos hn] at hq
    have hu : α*a*Q = α^2*n/4 := by linear_combination α*hq/4
    rcases hh with hh|hh
    · right; left; apply mul_left_cancel₀ hpos.ne'; linarith only [hh,hu]
    · right; right; apply mul_left_cancel₀ hpos.ne'; linarith only [hh,hu]

theorem exceptional (h : Scales a n α β P Q) (hp : P=1) :
    n=8*a^2 ∧ β= -3*a ∧ α*a=1 := by
  have ha := h.left
  rw [hp,mul_one] at ha
  have he : β= -3*a := by
    rcases h.branches with hh|hh
    · have h1 : α*(β+a)=0 := by linarith only [hh,ha]
      have h2 := (mul_eq_zero.mp h1).resolve_left h.alpha_pos.ne'
      have h3 : β= -a := by linarith only [h2]
      exact False.elim (h.n_ne (by have hi := h.intercept; rw [h3] at hi; linarith only [hi]))
    · apply mul_left_cancel₀ h.alpha_pos.ne'
      linarith only [hh,ha]
  refine ⟨?_,he,ha⟩
  have hi := h.intercept
  rw [he] at hi
  linarith only [hi]

end Scales

private theorem matching {a n α β P Q : ℚ} (h : Scales a n α β P Q)
    {i j r s : ℕ} (hr : r < i) (hs : s ≤ j)
    (he : P^i*Q^j=P^r*Q^s) : P=1 ∧ Q=2 ∧ j=s := by
  have he' : P^(i-r)*Q^(j-s)=1 := by
    apply mul_right_cancel₀ (mul_pos (pow_pos h.left_pos r) (pow_pos h.right_pos s)).ne'
    rw [mul_mul_mul_comm,← pow_add,← pow_add,Nat.sub_add_cancel hr.le,
      Nat.sub_add_cancel hs,one_mul,he]
  obtain ⟨hp,hq,hj⟩ := power_rigidity h.left_pos h.right_pos
    h.unit_relation (by omega) he'
  exact ⟨hp,hq,by omega⟩

/-- Matching exponents and coefficients of d/a for the two possible seeds.
The even clause is deliberately weaker than the paper since the two
coefficient choices are allowed independently of the sign of k. -/
inductive IndexMatch (a n A P Q : ℚ) (L δ : ℕ) : Prop
  | odd (k : ℕ)
      (degree : 3*L-δ=2*k+1)
      (coeff : P^(3*L-δ)*Q^(L+δ)=P*Q)
      (central : A=k*(k+1:ℚ)*a) : IndexMatch a n A P Q L δ
  | even (k : ℤ) (u : ℚ)
      (degree : 3*L-δ=2*k.natAbs)
      (coeff : P^(3*L-δ)*Q^(L+δ)=P^2 ∨ P^(3*L-δ)*Q^(L+δ)=Q^2)
      (root : u^2=a^2+n)
      (central : A=(k:ℚ)^2*a+k*u) : IndexMatch a n A P Q L δ

/-- Elimination of the entire final coefficient comparison in Theorem 7,
including the exceptional possibility n = 8a². The affine equation is
cleared of denominators, and the negative index -1 is already excluded. -/
theorem affine_terminal {a n α β P Q A l : ℚ} {L δ : ℕ}
    (h : Scales a n α β P Q)
    (hl : (0 < L ∧ l=L ∧ δ=0) ∨ (2 ≤ L ∧ l= -(L:ℚ) ∧ δ=1))
    (haff : 2*l*(l+1)*β=α*(-2*A*a-l*(2*l+1)*n))
    (hm : IndexMatch a n A P Q L δ) : False := by
  have hd : (0<L ∧ δ=0) ∨ (2≤L ∧ δ=1) := by
    rcases hl with ⟨hl,_,hδ⟩|⟨hl,_,hδ⟩
    · exact .inl ⟨hl,hδ⟩
    · exact .inr ⟨hl,hδ⟩
  have hl' : δ=0 → l=L := by
    intro he
    rcases hl with ⟨_,h',_⟩|⟨_,_,h'⟩
    · exact h'
    · omega
  have hpos := h.a_pos
  cases hm with
  | odd k degree coeff central =>
    have he : P^(3*L-δ)*Q^(L+δ)=P^1*Q^1 := by simpa using coeff
    obtain ⟨hp,_,hj⟩ := matching h (by omega) (by omega) he
    obtain ⟨hn,hb,hα⟩ := h.exceptional hp
    have hk : k=1 := by omega
    have hL : L=1 := by omega
    have hll : l=1 := by rw [hl' (by omega),hL,Nat.cast_one]
    rw [hk,Nat.cast_one] at central
    rw [hll,hb,central,hn] at haff
    linarith only [haff,congrArg (fun x => x*a) hα,hpos]
  | even k u degree coeff root central =>
    rcases coeff with coeff|coeff
    · have he : P^(3*L-δ)*Q^(L+δ)=P^2*Q^0 := by simpa using coeff
      obtain ⟨_,_,hj⟩ := matching h (by omega) (by omega) he
      omega
    · have he : P^(3*L-δ)*Q^(L+δ)=P^0*Q^2 := by simpa using coeff
      obtain ⟨hp,_,hj⟩ := matching h (by omega) (by omega) he
      obtain ⟨hn,hb,hα⟩ := h.exceptional hp
      have hk : k=3 ∨ k= -3 := by omega
      have hL : L=2 := by omega
      have hll : l=2 := by rw [hl' (by omega),hL]; norm_num
      have hu : u=3*a ∨ u= -(3*a) :=
        sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith only [root,hn])
      have hA : A=18*a ∨ A=0 := by
        rcases hk with hk|hk <;> rcases hu with hu|hu <;>
          rw [hk,hu] at central <;> norm_num at central <;>
          first | left; linarith only [central] | right; linarith only [central]
      rw [hll,hb,hn] at haff
      rcases hA with hA|hA <;> rw [hA] at haff <;>
        linarith only [haff,congrArg (fun x => x*a) hα,hpos]

/-! Pell reductions. Powers of n are kept explicitly. This avoids
choosing a square root of n even for the odd indices. -/

namespace Pell

/-- The matrix n·T² on the two coordinates. -/
def step (n p c s : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((n+2*p*c)*v.1 + 2*p*s*v.2, 2*c*s*v.1 + (n+2*p*c)*v.2)

/-- The coordinates of nᵏ·T^(2k) times the initial vector. -/
def run (n p c s : ℤ) (v : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => v
  | k+1 => step n p c s (run n p c s v k)

theorem one_norm {n p c s : ℤ} (hs : s^2=p*c+n) (v : ℤ × ℤ) :
    c*(step n p c s v).1^2 - p*(step n p c s v).2^2 =
      n^2*(c*v.1^2-p*v.2^2) := by
  dsimp [step]
  linear_combination 4*p*c*(p*v.2^2-c*v.1^2)*hs

theorem norm {n p c s : ℤ} (hs : s^2=p*c+n) (v : ℤ × ℤ) (k : ℕ) :
    c*(run n p c s v k).1^2 - p*(run n p c s v k).2^2 =
      n^(2*k)*(c*v.1^2-p*v.2^2) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run, one_norm hs, ih, Nat.mul_succ, pow_add]
    ring

theorem inverse {n p c s : ℤ} (hs : s^2=p*c+n) (v : ℤ × ℤ) :
    step n p c s (step n p c (-s) v) = (n^2*v.1,n^2*v.2) := by
  ext <;> dsimp [step]
  · linear_combination -4*p*c*v.1*hs
  · linear_combination -4*p*c*v.2*hs

theorem inverse_run {n p c s : ℤ} (hs : s^2=p*c+n) (v : ℤ × ℤ) (k : ℕ) :
    run n p c s (run n p c (-s) v k) k = (n^(2*k)*v.1,n^(2*k)*v.2) := by
  have move : ∀ (i : ℕ) (u : ℤ × ℤ),
      run n p c s (step n p c (-s) u) i = step n p c (-s) (run n p c s u i) := by
    intro i u
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run,run,ih,inverse hs,show s= -(-s) by ring] -- normalize the inverse
      ext <;> dsimp [step] <;> simp only [neg_neg]
      · linear_combination 4*p*c*(run n p c s u i).1*hs
      · linear_combination 4*p*c*(run n p c s u i).2*hs
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run,run,move,inverse hs,ih,Nat.mul_succ,pow_add]
    ext <;> dsimp <;> ring

/-- The two congruences used in the induction. First-coordinate precision c
suffices to propagate second-coordinate precision c². -/
theorem expansions {n p c s : ℤ} (hs : s^2=p*c+n) (u w : ℤ) (k : ℕ) :
    c ∣ n*(run n p c s (u,w) k).1 - n^k*(n*u+2*k*p*s*w) ∧
    c^2 ∣ n*(run n p c s (u,w) k).2 -
      n^k*(n*w+2*c*((k:ℤ)^2*p*w+k*s*u)) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rcases ih with ⟨⟨A,hA⟩,⟨B,hB⟩⟩
    rw [run,pow_succ,Nat.cast_succ]
    dsimp [step]
    constructor
    · refine ⟨(n+2*p*c)*A + 2*p*s*c*B +
        2*p*n^k*(n*u+2*k*p*s*w) + 4*p*s*n^k*((k:ℤ)^2*p*w+k*s*u),?_⟩
      linear_combination (n+2*p*c)*hA+2*p*s*hB
    · refine ⟨2*s*A+(n+2*p*c)*B + 4*p*n^k*((k:ℤ)^2*p*w+k*s*u)
        + 4*k*p^2*n^k*w,?_⟩
      linear_combination 2*c*s*hA+(n+2*p*c)*hB + 4*c*k*p*n^k*w*hs

theorem even_expansion {n p c s : ℤ} (hs : s^2=p*c+n) (u w : ℤ) (k : ℕ) :
    c^2 ∣ n*(run n p c s (u,w) k).2 -
      n^k*(n*w+2*c*((k:ℤ)^2*p*w+k*s*u)) :=
  (expansions hs u w k).2

/-- For an odd index, start at T(σ√n,√n), which is integral. -/
theorem odd_expansion {n p c s : ℤ} (hs : s^2=p*c+n) (σ : ℤ) (k : ℕ) :
    c^2 ∣ n*(run n p c s (p+σ*s,s+σ*c) k).2 -
      n^k*(n*s+2*c*k*(k+1:ℤ)*p*s+σ*(2*k+1)*n*c) := by
  obtain ⟨B,hB⟩ := even_expansion hs (p+σ*s) (s+σ*c) k
  refine ⟨B+2*n^k*σ*p*k*(k+1:ℤ),?_⟩
  linear_combination hB + 2*n^k*c*k*σ*hs

end Pell

namespace Pell

/-- Single downward steps multiplied by the missing power of √n. -/
def reduce (p c s : ℤ) (v : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => v
  | j+1 => let w := reduce p c s v j
           (s*w.1-p*w.2,s*w.2-c*w.1)

/-- The reduced entry with n^j cleared. -/
def seed (n p c s : ℤ) (v : ℤ × ℤ) (d : ℤ) : ℕ → ℤ
  | 0 => d
  | j+1 => let w := reduce p c s v j
           n^(j+1)*(p+c)+(n+2*p*c)*seed n p c s v d j-2*s*w.1*w.2

theorem seed_squares {n p c s x z d : ℤ} (hs : s^2=p*c+n)
    (hx : x^2=p*d+n) (hz : z^2=c*d+n) (j : ℕ) :
    (reduce p c s (x,z) j).1^2=p*seed n p c s (x,z) d j+n^(j+1) ∧
    (reduce p c s (x,z) j).2^2=c*seed n p c s (x,z) d j+n^(j+1) := by
  induction j with
  | zero => simpa [reduce,seed] using And.intro hx hz
  | succ j ih =>
    rw [reduce,seed,pow_succ n (j+1)]
    dsimp
    constructor
    · linear_combination (reduce p c s (x,z) j).1^2*hs +
        (p*c+n)*ih.1 + p^2*ih.2
    · linear_combination (reduce p c s (x,z) j).2^2*hs +
        (p*c+n)*ih.2 + c^2*ih.1

theorem reduce_even {n p c s : ℤ} (hs : s^2=p*c+n) (v : ℤ × ℤ) (k : ℕ) :
    reduce p c s v (2*k) = run n p c (-s) v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,reduce,reduce,run]
    dsimp [step]
    rw [ih]
    ext <;> dsimp
    · linear_combination (run n p c (-s) v k).1*hs
    · linear_combination (run n p c (-s) v k).2*hs

theorem even_seed_nonzero {n p c s x z d : ℤ} (hn : ¬ Square n) (hs : s^2=p*c+n)
    (hx : x^2=p*d+n) (hz : z^2=c*d+n) (k : ℕ) :
    seed n p c s (x,z) d (2*k) ≠ 0 := by
  intro he
  have hh := (seed_squares hs hx hz (2*k)).2
  rw [he,mul_zero,zero_add,pow_succ n (2*k),show n^(2*k)=(n^k)^2 by rw [←pow_mul,Nat.mul_comm],mul_comm _ n] at hh
  have hr := rat_scaled_square (x := ((reduce p c s (x,z) (2*k)).2:ℚ))
    (y := ((n^k:ℤ):ℚ)) hn (by exact_mod_cast hh)
  have he' : n^k=0 := by exact_mod_cast hr
  exact pow_ne_zero k (nonsquare_ne_zero hn) he'

/-- The nonzero lattice spacing behind the odd alternative. -/
theorem seed_zero {n p c s x z d : ℤ} (hs : s^2=p*c+n)
    (hx : x^2=p*d+n) (hz : z^2=c*d+n) (j : ℕ)
    (hb : |(reduce p c s (x,z) j).2^2-n^(j+1)| < c) :
    seed n p c s (x,z) d j=0 := by
  rw [(seed_squares hs hx hz j).2, add_sub_cancel_right] at hb
  by_contra he
  have hc : 0 < c := lt_of_le_of_lt (abs_nonneg _) hb
  rw [abs_mul,abs_of_pos hc] at hb
  linarith only [mul_le_mul_of_nonneg_left (Int.one_le_abs he) hc.le,hb]

/-- Every reduced entry is an integral multiple of 1/n^j. -/
theorem seed_fraction {n p c s x z d : ℤ} (hn : n ≠ 0) (hc : 0 < c)
    (hs : s^2=p*c+n) (hx : x^2=p*d+n) (hz : z^2=c*d+n) (j : ℕ) :
    ((((reduce p c s (x,z) j).2:ℚ)^2 / n^j)-n)/c =
      (seed n p c s (x,z) d j:ℚ) / n^j := by
  have he : ((reduce p c s (x,z) j).2:ℚ)^2 =
      (c:ℚ)*seed n p c s (x,z) d j+(n:ℚ)^(j+1) := by
    exact_mod_cast (seed_squares hs hx hz j).2
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [he,pow_succ]
  field_simp
  ring

end Pell

/-! An unconditional case of the bounded-index problem.

For fixed a,b and d ≤ K²c³ the integer h has bounded size. For each of
its nonzero values, the two squared identities express z and c+d as
polynomials of degree two and three in X with fixed denominators. Divide
the square of the first polynomial by the second and retain the affine
quotient. Either its remainder bounds c directly, or exact equality
forces n to be a square modulo c with a fixed rational square root.
This is the low-degree polynomial obstruction from Section 2. -/

namespace CubicSlice

set_option maxHeartbeats 3000000

private lemma division {n c d X z A B C D F U V W Y : ℤ}
    (hz : z^2=c*d+n) (hz' : D*z=A*X^2+B*X+C)
    (hs : F*(c+d)=U*X^3+V*X^2+W*X+Y) :
    let T := D^2*U^2
    let R := F*A^2*U
    let S := F*(2*A*B*U-A^2*V)
    let L := F*U^2*(B^2+2*A*C)-R*W-S*V
    let M := F*U^2*2*B*C-R*Y-S*W
    let N := F*U^2*(C^2-D^2*n)-S*Y
    (T*c-R*X-S)*F*(c+d)=T*F*c^2+L*X^2+M*X+N := by
  dsimp
  linear_combination -(F*D^2*U^2)*hz +
    F*U^2*(D*z+(A*X^2+B*X+C))*hz' -
    (F*A^2*U*X+F*(2*A*B*U-A^2*V))*hs

private lemma exact_bound {n c d X z A B C D T R S : ℤ}
    (hn : ¬ Square n) (hD : D ≠ 0) (hR : R ≠ 0)
    (hz : z^2=c*d+n) (hz' : D*z=A*X^2+B*X+C) (he : T*c-R*X-S=0) :
    c ≤ |(R^2*D)^2*n-(A*S^2-B*R*S+C*R^2)^2| := by
  by_contra! h
  apply polynomial_obstruction hn (mul_ne_zero (pow_ne_zero 2 hR) hD) hz _ h
    (q := T*(A*T*c-2*A*S+B*R))
  linear_combination R^2*hz' - (A*(R*X+T*c-S)+B*R)*he

private lemma bound_rem {c X L M N O E : ℤ} (hc : 0 < c) (hX : X^2 ≤ E*c^2) :
    |O*c^2+L*X^2+M*X+N| ≤ (|O|+|L| *E+|M| *(E+1)+|N|)*c^2 := by
  have hc' : 1 ≤ c^2 := by nlinarith only [hc]
  have hx : |X| ≤ (E+1)*c^2 := by
    have hh := sq_nonneg (|X|-1)
    have h' : (|X|-1)^2= X^2-2*|X|+1 := by
      linear_combination sq_abs X
    linarith only [h',hh,hX,hc',sq_nonneg X]
  calc
    _ ≤ |O*c^2|+|L*X^2|+|M*X|+|N| := by
      apply le_trans (abs_add_le _ _)
      apply add_le_add_right
      apply le_trans (abs_add_le _ _)
      apply add_le_add_right
      apply abs_add_le
    _ ≤ _ := by
      simp only [abs_mul,abs_pow,sq_abs]
      linarith only [mul_le_mul_of_nonneg_left hX (abs_nonneg L),
        mul_le_mul_of_nonneg_left hx (abs_nonneg M),
        mul_le_mul_of_nonneg_left hc' (abs_nonneg N)]

theorem cubic_bound (n E G A B C D F U V W Y : ℤ)
    (hn : ¬ Square n) (hG : 0 ≤ G) (hA : A ≠ 0) (hD : D ≠ 0)
    (hF : F ≠ 0) (hU : U ≠ 0) :
    ∃ B₀ : ℤ, ∀ c d z X : ℤ, 0 < c → 0 < d → c^3 ≤ G*d → X^2 ≤ E*c^2 →
      z^2=c*d+n → D*z=A*X^2+B*X+C → F*(c+d)=U*X^3+V*X^2+W*X+Y → c ≤ B₀ := by
  let T := D^2*U^2
  let R := F*A^2*U
  let S := F*(2*A*B*U-A^2*V)
  let L := F*U^2*(B^2+2*A*C)-R*W-S*V
  let M := F*U^2*2*B*C-R*Y-S*W
  let N := F*U^2*(C^2-D^2*n)-S*Y
  let H := |T*F|+|L| *E+|M| *(E+1)+|N|
  have hR : R ≠ 0 := mul_ne_zero (mul_ne_zero hF (pow_ne_zero 2 hA)) hU
  refine ⟨max |(R^2*D)^2*n-(A*S^2-B*R*S+C*R^2)^2| (G*H),?_⟩
  intro c d z X hc hd hgap hX hz hz' hs
  by_cases he : T*c-R*X-S=0
  · exact le_max_of_le_left (exact_bound hn hD hR hz hz' he)
  · apply le_max_of_le_right
    have him : (T*c-R*X-S)*F*(c+d)=T*F*c^2+L*X^2+M*X+N :=
      division hz hz' hs
    have hr : d ≤ H*c^2 := by
      apply le_trans _ (bound_rem (O:=T*F) (L:=L) (M:=M) (N:=N) hc hX)
      rw [← him, abs_mul, abs_of_pos (show 0 < c+d by omega)]
      linarith only [hc,mul_le_mul_of_nonneg_right
        (Int.one_le_abs (mul_ne_zero he hF)) (show 0 ≤ c+d by omega)]
    apply le_of_mul_le_mul_right _ (show 0 < c^2 by positivity)
    linarith only [hgap, mul_le_mul_of_nonneg_left hr hG]

private theorem fixed_error {n a b K h : ℤ} (hn : ¬ Square n) (ha : 0 < a) (hab : a < b)
    (hh : h ≠ 0) :
    ∃ B₀ : ℤ, ∀ c d z X : ℤ, 0 < c → 0 < d → c^3 ≤ 3000*|n|^4*d →
      X^2 ≤ 18*|n|^2*K^2*c^2 → z^2=c*d+n →
      2*a*b*h*z = (b-a)*X^2 - 2*a*h*X - n*(a*b+n)*(b-a) - a*h^2 →
      a*n*(c+d) = 2*a*z*X + X^2 + a^2*n-n^2 → c ≤ B₀ := by
  let A := b-a
  let B := -2*a*h
  let C := -n*(a*b+n)*(b-a)-a*h^2
  let D := 2*a*b*h
  let U := 2*a*A
  let V := 2*a*B+D
  let W := 2*a*C
  let Y := D*(a^2*n-n^2)
  have hn0 := nonsquare_ne_zero hn
  have hb : 0 < b := by omega
  have hA : 0 < A := sub_pos.mpr hab
  have hD : D ≠ 0 := by unfold D; positivity
  obtain ⟨B₀,he⟩ := cubic_bound n (18*|n|^2*K^2) (3000*|n|^4) A B C D (D*a*n) U V W Y
    hn (by positivity) hA.ne' hD (by positivity) (by unfold U; positivity)
  refine ⟨B₀,?_⟩
  intro c d z X hc hd hgap hX hz hz' hs
  have h1 : D*z=A*X^2+B*X+C := by unfold D A B C; linarith only [hz']
  apply he c d z X hc hd hgap hX hz h1
  unfold U V W Y
  linear_combination D*hs + 2*a*X*h1

private theorem finite_box (n K B₀ : ℤ) :
    {q : Quad | Valid n q ∧ q.c ≤ B₀ ∧ q.d ≤ K^2*q.c^3}.Finite := by
  apply (finite_window n (K^2*B₀^3).toNat).subset
  rintro q ⟨hq,hc,hd⟩
  have hc' : 0 ≤ q.c := by have := hq.c_three; omega
  have h := hd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc' hc 3) (sq_nonneg K))
  exact ⟨hq,by omega⟩

/-- An unconditional finite subfamily of Theorem 7. Both a and b are fixed.
The height window includes an arbitrary positive constant K². -/
theorem finite_fixed_pair {n : ℤ} (hn : ¬ Square n) (a b K : ℤ) (hk : 0 < K) :
    {q : Quad | Valid n q ∧ q.a=a ∧ q.b=b ∧ q.d ≤ K^2*q.c^3}.Finite := by
  by_cases hab : 0 < a ∧ a < b
  case neg =>
    apply Set.finite_empty.subset
    rintro q ⟨hq,ha,hb,_⟩
    exact False.elim (hab (by rw [← ha,← hb]; exact ⟨hq.pos,hq.ab⟩))
  let H := |n| + 38*|n|^2*K
  let I := {h : ℤ | h ≠ 0 ∧ |h| ≤ H}
  have hi : I.Finite := by
    apply (Set.finite_Icc (-H) H).subset
    exact fun _ hh => abs_le.mp hh.2
  let t (h : ℤ) := {q : Quad | Valid n q ∧ q.d ≤ K^2*q.c^3 ∧
    q.c^3 ≤ 3000*|n|^4*q.d ∧ ∃ z X : ℤ, X^2 ≤ 18*|n|^2*K^2*q.c^2 ∧ z^2=q.c*q.d+n ∧
      2*a*b*h*z = (b-a)*X^2 - 2*a*h*X - n*(a*b+n)*(b-a) - a*h^2 ∧
      a*n*(q.c+q.d) = 2*a*z*X + X^2 + a^2*n-n^2}
  have ht : ∀ h ∈ I, (t h).Finite := by
    intro h hh
    obtain ⟨B₀,hB⟩ := fixed_error (K:=K) hn hab.1 hab.2 hh.1
    apply (finite_box n K B₀).subset
    rintro q ⟨hq,hd,hgap,z,X,hX,hz,hz',hs⟩
    have hc' := hq.c_three
    have hd' := hq.d_four
    exact ⟨hq,hB q.c q.d z X (by omega) (by omega) hgap hX hz hz' hs,hd⟩
  apply ((finite_box n K (max (2000*|n|^5) (2*|n|))).union (hi.biUnion ht)).subset
  rintro ⟨a',b',c,d⟩ ⟨hq,ha,hb,hd⟩
  change a'=a at ha
  change b'=b at hb
  change d ≤ K^2*c^3 at hd
  subst a'
  subst b'
  rcases le_or_gt c (max (2000*|n|^5) (2*|n|)) with hc|hc
  · exact Or.inl ⟨hq,hc,hd⟩
  right
  obtain ⟨hc₁,hc₂⟩ := max_lt_iff.mp hc
  obtain ⟨h,X,z,h₀,h₁,hX,hz,hz',hs⟩ := Gap.cubic_data hn hk hq hc₂.le hd
  have hc0 : 0 ≤ c := le_trans (by positivity) hc₂.le
  have hgap : c^3 ≤ 3000*|n|^4*d := by
    have hgap' : a^2*c^3 ≤ 3000*|n|^4*d := cubic_gap hn hq hc₁
    have hₐ : 1 ≤ a := by have := hab.1; omega
    linarith only [hgap',mul_le_mul_of_nonneg_right (one_le_pow₀ hₐ (n:=2)) (pow_nonneg hc0 3)]
  exact Set.mem_iUnion.mpr ⟨h,Set.mem_iUnion.mpr
    ⟨⟨h₀,h₁⟩,hq,hd,hgap,z,X,hX,hz,hz',hs⟩⟩

/-- The gap bounds a once K is fixed. The previous theorem then only
needs b to be bounded. -/
theorem finite_bounded_second {n : ℤ} (hn : ¬ Square n) (B K : ℤ) (hk : 0 < K) :
    {q : Quad | Valid n q ∧ q.b ≤ B ∧ q.d ≤ K^2*q.c^3}.Finite := by
  let T (a b : ℤ) := {q : Quad | Valid n q ∧ q.a=a ∧ q.b=b ∧ q.d ≤ K^2*q.c^3}
  have hI := Set.finite_Icc (1:ℤ) B
  have hT : ∀ a ∈ Set.Icc (1:ℤ) B, (⋃ b ∈ Set.Icc (1:ℤ) B, T a b).Finite :=
    fun a _ => hI.biUnion fun b _ => finite_fixed_pair hn a b K hk
  apply (hI.biUnion hT).subset
  rintro q ⟨hq,hb,hd⟩
  have ha := hq.pos
  have hab := hq.ab
  exact Set.mem_iUnion.mpr ⟨q.a,Set.mem_iUnion.mpr
    ⟨⟨by omega,by omega⟩, Set.mem_iUnion.mpr ⟨q.b,Set.mem_iUnion.mpr
      ⟨⟨by omega,hb⟩,hq,rfl,rfl,hd⟩⟩⟩⟩

end CubicSlice
end Dn.Descent
end

/-! Source module Dn.Cubic -/
section
/-! Further descent for the cubic growth window. -/
namespace Dn.Cubic
set_option maxHeartbeats 3000000

private lemma abs_bound {x y : ℤ} (h : x ≠ 0) : |y| ≤ |x*y| := by
  rw [abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs h)

private lemma zero_of_dvd {x y : ℤ} (h : x ∣ y) (hh : |y| < |x|) : y=0 := by
  by_contra hy
  exact (not_le.mpr hh) (Int.le_of_dvd (abs_pos.mpr hy) ((dvd_abs _ _).mpr ((abs_dvd _ _).mpr h)))

private lemma poly3 (A B C D S : ℤ)
    (hs : |A| + |B| + |C| + |D| < |S|)
    (h : A*S^3+B*S^2+C*S+D=0) : A=0 ∧ B=0 := by
  have ht := abs_nonneg A
  have hu := abs_nonneg B
  have hv := abs_nonneg C
  have hw := abs_nonneg D
  have hs' : S ≠ 0 := abs_pos.mp (by omega)
  have hd : D=0 := zero_of_dvd (x:=S) ⟨-A*S^2-B*S-C,by linarith only [h]⟩ (by omega)
  have he : A*S^2+B*S+C=0 := by
    apply mul_left_cancel₀ hs'
    linarith only [h,hd]
  have hc : C=0 := zero_of_dvd (x:=S) ⟨-A*S-B,by linarith only [he]⟩ (by omega)
  have he' : A*S+B=0 := by
    apply mul_left_cancel₀ hs'
    linarith only [he,hc]
  have hb : B=0 := zero_of_dvd (x:=S) ⟨-A,by linarith only [he']⟩ (by omega)
  exact ⟨mul_right_cancel₀ hs' (by linarith only [he',hb]), hb⟩

private lemma poly_forbidden {a n : ℤ} (hn : n ≠ 0) (l : ℤ) :
    ∃ B : ℤ, ∀ S : ℤ, B < |S| →
      (4*S^2-n+4*a*S-2*(S+l)*S)^2*a ≠
       4*(a*(S+l)+n)*((S+l)*(S^2-n)+a*n) := by
  let A := 16*a^2-16*a*l-4*n
  let B := 16*a^3-16*a^2*l-4*l*n
  let C := -12*a^2*n+12*a*l*n+4*n^2
  let D := 4*a*l^2*n-4*a^2*l*n+4*l*n^2-3*a*n^2
  refine ⟨|A|+|B|+|C|+|D|,?_⟩
  intro S hs he
  have hm : A*S^3+B*S^2+C*S+D=0 := by
    unfold A B C D
    linear_combination he
  obtain ⟨hA,hB⟩ := poly3 A B C D S hs hm
  unfold A at hA
  unfold B at hB
  have hal : 4*(a-l)*n=0 := by linear_combination hB - a*hA
  have h0 := show a=l by linarith only [(mul_eq_zero.mp hal).resolve_right hn]
  subst l
  exact hn (by linarith only [hA])

private lemma poly_offset {a n S b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hs : 1 ≤ |S|) (hbl : b ≤ 2*S^2)
    (he : (4*S^2-n+4*a*S-2*b*S)^2*a =
       4*(a*b+n)*(b*(S^2-n)+a*n)) :
    let U := |16*a^3-8*a*n|+|8*a^2*n|+|32*a^2|+|3*a*n^2|
    let V := |4*a*n| *2+|4*a^2*n|+|16*a^2|+|4*a*n|+|4*n^2|+|4*n|
    V ≤ |S| → |b-S| ≤ U+V := by
  intro U V hV
  let X := (16*a^3-8*a*n)*S^2 - 8*a^2*n*S + 32*a^2*S^3 - 3*a*n^2
  let Y := 4*a*n*b - 4*a^2*n - 16*a^2*S^2 + 4*a*n*S + 4*n^2 - 4*n*S^2
  have hE : 16*a*(b-S)*S^3=X+Y*b := by unfold X Y; linear_combination -he
  have h1 : |S| ≤ |S|^2 := by nlinarith only [hs]
  have h2 : |S|^2 ≤ |S|^3 := pow_le_pow_right₀ hs (by decide)
  have hX : |X| ≤ U*|S|^3 := by
    unfold X U
    apply le_trans (abs_sub _ _)
    apply le_trans (add_le_add_right (abs_add_le _ _) _)
    apply le_trans (add_le_add_right (add_le_add_right (abs_sub _ _) _) _)
    rw [abs_mul (_-_), abs_pow, abs_mul (8*a^2*n), abs_mul (32*a^2), abs_pow]
    linarith only [mul_le_mul_of_nonneg_left h2 (abs_nonneg (16*a^3-8*a*n)),
      mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg (8*a^2*n)),
      mul_le_mul_of_nonneg_left (hs.trans (h1.trans h2)) (abs_nonneg (3*a*n^2))]
  have hY : |Y| ≤ V*|S|^2 := by
    unfold Y V
    apply le_trans (abs_sub _ _)
    apply le_trans (add_le_add_right (abs_add_le _ _) _)
    apply le_trans (add_le_add_right (add_le_add_right (abs_add_le _ _) _) _)
    apply le_trans (add_le_add_right (add_le_add_right (add_le_add_right (abs_sub _ _) _) _) _)
    apply le_trans (add_le_add_right (add_le_add_right (add_le_add_right
      (add_le_add_right (abs_sub _ _) _) _) _) _)
    rw [abs_mul (4*a*n) b,abs_of_pos hb,abs_mul (16*a^2),abs_pow,abs_mul (4*a*n) S,
      abs_mul (4*n),abs_pow]
    rw [← sq_abs] at hbl
    linarith only [mul_le_mul_of_nonneg_left hbl (abs_nonneg (4*a*n)),
      mul_le_mul_of_nonneg_left (hs.trans h1) (abs_nonneg (4*a^2*n)),
      mul_le_mul_of_nonneg_left h1 (abs_nonneg (4*a*n)),
      mul_le_mul_of_nonneg_left (hs.trans h1) (abs_nonneg (4*n^2))]
  have hYb := mul_le_mul_of_nonneg_right hY hb.le
  have hh := abs_add_le X (Y*b)
  rw [← hE,abs_mul,abs_pow,abs_mul,abs_of_pos (show 0<16*a by omega),
    abs_mul Y,abs_of_pos hb] at hh
  have hu : b ≤ |b-S|+|S| := by linarith only [le_abs_self (b-S),le_abs_self S]
  have hv0 : 0 ≤ V := by unfold V; positivity
  apply le_of_mul_le_mul_right _ (show 0 < |S|^3 by exact pow_pos (by omega) _)
  linarith only [hh,hX,hYb,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ V*|S|^2 by positivity),
    mul_le_mul_of_nonneg_right hV (show 0 ≤ |b-S| *|S|^2 by positivity),
    mul_le_mul_of_nonneg_right (show 2 ≤ 16*a by omega)
      (show 0 ≤ |b-S| *|S|^3 by positivity)]

private lemma uniform {I : Set ℤ} (hi : I.Finite) {P : ℤ → ℤ → Prop}
    (h : ∀ i ∈ I, ∃ M : ℤ, ∀ z, P i z → z ≤ M) :
    ∃ M : ℤ, ∀ i ∈ I, ∀ z, P i z → z ≤ M := by
  choose! f hf using h
  obtain ⟨B,hB⟩ := (hi.image f).bddAbove
  exact ⟨B,fun i hI z hz => (hf i hI z hz).trans (hB ⟨i,hI,rfl⟩)⟩

private lemma poly_bound {a n : ℤ} (ha : 0 < a) (hn : n ≠ 0) :
    ∃ T : ℤ, ∀ S b : ℤ, 0 < b → b ≤ 2*S^2 →
      (4*S^2-n+4*a*S-2*b*S)^2*a=4*(a*b+n)*(b*(S^2-n)+a*n) → |S| ≤ T := by
  let U := |16*a^3-8*a*n|+|8*a^2*n|+|32*a^2|+|3*a*n^2|
  let V := |4*a*n| *2+|4*a^2*n|+|16*a^2|+|4*a*n|+|4*n^2|+|4*n|
  let I := Set.Icc (-(U+V)) (U+V)
  let P (l Z : ℤ) := ∃ S : ℤ, Z=|S| ∧
      (4*S^2-n+4*a*S-2*(S+l)*S)^2*a=4*(a*(S+l)+n)*((S+l)*(S^2-n)+a*n)
  have he : ∀ l ∈ I, ∃ M, ∀ Z, P l Z → Z ≤ M := by
    intro l _
    obtain ⟨B,hB⟩ := poly_forbidden (a:=a) hn l
    refine ⟨B,?_⟩
    rintro _ ⟨S,rfl,hS⟩
    exact le_of_not_gt (fun h => hB S h hS)
  obtain ⟨M,hM⟩ := uniform (Set.finite_Icc _ _) he
  refine ⟨max (max V 1) M,?_⟩
  intro S b hb hbl hh
  by_cases hs : max V 1 ≤ |S|
  · obtain ⟨hV,h1⟩ := max_le_iff.mp hs
    have hu : |b-S| ≤ U+V := poly_offset ha hb h1 hbl hh hV
    exact le_max_of_le_right (hM (b-S) (abs_le.mp hu) _ ⟨S,rfl,by
      rw [show S+(b-S)=b by omega]; exact hh⟩)
  · exact le_max_of_le_left (le_of_not_ge hs)

/-- Two nested spacings. The first uses that B is small relative to s².
The second uses that e is small relative to B. -/
theorem squeeze (a h C L M : ℤ) (ha : 0 < a) (hh : h ≠ 0) :
    ∃ T : ℤ, 0<T ∧ ∀ x B e v : ℤ, T < |B| → T*|B| < x → T*|e| ≤ |B| →
      v^2=(2*h*x+a*B)^2+C*x+L*e+M →
      C=0 ∧ L*e+M=0 ∧ (v=2*h*x+a*B ∨ v= -(2*h*x+a*B)) := by
  let D := |C|+|L|+|M|
  let T := 1+a+|L|+|M|+D^2+2*a*D
  have hd : 0 ≤ D := by unfold D; positivity
  have hl := abs_nonneg L
  have hm := abs_nonneg M
  have hd2 : 0 ≤ D^2 := sq_nonneg _
  have had := mul_nonneg ha.le hd
  have ht : 1+a+|L|+|M|+D^2+2*a*D=T := rfl
  have ht1 : 1 ≤ T := by linarith only [ht,ha,hl,hm,hd2,had]
  refine ⟨T,ht1,?_⟩
  intro x B e v hB hx he hv
  have hb : 1 ≤ |B| := by omega
  have hbx : |B| ≤ x := by linarith only [hx,mul_le_mul_of_nonneg_right ht1 (abs_nonneg B)]
  have heb : |e| ≤ |B| := by linarith only [he,mul_le_mul_of_nonneg_right ht1 (abs_nonneg e)]
  have hx' : 0 < x := by omega
  let R := 2*h*x+a*B
  have hr : x ≤ |R| := by
    have hu : a ≤ T := by linarith only [ht,hl,hm,hd2,had]
    have h1 := mul_le_mul_of_nonneg_right hu (abs_nonneg B)
    have h2 := abs_sub R (a*B)
    rw [show R-a*B=2*h*x by unfold R; ring,abs_mul,abs_mul,abs_of_pos (show (0:ℤ)<2 by decide),
      abs_of_pos hx',abs_mul,abs_of_pos ha] at h2
    linarith only [h1,h2,hx,mul_le_mul_of_nonneg_right (Int.one_le_abs hh) hx'.le]
  have hw : ∃ w, w^2=v^2 ∧ x ≤ |w+R| := by
    by_cases h : x ≤ |v+R|
    · exact ⟨v,rfl,h⟩
    refine ⟨-v,by ring,?_⟩
    have hh' := abs_add_le (v+R) (-v+R)
    rw [show v+R+(-v+R)=2*R by ring,abs_mul,abs_of_pos (show (0:ℤ)<2 by decide)] at hh'
    linarith only [h,hh',hr]
  obtain ⟨w,hw,hw'⟩ := hw
  let d := w-R
  have hprod : d*(w+R)=C*x+L*e+M := by
    change v^2=R^2+C*x+L*e+M at hv
    unfold d
    linarith only [hw,hv]
  have hD : |d| ≤ D := by
    apply le_of_mul_le_mul_right _ hx'
    calc
      _ ≤ |d*(w+R)| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw' (abs_nonneg _)
      _ ≤ |C*x|+|L*e|+|M| := by
        rw [hprod]
        exact le_trans (abs_add_le _ _) (add_le_add_right (abs_add_le _ _) _)
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_pos hx']
        unfold D
        linarith only [mul_le_mul_of_nonneg_left (heb.trans hbx) hl,
          mul_le_mul_of_nonneg_left (hb.trans hbx) hm]
  have hD2 : |d^2| ≤ D^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hD _
  have hd' : d*(4*h*x+2*a*B)+d^2=C*x+L*e+M := by
    unfold d R at hprod ⊢
    linarith only [hprod]
  have hC : 4*h*d-C=0 := by
    have hu : (4*h*d-C)*x=L*e+M-d^2-2*a*d*B := by linarith only [hd']
    have hv' : |L*e+M-d^2-2*a*d*B| < x := by
      apply lt_of_le_of_lt (abs_sub _ _)
      apply lt_of_le_of_lt (add_le_add_right (abs_sub _ _) _)
      apply lt_of_le_of_lt (add_le_add_right (add_le_add_right (abs_add_le _ _) _) _)
      rw [abs_mul L, abs_mul _ B,abs_mul _ d,abs_mul,abs_of_pos ha,abs_of_pos (show (0:ℤ)<2 by decide)]
      unfold T at hx
      linarith only [hx,mul_le_mul_of_nonneg_left heb hl,
        mul_le_mul_of_nonneg_left hb hm,hD2,mul_le_mul_of_nonneg_left hb hd2,
        mul_le_mul_of_nonneg_right hD (mul_nonneg ha.le (abs_nonneg B)),
        mul_nonneg ha.le (abs_nonneg B),hb]
    by_contra h
    rw [← hu] at hv'
    have h1 := abs_bound (y:=x) h
    rw [abs_of_pos hx'] at h1
    omega
  have hm' : (2*a*d)*B=L*e+M-d^2 := by linarith only [hd',congrArg (· * x) hC]
  have hd0 : d=0 := by
    by_contra h
    have h1 := abs_bound (y:=B) (show 2*a*d ≠ 0 by positivity)
    rw [hm'] at h1
    have h2 := le_trans h1 (le_trans (abs_sub _ _) (add_le_add_right (abs_add_le _ _) _))
    rw [abs_mul L] at h2
    have h3 : |L|+|M|+D^2+1 ≤ T := by linarith only [ht,ha,had]
    by_cases he0 : e=0
    · rw [he0,abs_zero,mul_zero] at h2
      linarith only [hB,h2,h3,hD2,hl]
    · linarith only [h2,he,hD2,mul_le_mul_of_nonneg_right h3 (abs_nonneg e),
        mul_le_mul_of_nonneg_left (Int.one_le_abs he0) hm,
        mul_le_mul_of_nonneg_left (Int.one_le_abs he0) hd2,Int.one_le_abs he0]
  rw [hd0] at hC hm'
  have hc : C=0 := by linarith only [hC]
  refine ⟨hc,by linarith only [hm'],sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
  have hwR : w=R := sub_eq_zero.mp hd0
  rw [← hw,hwR]

private lemma reduced_sq {n p c d X z e : ℤ} (hc : 0 < c)
    (hz : z^2=c*d+n) (he : (n*z-2*c*X)^2=c*e+n^3)
    (hx : p*n*(c+d)=2*p*z*X+X^2+p^2*n-n^2) :
    (n*X-p*(n*z-2*c*X))^2=(p*c+n)*(p*e+n^3) := by
  apply mul_left_cancel₀ hc.ne'
  linear_combination -(c*n^2)*hx - p*n^3*hz + p*(p*c+n)*he

private lemma transfer {n a b c d X z h : ℤ} (ha : 0 < a)
    (h1 : 2*a*b*h*z = (b-a)*X^2 - 2*a*h*X - n*(a*b+n)*(b-a) - a*h^2)
    (h2 : a*n*(c+d) = 2*a*z*X + X^2 + a^2*n-n^2) :
    b*n*(c+d) = 2*b*z*(X+h)+(X+h)^2+b^2*n-n^2 := by
  apply mul_left_cancel₀ ha.ne'
  linear_combination b*h2 - h1

private lemma sq_a {n a c d X z h s B e : ℤ} (hc : 0 < c)
    (hz : z^2=c*d+n) (hs : s^2=a*c+n)
    (he : B^2=c*e+n^3) (hB : B=n*z-2*c*(X+h))
    (hx : a*n*(c+d) = 2*a*z*X + X^2 + a^2*n-n^2) :
    (n*X-a*(B+2*c*h))^2=(2*h*s^2+a*B)^2+(n^3-4*h^2*n)*s^2+a*n*e+(-a^2*n^3) := by
  have ha : B+2*c*h=n*z-2*c*X := by linarith only [hB]
  have he' : (n*z-2*c*X)^2=c*(e+4*h*B+4*h^2*c)+n^3 := by
    rw [← ha]
    linear_combination he
  rw [ha,reduced_sq hc hz he' hx,hs]
  linear_combination -a^2*he

private lemma terminal {n a b c d X z h s B e : ℤ}
    (hn : n ≠ 0) (ha : 0 < a) (hc : 0 < c) (hh : h ≠ 0)
    (hz : z^2=c*d+n) (hs : s^2=a*c+n)
    (he : B^2=c*e+n^3) (hB : B=n*z-2*c*(X+h))
    (hy : b*n*(c+d) = 2*b*z*(X+h)+(X+h)^2+b^2*n-n^2)
    (hC : n^3-4*h^2*n=0) (hL : a*n*e+(-a^2*n^3)=0)
    (hpos : n*X-a*(B+2*c*h)=2*h*s^2+a*B) :
    ∃ S : ℤ, S^2=s^2 ∧
      (4*S^2-n+4*a*S-2*b*S)^2*a=4*(a*b+n)*(b*(S^2-n)+a*n) := by
  have hn2 : n^2=4*h^2 := mul_right_cancel₀ hn (by linarith only [hC])
  have he' : e=a*n^2 := mul_left_cancel₀ (mul_ne_zero ha.ne' hn) (by linarith only [hL])
  have hBs : B^2=(2*h*s)^2 := by
    rw [he'] at he; rw [mul_pow,mul_pow,hs]
    linear_combination he + (a*c+n)*hn2
  obtain ⟨S,hS,hB'⟩ : ∃ S : ℤ, S^2=s^2 ∧ B=2*h*S := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hBs with h|h
    · exact ⟨s,rfl,h⟩
    · exact ⟨-s,by ring,by linarith only [h]⟩
  have hY := reduced_sq hc hz (show (n*z-2*c*(X+h))^2=c*e+n^3 by rw [← hB];exact he) hy
  rw [← hB, he'] at hY
  have h1 : n*(X+h)-b*B=h*(4*S^2-n+4*a*S-2*b*S) := by
    linear_combination hpos+(2*a-b)*hB'-2*h*hs-4*h*hS
  have h2 : (4*S^2-n+4*a*S-2*b*S)^2=4*(b*c+n)*(a*b+n) := by
    rw [h1,mul_pow] at hY
    apply mul_left_cancel₀ (pow_ne_zero 2 hh)
    linear_combination hY + (b*c+n)*(a*b+n)*hn2
  exact ⟨S,hS,by linear_combination a*h2 - 4*(a*b+n)*b*(hS+hs)⟩

private lemma negative_impossible {n a c X z h s B : ℤ}
    (hn : n ≠ 0) (hs : s^2=a*c+n)
    (hB : B=n*z-2*c*(X+h))
    (hneg : n*X-a*(B+2*c*h)= -(2*h*s^2+a*B)) (hc : 0 < c)
    (hb : |B| ≤ c) (hz : (1+2*|h|)*c < |z|) : False := by
  have hx : X= -2*h := mul_left_cancel₀ hn (by linear_combination hneg-2*h*hs)
  rw [hx] at hB
  have hu := abs_bound (y:=z) hn
  rw [show n*z=B-2*h*c by linarith only [hB]] at hu
  have hh := hu.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_pos (show (0:ℤ)<2 by decide),abs_of_pos hc] at hh
  linarith only [hz,hb,hh]

private lemma z_lower {G c d n z : ℤ} (hG : 1 ≤ G)
    (hc : 0 < c) (hcd : c < d) (hd : c^3 ≤ G*d) (hc' : 2*|n| ≤ c)
    (hz : z^2=c*d+n) : c^2 ≤ 2*G*|z| := by
  have hc2 : c ≤ c^2 := by nlinarith only [hc]
  have h1 := mul_le_mul_of_nonneg_right hd hc.le
  have h2 := mul_le_mul_of_nonneg_right (show -2*n ≤ c by linarith only [hc',neg_le_abs n])
    (show 0 ≤ G by omega)
  have h3 := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ G by omega)
  have h5 : c^2 ≤ c*d := by rw [sq]; exact mul_le_mul_of_nonneg_left hcd.le hc.le
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ G by omega)
  have hu : c^4 ≤ 2*G*z^2 := by
    rw [hz]
    linarith only [h1,h2,h3,h6]
  by_contra! h
  have he := pow_lt_pow_left₀ h (by have hg : 0 < G := (by omega); positivity) (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow,sq_abs] at he
  linarith only [hu,he,show 0 ≤ G*z^2 by have hg : 0 < G := (by omega); positivity,mul_le_mul_of_nonneg_right hG (show 0 ≤ 2*G*z^2 by have hg : 0 < G := (by omega); positivity)]

private lemma b_upper {n b c d X z B h E : ℤ}
    (hb : 0 < b) (hbc : b < c)
    (hz : z^2=c*d+n) (hB : B=n*z-2*c*(X+h))
    (hy : b*n*(c+d) = 2*b*z*(X+h)+(X+h)^2+b^2*n-n^2)
    (hx : X^2 ≤ E*c^2) :
    b*|z| *|B| ≤ (2*n^2+|n|+2*E+2*h^2)*c^3 := by
  have hc : 0 < c := by omega
  have hc1 : 1 ≤ c^2 := by nlinarith only [hc]
  have he : b*z*B = -(c-b)*n^2 - b*n*c*(c-b) + c*(X+h)^2 := by
    linear_combination b*z*hB+b*n*hz+c*hy
  have hd : (X+h)^2 ≤ (2*E+2*h^2)*c^2 := by
    linarith only [hx,sq_nonneg (X-h),mul_le_mul_of_nonneg_left hc1 (sq_nonneg h)]
  have he2 : b*(c-b) ≤ c^2 := by
    rw [sq]; exact mul_le_mul hbc.le (by omega) (by omega) hc.le
  rw [← abs_of_pos hb,← abs_mul,← abs_mul,he]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add_right (abs_sub _ _) _)
  simp only [abs_mul,abs_pow,abs_neg,abs_of_pos (sub_pos.mpr hbc),abs_of_pos hb,abs_of_pos hc,sq_abs]
  linarith only [show 0 ≤ n^2*c^3 by positivity,mul_le_mul_of_nonneg_right (show c-b ≤ c by omega) (sq_nonneg n),
    mul_le_mul_of_nonneg_right hc1 (show 0 ≤ c*n^2 by positivity),
    mul_le_mul_of_nonneg_right he2 (show 0 ≤ |n| * c by positivity),
    mul_le_mul_of_nonneg_left hd hc.le]

private lemma exists_seed {n c d X z B h : ℤ} (hn : ¬ Square n)
    (hz : z^2=c*d+n) (hB : B=n*z-2*c*(X+h)) :
    ∃ e : ℤ, e ≠ 0 ∧ B^2=c*e+n^3 := by
  let e := n^2*d-4*n*z*(X+h)+4*c*(X+h)^2
  have he : B^2=c*e+n^3 := by rw [hB]; unfold e; linear_combination n^2*hz
  refine ⟨e,?_,he⟩
  intro he0
  have hn0 : (n:ℚ) ≠ 0 := by exact_mod_cast nonsquare_ne_zero hn
  have hh : (B:ℚ)^2=(n:ℚ)*n^2 := by
    rw [he0] at he
    exact_mod_cast (show B^2=n*n^2 by linarith only [he])
  have hs : IsSquare (n:ℚ) := by
    refine ⟨(B:ℚ)/n,?_⟩
    rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hn0 hn0),← sq,← sq,hh]
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp hs
  exact hn ⟨w,by rw [sq,← hw]⟩

private lemma threshold (G N U T : ℤ) (hG : 1 ≤ G) (ht : 1 ≤ T) :
    ∃ B₀ : ℤ, ∀ b c z x B e : ℤ, 0<b → B₀ < b → b<c → c ≤ 2*x →
      c^2 ≤ 2*G*|z| → b*|z| *|B| ≤ U*c^3 → e ≠ 0 → B^2=c*e+N →
      2*T^2 < c ∧ T*c < |z| ∧ T < |B| ∧ T*|B| < x ∧ T*|e| ≤ |B| ∧ |B| ≤ c := by
  refine ⟨max (max (2*T^2) (2*G*T)) (max (T^2+|N|) (max (2*T*|N|) (4*T*G*U))),?_⟩
  intro b c z x B e hb hb' hbc hx hz hu he heq
  simp only [max_lt_iff] at hb'
  obtain ⟨⟨hc₁,hz₁⟩,hc₂,hc₃,hu₁⟩ := hb'
  have hc : 0 < c := by omega
  have ht0 : 0<T := by omega
  have hg : 0<G := by omega
  have hz' : T*c < |z| := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*G by omega)
    linarith only [mul_lt_mul_of_pos_right (hz₁.trans hbc) hc,hz]
  have hB : T < |B| := by
    by_contra! h
    have hh := abs_bound (y:=c) he
    rw [abs_of_pos hc,mul_comm e c,show c*e=B^2-N by linarith only [heq]] at hh
    have hh' := hh.trans (abs_sub _ _)
    rw [abs_pow] at hh'
    linarith only [pow_le_pow_left₀ (abs_nonneg _) h 2,hh',hc₂,hbc]
  have hb₁ : b*|B| ≤ 2*G*U*c := by
    apply le_of_mul_le_mul_right _ (show 0<c^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hz (show 0 ≤ b*|B| by positivity),
      mul_le_mul_of_nonneg_left hu hg.le]
  have hb₂ : 2*T*|B| < c := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [mul_le_mul_of_nonneg_left hb₁ ht0.le,mul_lt_mul_of_pos_right hu₁ hc]
  have ht' : |B| ≤ c := by
    linarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg B),hb₂,abs_nonneg B]
  refine ⟨hc₁.trans hbc,hz',hB,by linarith only [hb₂,hx],?_,ht'⟩
  have h₁ : c*|e| ≤ |B|^2+|N| := by
    rw [← abs_of_pos hc,← abs_mul,show c*e=B^2-N by linarith only [heq]]
    rw [← abs_pow]; exact abs_sub _ _
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_left h₁ ht0.le, hc₃,hbc,
    mul_le_mul_of_nonneg_right (show 1 ≤ |B| by omega) hc.le,
    mul_lt_mul_of_pos_right hb₂ (show 0 < |B| by omega)]

/-- At fixed a and fixed nonzero error difference h, b is bounded.
The integer z and X satisfy the two polynomial equations of Section 2. -/
private theorem moving_b {n a h : ℤ} (E G : ℤ)
    (hn : ¬ Square n) (ha : 0 < a) (hh : h ≠ 0) (hg : 1 ≤ G) :
    ∃ B₀ : ℤ, ∀ b c d X z s : ℤ, 0<b → b<c → c<d → 2*|n| ≤ c →
      c^3 ≤ G*d → X^2 ≤ E*c^2 → z^2=c*d+n → s^2=a*c+n →
      2*a*b*h*z = (b-a)*X^2 - 2*a*h*X - n*(a*b+n)*(b-a) - a*h^2 →
      a*n*(c+d) = 2*a*z*X + X^2 + a^2*n-n^2 → b ≤ B₀ := by
  have hn0 := nonsquare_ne_zero hn
  obtain ⟨P,hP⟩ := poly_bound ha hn0
  obtain ⟨T,ht,ht'⟩ := squeeze a h (n^3-4*h^2*n) (a*n) (-a^2*n^3) ha hh
  let V := max (max P T) (1+2*|h|)
  have htV : T ≤ V := (le_max_right _ _).trans (le_max_left _ _)
  have hpV : P ≤ V := (le_max_left _ _).trans (le_max_left _ _)
  have hhV : 1+2*|h| ≤ V := le_max_right _ _
  have hv : 1 ≤ V := by omega
  obtain ⟨B₀,hbound⟩ := threshold G (n^3) (2*n^2+|n|+2*E+2*h^2) V hg hv
  refine ⟨B₀,?_⟩
  intro b c d X z s hb hbc hcd hcn hgap hX hz hs he hx
  by_contra! hbig
  let B := n*z-2*c*(X+h)
  have hB : B=n*z-2*c*(X+h) := rfl
  have hc : 0 < c := by omega
  have hy := transfer ha he hx
  have hzl := z_lower hg hc hcd hgap hcn hz
  have hbu := b_upper hb hbc hz hB hy hX
  have hc' : c ≤ 2*s^2 := by
    linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hc.le, hs,
      neg_le_abs n,hcn,hc]
  obtain ⟨e,he0,heq⟩ := exists_seed hn hz hB
  obtain ⟨hc₁,hz₁,hB₁,hB₂,he₁,hB₃⟩ :=
    hbound b c z (s^2) B e hb hbig hbc hc' hzl hbu he0 heq
  have hBt := (mul_le_mul_of_nonneg_right htV (abs_nonneg B)).trans_lt hB₂
  have het := (mul_le_mul_of_nonneg_right htV (abs_nonneg e)).trans he₁
  obtain ⟨hC,hL,hor⟩ :=
    ht' (s^2) B e (n*X-a*(B+2*c*h)) (htV.trans_lt hB₁) hBt het
      (sq_a hc hz hs heq hB hx)
  rcases hor with hp | hm
  · obtain ⟨S,hS,hpoly⟩ := terminal hn0 ha hc hh hz hs heq hB hy hC hL hp
    have hu := hP S b hb (by omega) hpoly
    have hv₂ := pow_le_pow_left₀ (abs_nonneg S) (hu.trans hpV) 2
    rw [sq_abs,hS] at hv₂
    omega
  · exact negative_impossible hn0 hs hB hm hc hB₃
      ((mul_le_mul_of_nonneg_right hhV hc.le).trans_lt hz₁)

theorem cubic_slice_bounded {n : ℤ} (hn : ¬ Square n) (K : ℤ) (hk : 0 < K) :
    ∃ B₀ : ℤ, ∀ q : Quad, Valid n q → q.d ≤ K^2*q.c^3 → q.b ≤ B₀ := by
  let G := 3000*|n|^4
  let E := 18*|n|^2*K^2
  let H := |n| + 38*|n|^2*K
  let I := {h : ℤ | h ≠ 0 ∧ |h| ≤ H}
  have hi : I.Finite := by
    apply (Set.finite_Icc (-H) H).subset
    exact fun _ hh => abs_le.mp hh.2
  have hn0 := abs_pos.mpr (nonsquare_ne_zero hn)
  have hg : 1 ≤ G := by have : 0 < G := (by unfold G; positivity); omega
  let P (a h b : ℤ) := ∃ c d X z s : ℤ, 0<b ∧ b<c ∧ c<d ∧ 2*|n| ≤ c ∧
      c^3 ≤ G*d ∧ X^2 ≤ E*c^2 ∧ z^2=c*d+n ∧ s^2=a*c+n ∧
      2*a*b*h*z = (b-a)*X^2 - 2*a*h*X - n*(a*b+n)*(b-a) - a*h^2 ∧
      a*n*(c+d) = 2*a*z*X + X^2 + a^2*n-n^2
  let R (a b : ℤ) := ∃ h ∈ I, P a h b
  have hr : ∀ a ∈ Set.Icc (1:ℤ) (G*K^2), ∃ M, ∀ b, R a b → b ≤ M := by
    intro a ha
    have ha' : 0 < a := ha.1
    have hp : ∀ h ∈ I, ∃ M, ∀ b, P a h b → b ≤ M := by
      intro h hh
      obtain ⟨B,hB⟩ := moving_b E G hn ha' hh.1 hg
      refine ⟨B,?_⟩
      rintro b ⟨c,d,X,z,s,hb,hbc,hcd,hcn,hgap,hx,hz,hs,hh₁,hh₂⟩
      exact hB b c d X z s hb hbc hcd hcn hgap hx hz hs hh₁ hh₂
    obtain ⟨B,hB⟩ := uniform hi hp
    refine ⟨B,?_⟩
    rintro b ⟨h,hh,hp⟩
    exact hB h hh b hp
  obtain ⟨M,hM⟩ := uniform (Set.finite_Icc _ _) hr
  refine ⟨max M (max (2*|n|) (2000*|n|^5)),?_⟩
  rintro ⟨a,b,c,d⟩ hq hd
  change d ≤ K^2*c^3 at hd
  change b ≤ _
  have ha : 0 < a := hq.pos
  have hab : a < b := hq.ab
  have hbc : b < c := hq.bc
  have hcd : c < d := hq.cd
  have hc : 0 < c := by omega
  rcases le_or_gt c (max (2*|n|) (2000*|n|^5)) with h|h
  · exact le_max_of_le_right (hbc.le.trans h)
  obtain ⟨hcn,hcg⟩ := max_lt_iff.mp h
  have hgap : a^2*c^3 ≤ G*d := cubic_gap hn hq hcg
  have ha2 : a ≤ a^2 := by nlinarith only [ha]
  have hA : a ≤ G*K^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hc 3)
    linarith only [mul_le_mul_of_nonneg_right ha2 (pow_pos hc 3).le,hgap,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ G by omega)]
  have hgap' : c^3 ≤ G*d := by
    linarith only [hgap,mul_le_mul_of_nonneg_right (show 1 ≤ a^2 by omega) (pow_pos hc 3).le]
  obtain ⟨s,hs⟩ := hq.sac
  obtain ⟨h,X,z,h₀,h₁,hX,hz,hz',hh⟩ := Gap.cubic_data hn hk hq hcn.le hd
  exact le_max_of_le_left (hM a ⟨ha,hA⟩ b ⟨h,⟨h₀,h₁⟩,c,d,X,z,s,
    ha.trans hab,hbc,hcd,hcn.le,hgap',hX,hz,hs,hz',hh⟩)

/-- Theorem 7 in the cubic range, with an arbitrary constant factor.
The proof is unconditional and does not use any integral-point result. -/
theorem finite_cubic_window {n : ℤ} (hn : ¬ Square n) (K : ℤ) (hk : 0 < K) :
    {q : Quad | Valid n q ∧ q.d ≤ K^2*q.c^3}.Finite := by
  obtain ⟨B,hB⟩ := cubic_slice_bounded hn K hk
  apply (Descent.CubicSlice.finite_bounded_second hn B K hk).subset
  rintro q ⟨hq,hd⟩
  exact ⟨hq,hB q hq hd,hd⟩

end Dn.Cubic

namespace Dn

theorem finite_cubic {n : ℤ} (hn : ¬ Square n) : (slice n 3).Finite := by
  simpa only [one_pow,one_mul,slice] using Cubic.finite_cubic_window hn 1 (by decide)

theorem finite_exponent_le_three {n : ℤ} (hn : ¬ Square n) {M : ℕ} (hm : M ≤ 3) :
    (slice n M).Finite := by
  apply (finite_cubic hn).subset
  rintro q ⟨hv,hd⟩
  exact ⟨hv,hd.trans (pow_le_pow_right₀ (by have := hv.c_three; omega) hm)⟩

end Dn
end

/-! Source module Dn.Slices -/
section
/-!
Quantifiers and cases of Theorem 7. The cubic range is proved
unconditionally. Higher ranges have three named obligations, with
regularity and ordering part of their domains.
-/
noncomputable section
namespace Dn
open Set Filter

theorem finite_if_c_bounded {n : ℤ} {M : ℕ} {S : Set Quad}
    (hs : S ⊆ slice n M) (h : ∃ C : ℤ, ∀ q ∈ S, q.c ≤ C) : S.Finite := by
  obtain ⟨C,hC⟩ := h
  apply (finite_window n (C^M).toNat).subset
  intro q hq
  obtain ⟨hv, hd⟩ := hs hq
  have hc := hv.c_three
  refine ⟨hv,hd.trans ((pow_le_pow_left₀ (by omega : 0 ≤ q.c) (hC q hq) M).trans ?_)⟩
  omega

theorem finite_quadratic {n : ℤ} (hn : ¬Square n) :
    (slice n 2).Finite := by
  apply finite_if_c_bounded (M := 2) (n := n) (Set.Subset.refl _)
  refine ⟨max (2000*|n|^5) (3000*|n|^4), ?_⟩
  rintro q ⟨hv,hd⟩
  rcases le_or_gt q.c (2000*|n|^5) with h|h
  · exact h.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  have hc := hv.c_three
  have ha := hv.pos
  have gap := cubic_gap hn hv h
  have h1 : 1 ≤ q.a ^ 2 := by nlinarith
  apply le_of_mul_le_mul_right _ (show (0:ℤ) < q.c^2 by positivity)
  calc
    q.c * q.c^2 = q.c^3 := by ring
    _ ≤ q.a^2*q.c^3 := le_mul_of_one_le_left (by positivity) h1
    _ ≤ _ := gap
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

theorem finite_small_exponent {n : ℤ} (hn : ¬Square n) {M : ℕ} (hm : M ≤ 2) :
    (slice n M).Finite := by
  apply (finite_quadratic hn).subset
  rintro q ⟨hv,hd⟩
  exact ⟨hv,hd.trans (pow_le_pow_right₀ (by have := hv.c_three; omega) hm)⟩

def Regular (n : ℤ) (q : Quad) : Prop :=
  ∃ r : ℤ, 0 ≤ r ∧ r^2 = q.a*q.b+n ∧ q.c = q.a+q.b+2*r

/-- The outstanding parts of §§4–6. Only exponents ≥ 4 are needed. -/
structure SliceInputs (n : ℤ) : Prop where
  regular : ∀ M : ℕ, 4 ≤ M → {q ∈ slice n M | Regular n q}.Finite
  growing : ∀ M : ℕ, 4 ≤ M → ∃ A : ℤ, ∀ q ∈ slice n M, ¬Regular n q → q.a ≤ A
  fixed : ∀ M : ℕ, 4 ≤ M → ∀ a : ℤ, 0 < a →
    {q ∈ slice n M | ¬Regular n q ∧ q.a = a}.Finite

theorem finiteSlices_of_cases {n : ℤ} (hn : ¬Square n) (h : SliceInputs n) :
    FiniteSlices n := by
  intro M
  rcases le_or_gt M 3 with hm|hm
  · exact finite_exponent_le_three hn hm
  obtain ⟨A,hA⟩ := h.growing M hm
  have hi := (finite_Icc (1:ℤ) A).biUnion (t := fun a =>
    {q ∈ slice n M | ¬Regular n q ∧ q.a = a}) (fun a ha => h.fixed M hm a ha.1)
  apply ((h.regular M hm).union hi).subset
  intro q hq
  by_cases hr : Regular n q
  · exact Or.inl ⟨hq,hr⟩
  right
  simp only [Set.mem_iUnion]
  exact ⟨q.a, ⟨hq.1.pos, hA q hq hr⟩, hq, hr, rfl⟩

theorem real_slices {n : ℤ} (h : FiniteSlices n) (M : ℝ) :
    {q : Quad | Valid n q ∧ (q.d : ℝ) ≤ (q.c : ℝ)^M}.Finite := by
  obtain ⟨m,hm⟩ := exists_nat_gt M
  apply (h m).subset
  rintro q ⟨hv, hd⟩
  refine ⟨hv, ?_⟩
  have h1 : (1:ℝ) ≤ q.c := by
    exact_mod_cast (show (1:ℤ) ≤ q.c by have := hv.c_three; omega)
  have he := hd.trans (Real.rpow_le_rpow_of_exponent_le h1 hm.le)
  rw [Real.rpow_natCast] at he
  exact_mod_cast he

/-- The logarithmic consequence of Theorem 7 used by both routes. -/
theorem escape_of_finiteSlices {n : ℤ} (h : FiniteSlices n)
    {s : ℕ → Quad} (hv : ∀ i, Valid n (s i))
    (hc : Tendsto (fun i => (s i).c) atTop atTop) : Escape n s := by
  refine ⟨hv,hc,tendsto_atTop.mpr ?_⟩
  intro B
  obtain ⟨M,hm⟩ := exists_nat_gt B
  obtain ⟨C,hC⟩ := ((h M).image Quad.c).bddAbove
  filter_upwards [hc.eventually (eventually_gt_atTop C)] with i hi
  refine hm.le.trans (((ratio_lt_iff (hv i) M).mpr ?_).le)
  exact lt_of_not_ge (fun hle => hi.not_le (hC ⟨s i,⟨hv i,hle⟩,rfl⟩))

end Dn
end
end

/-! Source module Dn.InitialTie -/
section
/-! Initial ties in Corollary 19. The height normalization may be any
real sequence tending to infinity, including log c and log(abc). -/

noncomputable section
namespace Dn.Direction
open Filter Topology Real

variable {n : ℤ} {s : ℕ → Quad} {H : ℕ → ℝ} {p : Point}

/-- If the initial twists are n and a is large, the ordered triple must
take the plus sign in the terminal equation. -/
theorem regular_of_tie_equation {q : Quad} (hn : ¬Square n) (hv : Valid n q)
    (ha : 2 * |n| < q.a)
    (he : (n*q.c - n*q.a - n*q.b)^2 = 4*n*n*(q.a*q.b+n)) :
    Regular n q := by
  obtain ⟨r, hr⟩ := hv.sab
  have hn' := nonsquare_ne_zero hn
  have hh : (q.c-q.a-q.b)^2 = (2*|r|)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn')
    rw [mul_pow 2,sq_abs,hr]
    linear_combination he
  have hpos := hv.pos
  have hab := hv.ab
  have hbc := hv.bc
  have hsq : q.a^2 < (2*|r|)^2 := by
    have h1 := mul_lt_mul_of_pos_left hab hpos
    have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ q.b by omega) hpos.le
    rw [mul_pow 2,sq_abs,hr]
    linarith only [h1,h2,ha,hpos,neg_le_abs n]
  have hgt : q.a < 2*|r| := lt_of_not_ge
    (fun h => (not_le_of_gt hsq) (pow_le_pow_left₀ (by positivity) h 2))
  refine ⟨|r|,abs_nonneg _,(sq_abs _).trans hr,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h <;> omega

private theorem abs_root {m : ℤ} (h : Square m) : ∃ t : ℤ, 0 ≤ t ∧ t^2 = m := by
  obtain ⟨r,hr⟩ := h
  exact ⟨|r|,abs_nonneg _,(sq_abs r).trans hr⟩

/-- An initial maximum tie with all exponents positive forces an eventually
regular triple, unconditionally. The positivity hypothesis is explicit. -/
theorem initial_regular (hn : ¬Square n) (hs : Escape n s) (hH : Tendsto H atTop atTop)
    (ha : Level H (fun i => (s i).a) p.x)
    (hb : Level H (fun i => (s i).b) p.y)
    (hc : Level H (fun i => (s i).c) p.z)
    (hp : Pos p) (ht : Tie p) : ∀ᶠ i in atTop, Regular n (s i) := by
  choose r hr er using fun k => abs_root (hs.valid k).sab
  choose u hu eu using fun k => abs_root (hs.valid k).sac
  choose v hv ev using fun k => abs_root (hs.valid k).sbc
  have hn' := nonsquare_ne_zero hn
  let d : Witness H p :=
    ⟨fun k => (s k).a, fun k => (s k).b, fun k => (s k).c, r, u, v,
      n,n,n,hn',hn',hn',ha,hb,hc,
      Eventually.of_forall (fun k => ⟨hr k,hu k,hv k,er k,eu k,ev k⟩)⟩
  have hlarge := (ha.grows hH hp.1).eventually (eventually_gt_atTop ((2*|n| : ℤ):ℝ))
  filter_upwards [hlarge,(d.terminal_equation hH hp ht).2.2] with k hk he
  exact regular_of_tie_equation hn (hs.valid k) (by exact_mod_cast hk) he

/-- The assertion of Lemma 11, kept as a named hypothesis. -/
def Balanced (n : ℤ) : Prop :=
  ∀ s : ℕ → Quad, (∀ i, Valid n (s i)) → (∀ i, Regular n (s i)) →
    Tendsto (fun i => ((s i).b : ℝ)) atTop atTop →
    Tendsto (fun i => log (s i).a / log (s i).b) atTop (𝓝 1) → False

/-- If the first two exponents agree and are positive, then log a/log b → 1. -/
theorem log_ratio_one {x : ℝ} (hH : Tendsto H atTop atTop)
    (ha : Level H (fun i => (s i).a) x) (hb : Level H (fun i => (s i).b) x)
    (hx : 0 < x) : Tendsto (fun i => log (s i).a / log (s i).b) atTop (𝓝 1) := by
  have h := ha.2.div hb.2 hx.ne'
  rw [div_self hx.ne'] at h
  apply h.congr'
  filter_upwards [hH.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ hi.ne' _ _

theorem initial_not_all_equal (hn : ¬Square n) (hs : Escape n s)
    (hH : Tendsto H atTop atTop)
    (ha : Level H (fun i => (s i).a) p.x)
    (hb : Level H (fun i => (s i).b) p.y)
    (hc : Level H (fun i => (s i).c) p.z)
    (hp : Pos p) (hbal : Balanced n) : ¬ (p.x = p.y ∧ p.y = p.z) := by
  rintro ⟨hxy,hyz⟩
  have ht : Tie p := Or.inl ⟨hxy,(hxy.trans hyz).symm.le⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (initial_regular hn hs hH ha hb hc hp ht)
  let φ : ℕ → ℕ := fun i => N+i
  have hφ : Tendsto φ atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id
  have hrat := log_ratio_one (s := s) hH (hxy ▸ ha) hb hp.2.1
  exact hbal (s ∘ φ) (fun i => hs.valid (φ i)) (fun i => hN (φ i) (Nat.le_add_right _ _))
    ((hb.grows hH hp.2.1).comp hφ) (hrat.comp hφ)


theorem initial_order (hs : Escape n s) (hH : Tendsto H atTop atTop)
    (ha : Level H (fun i => (s i).a) p.x)
    (hb : Level H (fun i => (s i).b) p.y)
    (hc : Level H (fun i => (s i).c) p.z) : p.x ≤ p.y ∧ p.y ≤ p.z := by
  constructor
  · apply le_of_tendsto_of_tendsto ha.2 hb.2
    filter_upwards [hH.eventually (eventually_gt_atTop 0)] with i hi
    have h := hs.valid i
    exact div_le_div_of_nonneg_right
      (log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast h.ab.le)) hi.le
  · apply le_of_tendsto_of_tendsto hb.2 hc.2
    filter_upwards [hH.eventually (eventually_gt_atTop 0)] with i hi
    have h := hs.valid i
    exact div_le_div_of_nonneg_right
      (log_le_log (by exact_mod_cast h.pos.trans h.ab) (by exact_mod_cast h.bc.le)) hi.le

/-- The nonzero lower exponent is strictly smaller than the two tied ones
when the tie occurs before any subtraction, assuming Lemma 11. -/
theorem initial_unbalanced (hn : ¬Square n) (hs : Escape n s) (hH : Tendsto H atTop atTop)
    (ha : Level H (fun i => (s i).a) p.x)
    (hb : Level H (fun i => (s i).b) p.y)
    (hc : Level H (fun i => (s i).c) p.z)
    (hp : Pos p) (ht : Tie p) (hbal : Balanced n) :
    p.x < p.y ∧ p.y = p.z ∧ (∀ᶠ i in atTop, Regular n (s i)) := by
  have he := initial_not_all_equal hn hs hH ha hb hc hp hbal
  have hreg := initial_regular hn hs hH ha hb hc hp ht
  obtain ⟨le1,le2⟩ := initial_order (p:=p) hs hH ha hb hc
  have hyz : p.y = p.z := by
    rcases ht with (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩) <;> linarith
  exact ⟨lt_of_le_of_ne le1 (fun h => he ⟨h,hyz⟩),hyz,hreg⟩

end Dn.Direction
end
end

/-! Source module Dn.Regular -/
section
/-! Section 4. Exact identities of the regular triple and a uniform
separation of the two predicted leading terms. -/

noncomputable section
namespace Dn.RegularForms
open Filter
set_option maxHeartbeats 1500000

def C (j : ℕ) : ℝ := ((2*j).choose j : ℝ)
def B (j : ℕ) : ℝ := ((2*j+1).choose j : ℝ)

/-- The normalized error recurrence. The term at index zero is unused. -/
def T (K : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 3
  | j+2 => -K*T K (j+1)+(2+K/2)*C (j+2)

def D (K : ℝ) (j : ℕ) : ℝ := 2*C j - T K j

theorem C_pos (j : ℕ) : 0 < C j := by
  unfold C
  exact_mod_cast Nat.choose_pos (show j ≤ 2*j by omega)

theorem B_pos (j : ℕ) : 0 < B j := by
  unfold B
  exact_mod_cast Nat.choose_pos (show j ≤ 2*j+1 by omega)

theorem B_rel (j : ℕ) : B j*(j+1:ℝ) = C j*(2*j+1:ℝ) := by
  have h := Nat.choose_mul_succ_eq (2*j) j
  rw [show 2*j+1-j=j+1 by omega] at h
  unfold C B
  exact_mod_cast h.symm

theorem C_rel (j : ℕ) : (j+1:ℝ)*C (j+1) = 2*(2*j+1:ℝ)*C j := by
  have h := Nat.choose_succ_right_eq (2*j+1) j
  rw [show 2*j+1-j=j+1 by omega] at h
  have he : (2*j+1).choose (j+1)=(2*j+1).choose j :=
    Nat.eq_of_mul_eq_mul_right (by omega) h
  have hc : C (j+1) = B j+B j := by
    unfold B C
    rw [show 2*(j+1)=2*j+1+1 by omega,Nat.choose_succ_succ',he,Nat.cast_add]
  rw [hc]
  linarith only [B_rel j]

theorem D_rec (K : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    (j+1:ℝ)*D K (j+1) = K*(C j-(j+1:ℝ)*D K j) := by
  cases j with
  | zero => omega
  | succ j =>
    unfold D
    rw [T]
    linear_combination -(K/2)*C_rel (j+1)

/-- This induction eliminates the dependence on K from the error margin. -/
theorem D_bounds {K : ℝ} (hK : 0 ≤ K) (hk : K ≤ 1/2) (j : ℕ) (hj : 2 ≤ j) :
    0 ≤ D K j ∧ 2*(j+1:ℝ)*D K j ≤ C j := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h2 : C 2 = 6 := by norm_num [C,Nat.choose]
    have h3 : D K 2 = 0 := by
      unfold D
      rw [T,T,h2]
      ring
    rw [h3]
    constructor <;> linarith only [h2]
  | succ j hj ih =>
    have hv : 0 ≤ C j-(j+1:ℝ)*D K j := by linarith only [C_pos j,ih.2]
    have hr := D_rec K j (by omega)
    have hj0 : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    have hj1 : 0 < (j+1:ℝ) := by positivity
    constructor
    · apply nonneg_of_mul_nonneg_right _ hj1
      rw [hr]
      exact mul_nonneg hK hv
    · rw [Nat.cast_succ]
      have h1 : 2*(j+1:ℝ)*D K (j+1) ≤ C j := by
        linarith only [hr,mul_le_mul_of_nonneg_right hk hv,mul_nonneg hj1.le ih.1]
      apply le_of_mul_le_mul_left _ hj1
      linarith only [C_rel j,mul_le_mul_of_nonneg_left h1 (show 0 ≤ (j:ℝ)+1+1 by positivity),
        mul_nonneg hj0 (C_pos j).le]

/-- Quantitative version of T_j > B_j, uniformly for the full range of K. -/
theorem separated {K : ℝ} (hK : 0 ≤ K) (hk : K ≤ 1/2) (j : ℕ) (hj : 2 ≤ j) :
    C j / (2*(j+1:ℝ)) ≤ T K j - B j := by
  obtain ⟨_,h⟩ := D_bounds hK hk j hj
  unfold D at h
  rw [div_le_iff₀ (by positivity)]
  linarith only [h,B_rel j]

theorem normalized_separated {K : ℝ} (hK : 0 ≤ K) (hk : K ≤ 1/2)
    (j : ℕ) (hj : 2 ≤ j) :
    1+1/(2*(2*j+1:ℝ)) ≤ T K j / B j := by
  rw [le_div_iff₀ (B_pos j), add_mul,one_mul,div_mul_eq_mul_div,one_mul,
    ← le_sub_iff_add_le']
  apply le_trans _ (separated hK hk j hj)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [B_rel j]

/-- The two asymptotic equations at the end of Section 4 are incompatible,
even when K varies along the sequence. -/
theorem incompatible {m : ℕ} (hm : 2 ≤ m) (K X : ℕ → ℝ)
    (hK : ∀ᶠ i in atTop, 0 ≤ K i ∧ K i ≤ 1/2)
    (h₁ : Tendsto X atTop (nhds 1))
    (h₂ : Tendsto (fun i => T (K i) m / B m - X i) atTop (nhds 0)) : False := by
  have h : Tendsto (fun i => T (K i) m / B m) atTop (nhds 1) := by
    simpa using h₂.add h₁
  have hp : (0:ℝ) < 1/(2*(2*m+1:ℝ)) := by positivity
  have hu := h.eventually (gt_mem_nhds (show (1:ℝ)<1+1/(2*(2*m+1:ℝ)) by linarith only [hp]))
  obtain ⟨i,hi,hu'⟩ := (hK.and hu).exists
  exact (not_le.mpr hu') (normalized_separated hi.1 hi.2 m hm)

/-- The coefficient of Eʲ in the scaled truncated series. -/
def bin (j : ℕ) : ℤ := (-1:ℤ)^j*((2*j).choose j)

theorem bin_ne_zero (j : ℕ) : bin j ≠ 0 := by
  unfold bin
  have hp : (0:ℤ)<((2*j).choose j) := by
    exact_mod_cast Nat.choose_pos (show j ≤ 2*j by omega)
  exact mul_ne_zero (pow_ne_zero _ (by decide)) hp.ne'

/-- Multiplication by E = H-vw on βv+γw, reduced by v²=b, w²=c. -/
def act (b c H : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (H*p.1-c*p.2,H*p.2-b*p.1)

def coeff (b c H sign : ℤ) : ℕ → ℤ × ℤ
  | 0 => (sign,1)
  | j+1 => act b c H (coeff b c H sign j)

/-- Coefficient evaluation remains valid at either sign of each radical. -/
theorem coeff_eval {b c : ℤ} {v w : ℝ} (hv : v^2=b) (hw : w^2=c)
    (H sign : ℤ) (j : ℕ) :
    (coeff b c H sign j).1*v+(coeff b c H sign j).2*w =
      (w+sign*v)*((H:ℝ)-v*w)^j := by
  induction j with
  | zero => simp [coeff,add_comm]
  | succ j ih =>
    rw [coeff,pow_succ,← mul_assoc,← ih]
    dsimp [act]
    push_cast
    linear_combination ((coeff b c H sign j).2:ℝ)*v*hw +
      ((coeff b c H sign j).1:ℝ)*w*hv

theorem coeff_first {b c : ℤ} {v w : ℝ} (hv : v^2=b) (hw : w^2=c)
    (H sign : ℤ) (j : ℕ) :
    2*v*(coeff b c H sign j).1 =
      (w+sign*v)*((H:ℝ)-v*w)^j - (w-sign*v)*((H:ℝ)+v*w)^j := by
  have hm := coeff_eval (v := -v) (by rw [neg_sq,hv]) hw H sign j
  rw [mul_neg,mul_neg,neg_mul,sub_neg_eq_add,← sub_eq_add_neg] at hm
  linear_combination coeff_eval hv hw H sign j - hm

/-- Substitution of y,z in the coefficient pair gives the starred form. -/
def star (b c H y z sign : ℤ) (j : ℕ) : ℤ :=
  (coeff b c H sign j).1*y+(coeff b c H sign j).2*z

theorem coeff_pair {a b c H : ℤ} (ha : a=b+c-2*H) (j : ℕ) :
    let q := coeff b c H 1 j
    let t := coeff b c H (-1) j
    let q' := coeff b c H 1 (j+1)
    (a*q.1-(c-b)*t.1= -2*q'.1) ∧ (a*q.2-(c-b)*t.2= -2*q'.2) := by
  induction j with
  | zero =>
    simp [coeff,act]
    constructor <;> linarith only [ha]
  | succ j ih =>
    dsimp at ih ⊢
    simp only [coeff,act] at ih ⊢
    constructor
    · linear_combination H*ih.1-c*ih.2
    · linear_combination H*ih.2-b*ih.1

theorem starred_pair {a b c H : ℤ} (ha : a=b+c-2*H) (y z : ℤ) (j : ℕ) :
    a*star b c H y z 1 j-(c-b)*star b c H y z (-1) j =
      -2*star b c H y z 1 (j+1) := by
  obtain ⟨h₁,h₂⟩ := coeff_pair ha j
  unfold star
  linear_combination y*h₁ + z*h₂

/-- The integer 2^j L_j^*. -/
def L (a b c H x y z : ℤ) : ℕ → ℤ
  | 0 => -x+z-y
  | j+1 => 2*a*L a b c H x y z j+bin (j+1)*star b c H y z (-1) (j+1)

/-- The integer 2^(j+1) G_(j+1)^*. -/
def G (a b c H x y z : ℤ) (j : ℕ) : ℤ :=
  2*(c-b)*L a b c H x y z j + bin (j+1)*star b c H y z 1 (j+1)

theorem combination {a b c H : ℤ} (ha : a=b+c-2*H) (x y z : ℤ) (j : ℕ) :
    a*G a b c H x y z j-(c-b)*L a b c H x y z (j+1) =
      -2*bin (j+1)*star b c H y z 1 (j+2) := by
  rw [G,L]
  linear_combination bin (j+1)*starred_pair ha y z (j+1)

theorem both_zero {a b c x y z r : ℤ} (hc : c=a+b+2*r) (j : ℕ)
    (hL : L a b c (b+r) x y z (j+1)=0) (hG : G a b c (b+r) x y z j=0) :
    star b c (b+r) y z 1 (j+2)=0 := by
  have he := combination (show a=b+c-2*(b+r) by omega) x y z j
  rw [hG,hL,mul_zero,mul_zero,sub_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (by decide) (bin_ne_zero _))

end Dn.RegularForms

namespace Dn.RegularForms.Series
open Polynomial
set_option maxHeartbeats 1500000

def e (j : ℕ) : ℝ := (-1/2:ℝ)^j * RegularForms.C j

theorem e_rec (j : ℕ) : (j+1:ℝ)*e (j+1)= -(2*j+1:ℝ)*e j := by
  unfold e
  rw [pow_succ]
  linear_combination (-1/2:ℝ)^j*(-1/2)*C_rel j

def P : ℕ → ℝ[X]
  | 0 => 1
  | j+1 => P j + Polynomial.C (e (j+1))*X^(j+1)

theorem P_zero (j : ℕ) : eval 0 (P j) = 1 := by
  induction j with
  | zero => simp [P]
  | succ j ih => rw [P]; simp [ih]

theorem P_diff (j : ℕ) :
    P j + (1+Polynomial.C 2*X)*derivative (P j) =
      Polynomial.C ((2*j+1:ℝ)*e j)*X^j := by
  induction j with
  | zero => norm_num [P,e,RegularForms.C,Nat.choose]
  | succ j ih =>
    have he : Polynomial.C ((j:ℝ)+1)*Polynomial.C (e (j+1)) =
        -Polynomial.C ((2*j+1:ℝ)*e j) := by
      rw [← map_mul,e_rec,neg_mul,map_neg]
    rw [P,derivative_add,derivative_mul,derivative_C,derivative_X_pow,
      Nat.add_sub_cancel,zero_mul,zero_add,Nat.cast_succ,pow_succ]
    simp only [map_mul,map_add,map_one] at ih he ⊢
    linear_combination ih + X^j*he

def residual (j : ℕ) : ℝ[X] := (1+Polynomial.C 2*X)*(P j)^2-1

theorem residual_diff (j : ℕ) :
    derivative (residual j) =
      X^j * (Polynomial.C (2*(2*j+1:ℝ)*e j)*P j) := by
  unfold residual
  rw [derivative_sub,derivative_one,sub_zero,derivative_mul,derivative_add,
    derivative_one,zero_add,derivative_mul,derivative_C,derivative_X,
    zero_mul,zero_add,mul_one,derivative_pow]
  have h := P_diff j
  norm_num only [map_mul,map_add,map_one,Nat.cast_ofNat,map_ofNat] at h ⊢
  linear_combination 2 * P j * h

/-- The order and leading coefficient of the binomial truncation,
without an appeal to the infinite series. -/
theorem residual_factor (j : ℕ) :
    ∃ Q : ℝ[X], residual j = X^(j+1)*Q ∧ eval 0 Q = -2*e (j+1) := by
  have hd : X^(j+1) ∣ residual j := by
    rw [X_pow_dvd_iff]
    intro i hi
    cases i with
    | zero => rw [coeff_zero_eq_eval_zero]; simp [residual,P_zero]
    | succ i =>
      have hh := congrArg (fun q : ℝ[X] => q.coeff i) (residual_diff j)
      dsimp only at hh
      rw [coeff_derivative,coeff_X_pow_mul',if_neg (by omega)] at hh
      exact (mul_eq_zero.mp hh).resolve_right (by positivity)
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨Q,hQ,?_⟩
  have hh := congrArg (fun q : ℝ[X] => q.coeff j) (residual_diff j)
  dsimp only at hh
  rw [coeff_derivative,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_C_mul,
    coeff_zero_eq_eval_zero,P_zero,hQ,coeff_X_pow_mul',if_pos le_rfl,
    Nat.sub_self,coeff_zero_eq_eval_zero] at hh
  apply mul_right_cancel₀ (show (j:ℝ)+1 ≠ 0 by positivity)
  linarith only [hh,e_rec j]

open Filter

private theorem eval_limit {x : ℕ → ℝ} (hx : Tendsto x atTop (nhds 0)) (Q : ℝ[X]) :
    Tendsto (fun i => eval (x i) Q) atTop (nhds (eval 0 Q)) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial n a => simp only [eval_monomial]; exact tendsto_const_nhds.mul (hx.pow n)

/-- Leading term of the truncation in Section 4. In the application,
x = E/a and y = t/u. Thus the numerator is L_j/(a^j u). -/
theorem leading_limit {x y : ℕ → ℝ} (hx : Tendsto x atTop (nhds 0))
    (hy : Tendsto y atTop (nhds 1))
    (hx' : ∀ᶠ i in atTop, x i ≠ 0)
    (hy' : ∀ᶠ i in atTop, y i ^ 2 = 1+2*x i) (j : ℕ) :
    Tendsto (fun i => (y i*eval (x i) (P j)-1)/(x i)^(j+1))
      atTop (nhds (-e (j+1))) := by
  obtain ⟨Q,hQ,hQ0⟩ := residual_factor j
  have hp := eval_limit hx (P j)
  rw [P_zero] at hp
  have hs : Tendsto (fun i => y i*eval (x i) (P j)+1) atTop (nhds 2) := by
    have hh := (hy.mul hp).add (tendsto_const_nhds (x:=(1:ℝ)))
    norm_num at hh
    exact hh
  have hu := (eval_limit hx Q).div hs (by norm_num)
  rw [hQ0,show -2*e (j+1)/2= -e (j+1) by ring] at hu
  refine hu.congr' ?_
  filter_upwards [hx',hy',hs.eventually_ne (by norm_num : (2:ℝ) ≠ 0)] with i hi hi' hne
  simp only [Pi.div_apply]
  rw [div_eq_div_iff hne (pow_ne_zero _ hi)]
  have he := congrArg (eval (x i)) hQ
  simp only [residual,eval_sub,eval_mul,eval_add,eval_one,eval_pow,eval_C,eval_X] at he
  rw [← hi'] at he
  linarith only [he]

/-- Basic exact identities of the regular triple. -/
theorem regular_data {a b c r n v w : ℝ}
    (hr : r^2=a*b+n) (hc : c=a+b+2*r) (hv : v^2=b) (hw : w^2=c) :
    (b+r-v*w)*(b+r+v*w)=n ∧
    (w-v)^2=a+2*(b+r-v*w) ∧ (w-v)*(w+v)=c-b := by
  refine ⟨?_,?_,?_⟩
  · rw [mul_comm (_-_),← sq_sub_sq,mul_pow,hv,hw,hc]
    linarith only [hr]
  · linarith only [hv,hw,hc]
  · linarith only [hw,hv]

theorem root_error {a c u w x z d n : ℝ}
    (hu : u^2=a) (hw : w^2=c) (hx : x^2=a*d+n) (hz : z^2=c*d+n)
    (hc : 0 < c) (hden : c*x+u*w*z ≠ 0) :
    x-z/w*u=n*(c-a)/(c*x+u*w*z) := by
  have hw' : w ≠ 0 := by intro h; rw [h] at hw; linarith only [hw,hc]
  rw [eq_div_iff hden]
  field_simp
  apply mul_left_cancel₀ hc.ne'
  rw [← hw] at *
  rw [← hu] at *
  linear_combination w^5*hx-u^2*w^3*hz

end Dn.RegularForms.Series

namespace Dn.RegularForms.Series
open Polynomial Filter

/-- The unstarred truncated form, expressed without any divisions. -/
def trunc (a t u E : ℝ) : ℕ → ℝ
  | 0 => t-u
  | j+1 => a*trunc a t u E j + e (j+1)*t*E^(j+1)

theorem trunc_eval {a t u E : ℝ} (ha : a ≠ 0) (j : ℕ) :
    trunc a t u E j = a^j*(t*eval (E/a) (P j)-u) := by
  induction j with
  | zero => simp [trunc,P]
  | succ j ih =>
    rw [trunc,ih,P,eval_add,eval_mul,eval_C,eval_pow,eval_X,div_pow]
    field_simp
    ring

theorem trunc_limit (a t u E : ℕ → ℝ) (ha : ∀ᶠ i in atTop, a i ≠ 0)
    (hu : ∀ᶠ i in atTop, u i ≠ 0) (he : ∀ᶠ i in atTop, E i ≠ 0)
    (hs : ∀ᶠ i in atTop, u i ^ 2 = a i ∧ t i ^ 2 = a i + 2*E i)
    (hx : Tendsto (fun i => E i / a i) atTop (nhds 0))
    (hy : Tendsto (fun i => t i / u i) atTop (nhds 1))
    (j : ℕ) :
    Tendsto (fun i => a i*trunc (a i) (t i) (u i) (E i) j / (u i*E i^(j+1)))
      atTop (nhds (-e (j+1))) := by
  have hx' : ∀ᶠ i in atTop, E i / a i ≠ 0 := by
    filter_upwards [he,ha] with i hE hA using div_ne_zero hE hA
  have hy' : ∀ᶠ i in atTop, (t i / u i)^2=1+2*(E i/a i) := by
    filter_upwards [hs,ha] with i h hA
    rw [div_pow,h.1,h.2]
    field_simp
  refine (leading_limit hx hy hx' hy' j).congr' ?_
  filter_upwards [ha,hu,he] with i hA hU hE
  rw [trunc_eval hA,div_pow]
  field_simp
  ring

/-- The constant in the leading term after rewriting in powers of vw. -/
theorem leading_constant (j : ℕ) :
    -e (j+1) / 2^(j+1) = (-1:ℝ)^j * B j / (2*4^j) := by
  have h : RegularForms.C (j+1)=2*B j := by
    apply mul_right_cancel₀ (show (j:ℝ)+1≠0 by positivity)
    linarith only [B_rel j,C_rel j]
  unfold e
  rw [h,div_pow,show (4:ℝ)=2^2 by norm_num,← pow_mul,show 2*j=j*2 by omega, pow_mul,
    pow_succ (-1:ℝ),pow_succ (2:ℝ)]
  field_simp
  ring

end Dn.RegularForms.Series
end
end

/-! Source module Dn.FiberBase -/
section
/-! Half-integral binomial coefficients for simultaneous approximation. -/

noncomputable section
namespace Dn.Fiber

def half (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | r+1 => ((k:ℝ)+1/2-r)/(r+1)*half k r

theorem half_zero (k : ℕ) : half k 0 = 1 := rfl

theorem half_succ (k r : ℕ) :
    half k (r+1) = ((k:ℝ)+1/2-r)/(r+1)*half k r := rfl

theorem half_step (k r : ℕ) : half (k+1) (r+1) = half k (r+1) + half k r := by
  induction r with
  | zero =>
    rw [half_succ,half_succ,half_zero,half_zero,Nat.cast_succ,Nat.cast_zero]
    ring
  | succ r ih =>
    rw [half_succ (k+1),ih,half_succ k (r+1),half_succ k r]
    push_cast
    field_simp
    ring

open Dn.RegularForms

private theorem half_central (r : ℕ) :
    (2*r-1:ℝ)*(4:ℝ)^r*half 0 r = (-1:ℝ)^(r+1)*C r := by
  induction r with
  | zero => norm_num [half_zero,C]
  | succ r ih =>
    rw [half_succ,Nat.cast_succ,Nat.cast_zero,pow_succ (4:ℝ),pow_succ (-1:ℝ) (r+1)]
    field_simp
    linear_combination -(4*(2*r+1))*ih + 2*(-1:ℝ)^(r+1)*C_rel r

private theorem half_start (r : ℕ) :
    (4:ℝ)^(r+1)*half 0 (r+1) = (-1:ℝ)^r*(4*C r-C (r+1)) := by
  rw [half_succ,Nat.cast_zero,pow_succ]
  have h := half_central r
  rw [pow_succ] at h
  field_simp
  linear_combination -4*h + 2*(-1:ℝ)^r*C_rel r

theorem half_int (k r : ℕ) : ∃ z : ℤ, (4:ℝ)^r * half k r = z := by
  induction k generalizing r with
  | zero =>
    cases r with
    | zero => exact ⟨1,by simp [half_zero]⟩
    | succ r =>
      refine ⟨(-1:ℤ)^r*(4*((2*r).choose r:ℤ)-((2*(r+1)).choose (r+1):ℤ)),?_⟩
      rw [half_start]
      unfold C
      push_cast
      ring
  | succ k ih =>
    cases r with
    | zero => exact ⟨1,by simp [half_zero]⟩
    | succ r =>
      obtain ⟨x,hx⟩ := ih (r+1)
      obtain ⟨y,hy⟩ := ih r
      refine ⟨x+4*y,?_⟩
      rw [half_step, mul_add,hx,pow_succ,mul_right_comm,mul_comm _ (4:ℝ),hy]
      push_cast
      ring

theorem half_bound (k r : ℕ) : |half k r| ≤ (2:ℝ)^k := by
  induction k generalizing r with
  | zero =>
    induction r with
    | zero => simp [half_zero]
    | succ r ih =>
      rw [half_succ,Nat.cast_zero,abs_mul,abs_div,abs_of_pos (show 0<(r:ℝ)+1 by positivity)]
      have ht : |0+1/2-(r:ℝ)| ≤ r+1 := by
        rw [abs_le]
        constructor <;> linarith only [Nat.cast_nonneg (α:=ℝ) r]
      have hd := (div_le_one (show 0<(r:ℝ)+1 by positivity)).mpr ht
      exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans ih
  | succ k ih =>
    cases r with
    | zero => rw [half_zero,abs_one]; exact one_le_pow₀ (by norm_num)
    | succ r =>
      rw [half_step,pow_succ]
      exact (abs_add_le _ _).trans (by linarith only [ih r,ih (r+1)])

theorem half_sign {r : ℕ} (hr : 0 < r) : 0 ≤ (-1:ℝ)^(r+1) * half 0 r := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < (2*r-1:ℝ)*(4:ℝ)^r by
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    exact mul_pos (by linarith) (by positivity))
  rw [mul_left_comm,half_central]
  have hz := mul_nonneg (C_pos r).le (sq_nonneg ((-1:ℝ)^(r+1)))
  linarith only [hz]

end Dn.Fiber
end
end

/-! Source module Dn.FiberGrid -/
section
/-! Three-node divided differences for the fixed-triple problem.
An entry at (a,b,c) has a+b+c nodes counted with multiplicity.
The grid with arbitrary values A,B,C is linear in those values. -/
noncomputable section
namespace Dn.Fiber

abbrev Grid := ℕ → ℕ → ℕ → ℝ

structure Nodes where
  x : ℝ
  y : ℝ
  z : ℝ
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

def jet (k : ℕ) (u A : ℝ) (r : ℕ) : ℝ := half k r * u^k * A / u^r

structure Table (t : Nodes) (k : ℕ) (A B C : ℝ) (f : Grid) : Prop where
  zero : f 0 0 0 = 0
  x : ∀ a, f (a+1) 0 0 = jet k t.x A a
  y : ∀ b, f 0 (b+1) 0 = jet k t.y B b
  z : ∀ c, f 0 0 (c+1) = jet k t.z C c
  xy : ∀ a b c, (t.x-t.y)*f (a+1) (b+1) c = f (a+1) b c - f a (b+1) c
  xz : ∀ a b c, (t.x-t.z)*f (a+1) b (c+1) = f (a+1) b c - f a b (c+1)
  yz : ∀ a b c, (t.y-t.z)*f a (b+1) (c+1) = f a (b+1) c - f a b (c+1)

end Dn.Fiber
end
end

/-! Source module Dn.FiberStatement -/
section
/-! The simultaneous approximation statement used in the fixed-triple theorem. -/
noncomputable section
namespace Dn.Fiber

def Approx := ∀ (t : Nodes) (T : ℝ),
    (∃ z : ℤ, t.x = z) → (∃ z : ℤ, t.y = z) → (∃ z : ℤ, t.z = z) →
    1 ≤ T → t.x ∈ Set.Icc T (4*T) → t.y ∈ Set.Icc T (4*T) → t.z ∈ Set.Icc T (4*T) →
    (10000*(4*(t.x-t.y)*(t.x-t.z)*(t.y-t.z))^4)^20 ≤ T →
    ∃ R₀ : ℝ, ∀ R A B C : ℝ, R₀ ≤ R → 0 < R →
    (∃ z : ℤ, A = z) → (∃ z : ℤ, B = z) → (∃ z : ℤ, C = z) →
    |A-R*Real.sqrt t.x| ≤ T^2/R → |B-R*Real.sqrt t.y| ≤ T^2/R →
    |C-R*Real.sqrt t.z| ≤ T^2/R → A = 0

end Dn.Fiber
end
end

/-! Source module Dn.FiberHeight -/
section
/-! The denominator and size of divided differences on the three-node grid.
We induct on the number of nodes, counting multiplicity. -/

noncomputable section
namespace Dn.Fiber
set_option maxHeartbeats 1500000

variable {t : Nodes} {k : ℕ} {A B C : ℝ} {f : Grid}

private theorem propagate (h : Table t k A B C f) (P : ℕ → ℝ → Prop)
    (p0 : P 0 0)
    (px : ∀ r ≤ k, P (r+1) (jet k t.x A r))
    (py : ∀ r ≤ k, P (r+1) (jet k t.y B r))
    (pz : ∀ r ≤ k, P (r+1) (jet k t.z C r))
    (ps : ∀ {n : ℕ} {d x y z : ℝ},
      (d = t.x-t.y ∨ d = t.x-t.z ∨ d = t.y-t.z) →
      d*x=y-z → P n y → P n z → P (n+1) x) :
    ∀ n a b c : ℕ, a+b+c=n → a ≤ k+1 → b ≤ k+1 → c ≤ k+1 → P n (f a b c) := by
  intro n
  induction n with
  | zero =>
    intro a b c he _ _ _
    rw [show a=0 by omega,show b=0 by omega,show c=0 by omega,h.zero]
    exact p0
  | succ n ih =>
    intro a b c he ha hb hc
    match a,b,c with
    | 0,0,0 => omega
    | a+1,0,0 => rw [h.x,show n=a by omega]; exact px a (by omega)
    | 0,b+1,0 => rw [h.y,show n=b by omega]; exact py b (by omega)
    | 0,0,c+1 => rw [h.z,show n=c by omega]; exact pz c (by omega)
    | a+1,b+1,c =>
      exact ps (Or.inl rfl) (h.xy a b c)
        (ih _ _ _ (by omega) ha (by omega) hc) (ih _ _ _ (by omega) (by omega) hb hc)
    | a+1,0,c+1 =>
      exact ps (Or.inr (Or.inl rfl)) (h.xz a 0 c)
        (ih _ _ _ (by omega) ha hb (by omega)) (ih _ _ _ (by omega) (by omega) hb hc)
    | 0,b+1,c+1 =>
      exact ps (Or.inr (Or.inr rfl)) (h.yz 0 b c)
        (ih _ _ _ (by omega) ha hb (by omega)) (ih _ _ _ (by omega) ha (by omega) hc)

private abbrev Integral (x : ℝ) := ∃ i : ℤ, x = i

namespace Integral

variable {x y : ℝ}

private theorem mul (hx : Integral x) (hy : Integral y) : Integral (x*y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨i*j,by push_cast; rfl⟩

private theorem sub (hx : Integral x) (hy : Integral y) : Integral (x-y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨i-j,by push_cast; rfl⟩

private theorem pow (hx : Integral x) (m : ℕ) : Integral (x^m) := by
  obtain ⟨i,rfl⟩ := hx
  exact ⟨i^m,by push_cast; rfl⟩

private theorem mag (hx : Integral x) (h : x ≠ 0) : 1 ≤ |x| := by
  obtain ⟨i,rfl⟩ := hx
  exact_mod_cast Int.one_le_abs (show i ≠ 0 by exact_mod_cast h)

private theorem extend (hx : Integral x) {n m : ℕ} (hm : n ≤ m)
    (h : Integral (x^n*y)) : Integral (x^m*y) := by
  rw [← Nat.sub_add_cancel hm,pow_add,mul_assoc]
  exact mul (pow hx _) h

end Integral

private theorem jet_int {x A p : ℝ} (hx : Integral x) (hA : Integral A)
    (hp : Integral p) (h0 : 0 < x) {r : ℕ} (hr : r ≤ k) :
    Integral ((4*p)^(r+1)*jet k x A r) := by
  have h4 : Integral 4 := ⟨4,by norm_num⟩
  have hjet : jet k x A r = half k r * x^(k-r) * A := by
    unfold jet
    rw [div_eq_iff (by positivity : x^r ≠ 0)]
    calc
      _ = half k r * (x^(k-r)*x^r) * A := by rw [← pow_add,Nat.sub_add_cancel hr]
      _ = _ := by ring
  rw [hjet, show (4*p)^(r+1)*(half k r*x^(k-r)*A) =
    (4*p)*p^r*(4^r*half k r)*x^(k-r)*A by rw [pow_succ,mul_pow]; ring]
  exact Integral.mul (Integral.mul (Integral.mul
    (Integral.mul (Integral.mul h4 hp) (Integral.pow hp r)) (half_int k r))
    (Integral.pow hx _)) hA

/-- A common power of the discriminant factors clears all entries needed
for the three-point approximants. -/
theorem Table.integral (h : Table t k A B C f)
    (tx : ∃ z:ℤ, t.x = z) (ty : ∃ z:ℤ, t.y = z) (tz : ∃ z:ℤ, t.z = z)
    (ta : ∃ z:ℤ, A = z) (tb : ∃ z:ℤ, B = z) (tc : ∃ z:ℤ, C = z)
    {a b c : ℕ} (ha : a ≤ k+1) (hb : b ≤ k+1) (hc : c ≤ k+1) :
    ∃ z:ℤ, (4*(t.x-t.y)*(t.x-t.z)*(t.y-t.z))^(4*(k+1)) * f a b c = z := by
  let p := (t.x-t.y)*(t.x-t.z)*(t.y-t.z)
  let D := 4*p
  have h4 : Integral 4 := ⟨4,by norm_num⟩
  have hxy := Integral.sub tx ty
  have hxz := Integral.sub tx tz
  have hyz := Integral.sub ty tz
  have hp : Integral p := Integral.mul (Integral.mul hxy hxz) hyz
  have hD : Integral D := Integral.mul h4 hp
  have hp0 : Integral (D^0*0) := ⟨0,by simp⟩
  have step {n : ℕ} {d x y z : ℝ} (hd : d = t.x-t.y ∨ d = t.x-t.z ∨ d = t.y-t.z)
      (he : d*x=y-z) (hy : Integral (D^n*y)) (hz : Integral (D^n*z)) :
      Integral (D^(n+1)*x) := by
    obtain ⟨w,hw,hwd⟩ : ∃ w : ℝ, Integral w ∧ D=w*d := by
      rcases hd with h1|h2|h3
      · exact ⟨_,Integral.mul (Integral.mul h4 hxz) hyz,by unfold D p; rw [h1]; ring⟩
      · exact ⟨_,Integral.mul (Integral.mul h4 hxy) hyz,by unfold D p; rw [h2]; ring⟩
      · exact ⟨_,Integral.mul (Integral.mul h4 hxy) hxz,by unfold D p; rw [h3]; ring⟩
    rw [pow_succ, show D^n*D*x = w*(D^n*y-D^n*z) by
      rw [← mul_sub,← he,hwd]; ring]
    exact Integral.mul hw (Integral.sub hy hz)
  rw [show 4*(t.x-t.y)*(t.x-t.z)*(t.y-t.z)=D by unfold D p; ring]
  apply Integral.extend hD (show a+b+c ≤ 4*(k+1) by omega)
  exact propagate h (fun n x => Integral (D^n*x)) hp0
    (fun _ hr => jet_int tx ta hp t.hx hr)
    (fun _ hr => jet_int ty tb hp t.hy hr)
    (fun _ hr => jet_int tz tc hp t.hz hr) step _ _ _ _ rfl ha hb hc

private theorem jet_bound {x A U R : ℝ} (hx : Integral x) (h0 : 0 < x)
    (hu : x ≤ U) (ha : |A| ≤ R) (k r : ℕ) :
    |jet k x A r| ≤ 2^(k+(r+1))*U^k*R := by
  have h1 := Integral.mag hx h0.ne'
  rw [abs_of_pos h0] at h1
  unfold jet
  rw [abs_div,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos h0]
  have hR := (abs_nonneg _).trans ha
  have hU := h0.trans_le hu
  apply le_trans (div_le_self (by positivity) (one_le_pow₀ h1))
  apply mul_le_mul _ ha (abs_nonneg _) (by positivity)
  exact mul_le_mul ((half_bound k r).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    (pow_le_pow_left₀ h0.le hu _) (by positivity) (by positivity)

/-- Each mixed difference costs at most a factor two by integer spacing.
The bound also applies to non-integral prescribed values A, B and C. -/
theorem Table.bound (h : Table t k A B C f)
    (tx : ∃ z:ℤ, t.x = z) (ty : ∃ z:ℤ, t.y = z) (tz : ∃ z:ℤ, t.z = z)
    {U R : ℝ} (ux : t.x ≤ U) (uy : t.y ≤ U) (uz : t.z ≤ U)
    (ua : |A| ≤ R) (ub : |B| ≤ R) (uc : |C| ≤ R)
    {a b c : ℕ} (ha : a ≤ k+1) (hb : b ≤ k+1) (hc : c ≤ k+1) :
    |f a b c| ≤ 2^(4*(k+1))*U^k*R := by
  have hR := (abs_nonneg _).trans ua
  have hU := t.hx.trans_le ux
  have step {n : ℕ} {d x y z : ℝ} (hd : d = t.x-t.y ∨ d = t.x-t.z ∨ d = t.y-t.z)
      (he : d*x=y-z) (hy : |y| ≤ 2^(k+n)*U^k*R) (hz : |z| ≤ 2^(k+n)*U^k*R) :
      |x| ≤ 2^(k+(n+1))*U^k*R := by
    have hg : 1 ≤ |d| := by
      rcases hd with h1|h2|h3
      · rw [h1]; exact Integral.mag (Integral.sub tx ty) (sub_ne_zero.mpr t.xy)
      · rw [h2]; exact Integral.mag (Integral.sub tx tz) (sub_ne_zero.mpr t.xz)
      · rw [h3]; exact Integral.mag (Integral.sub ty tz) (sub_ne_zero.mpr t.yz)
    have hs := le_mul_of_one_le_left (abs_nonneg x) hg
    rw [← abs_mul,he] at hs
    rw [← Nat.add_assoc,pow_succ]
    linarith only [hs.trans (abs_sub y z),hy,hz]
  have main := propagate h (fun n x => |x| ≤ 2^(k+n)*U^k*R)
    (by dsimp only; rw [abs_zero]; positivity)
    (fun r _ => jet_bound tx t.hx ux ua k r)
    (fun r _ => jet_bound ty t.hy uy ub k r)
    (fun r _ => jet_bound tz t.hz uz uc k r)
    step _ _ _ _ rfl ha hb hc
  exact main.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)) hR)

end Dn.Fiber
end
end

/-! Source module Dn.FiberScale -/
section
/-! Selection of the approximant order. A geometric scale of ratio
128WT leaves a factor of at least two at each step in both estimates. -/

namespace Dn.Fiber
set_option maxHeartbeats 1500000

theorem scale_choice {T W : ℝ} (hw : 1 ≤ W) (ht : (10000*W)^20 ≤ T) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∃ k : ℕ,
      W^(k+1) * (R * (5^(k+1)*T/T^(2*k)) + 2^(4*(k+1))*(4*T)^k * (T^2/R)) < 1 := by
  let A := 128*W*T
  have hw0 : 0 < W := by linarith
  have ht1 : 1 ≤ T := (one_le_pow₀ (by linarith : 1 ≤ 10000*W)).trans ht
  have ht0 : 0 < T := by linarith
  have ha : 1 < A := by
    unfold A
    linarith only [mul_le_mul hw ht1 (by norm_num) hw0.le]
  have ha0 : 0 < A := by linarith
  have hsmall : 2*W*5*A ≤ T^2 := by
    have hu := (pow_le_pow_right₀ (by linarith : 1 ≤ 10000*W)
      (by decide : (2:ℕ) ≤ 20)).trans ht
    have h' : 1280*W^2 ≤ T := by linarith only [hu,sq_nonneg W]
    unfold A
    linarith only [mul_le_mul_of_nonneg_right h' ht0.le]
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (5*W*T*A+16*W*T^2) (by norm_num : (1:ℝ)<2)
  refine ⟨A^m,?_⟩
  intro R hR
  have hr1 := (one_le_pow₀ ha.le).trans hR
  have hr0 : 0 < R := by linarith
  obtain ⟨k,hl,hu⟩ := exists_nat_pow_near hr1 ha
  have hmk : m ≤ k := by
    by_contra! h
    exact hu.not_le ((pow_le_pow_right₀ ha.le (show k+1 ≤ m by omega)).trans hR)
  have hc : 5*W*T*A+16*W*T^2 < 2^k :=
    hm.trans_le (pow_le_pow_right₀ (by norm_num) hmk)
  have h1 : 2^k * (W^(k+1) * (R * (5^(k+1)*T/T^(2*k)))) ≤ 5*W*T*A := by
    calc
      _ ≤ 2^k * (W^(k+1) * (A^(k+1) * (5^(k+1)*T/T^(2*k)))) := by gcongr
      _ = 5*W*T*A * ((2*W*5*A)^k/(T^2)^k) := by
        rw [pow_mul]
        simp only [pow_succ,mul_pow]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hsmall k))
  have h2 : 2^k * (W^(k+1) * (2^(4*(k+1))*(4*T)^k * (T^2/R))) ≤ 16*W*T^2 := by
    calc
      _ = 16*W*T^2 * (A^k/R) := by
        unfold A
        rw [pow_mul]
        norm_num
        rw [show (128:ℝ)=2*4*16 by norm_num]
        simp only [pow_succ,mul_pow]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hr0).mpr hl)
  refine ⟨k,?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℝ)^k by positivity)
  rw [mul_one,mul_add (W^(k+1)),mul_add]
  exact (add_le_add h1 h2).trans_lt hc

end Dn.Fiber
end

/-! Source module Dn.FiberSmallCoeff -/
section
/-!
Sharp majorant for the square-root divided differences. The convolution of
the half-binomial coefficients has just two nonzero entries. The shifted
alternating sequence therefore satisfies a Catalan recurrence.
-/
noncomputable section
namespace Dn.Fiber.Small
open Finset
set_option maxHeartbeats 600000

theorem split_sum (n : ℕ) (f g : ℕ → ℝ) (hf : f 0 = 0) (hg : g (n+1) = 0) :
    ∑ j ∈ range (n+2), (f j + g j) = ∑ j ∈ range (n+1), (f (j+1) + g j) := by
  rw [sum_add_distrib,sum_range_succ' f,sum_range_succ g,hf,hg,add_zero,add_zero,sum_add_distrib]

theorem split_ends (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (n+2), f j =
      (∑ j ∈ range n, f (j+1)) + f 0 + f (n+1) := by
  rw [sum_range_succ,sum_range_succ']

def squareCoef (n : ℕ) : ℝ := ∑ j ∈ range (n+1), half 0 j * half 0 (n-j)

theorem squareCoef_rec (n : ℕ) :
    (n+1:ℝ)*squareCoef (n+1) = (1-(n:ℝ))*squareCoef n := by
  let f := fun j : ℕ => (j:ℝ)*half 0 j * half 0 (n+1-j)
  let g := fun j : ℕ => ((n+1-j:ℕ):ℝ)*half 0 j * half 0 (n+1-j)
  calc
    _ = ∑ j ∈ range (n+2), (f j + g j) := by
      rw [squareCoef,mul_sum]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ n+1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      unfold f g
      rw [Nat.cast_sub hj',Nat.cast_succ]
      ring
    _ = ∑ j ∈ range (n+1), (f (j+1) + g j) :=
      split_sum n f g (by simp [f]) (by simp [g])
    _ = _ := by
      rw [squareCoef,mul_sum]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      unfold f g
      rw [Nat.add_sub_add_right,show n+1-j=n-j+1 by omega,half_succ 0 j,half_succ 0 (n-j)]
      push_cast
      have hn : (0:ℝ) < ((n-j:ℕ):ℝ)+1 := by positivity
      rw [Nat.cast_sub hj'] at hn
      field_simp
      ring

theorem squareCoef_one : squareCoef 1 = 1 := by
  norm_num [squareCoef,sum_range_succ,half]

theorem squareCoef_zero (n : ℕ) : squareCoef (n+2) = 0 := by
  induction n with
  | zero =>
    have h := squareCoef_rec 1
    norm_num at h
    linarith
  | succ n ih =>
    have h := squareCoef_rec (n+2)
    rw [ih,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)

def major (n : ℕ) := (-1:ℝ)^n * half 0 (n+1)

theorem major_zero : major 0 = 1/2 := by norm_num [major,half]

theorem major_succ (n : ℕ) : major (n+1) = ((n:ℝ)+1/2)/(n+2)*major n := by
  unfold major
  rw [pow_succ,half_succ 0 (n+1)]
  push_cast
  ring_nf

theorem major_bounds (n : ℕ) : 0 ≤ major n ∧ major n ≤ 1 := by
  induction n with
  | zero => rw [major_zero]; norm_num
  | succ n ih =>
    rw [major_succ]
    have h : ((n:ℝ)+1/2)/(n+2) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact ⟨mul_nonneg (by positivity) ih.1,(mul_le_of_le_one_left ih.1 h).trans ih.2⟩

theorem major_rec (n : ℕ) :
    ∑ j ∈ range (n+1), major j * major (n-j) = 2*major (n+1) := by
  have h := squareCoef_zero n
  rw [squareCoef,split_ends (n+1),Nat.sub_zero,Nat.sub_self,half_zero,one_mul,mul_one] at h
  calc
    _ = (-1:ℝ)^n * ∑ j ∈ range (n+1), half 0 (j+1) * half 0 (n+2-(j+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      unfold major
      rw [mul_mul_mul_comm,←pow_add,Nat.add_sub_of_le hj',show n+2-(j+1)=n-j+1 by omega]
    _ = _ := by
      rw [major,pow_succ]
      linear_combination (-1:ℝ)^n * h

end Dn.Fiber.Small
end
end

/-! Source module Dn.FiberSmallProduct -/
section
/-!
Leibniz rule on contiguous node intervals. Here F i r is the divided
difference for r+1 nodes, starting at index i. Equal endpoints denote
an interval of identical nodes. Squaring the interpolated square-root
function gives the identity, whose orders above one all vanish.
-/
noncomputable section
namespace Dn.Fiber.Small
open Finset
set_option maxHeartbeats 600000

structure Row where
  x : ℕ → ℝ
  F : ℕ → ℕ → ℝ
  pos : ∀ i, 0 < x i
  same : ∀ i r, x i = x (i+r) → ∀ u v, i ≤ u → u+v ≤ i+r →
    F u v = jet 0 (x i) (Real.sqrt (x i)) v
  step : ∀ i r, (x i - x (i+(r+1))) * F i (r+1) = F i r - F (i+1) r

namespace Row
variable (s : Row)

def G (i r : ℕ) := ∑ j ∈ range (r+1), s.F i j * s.F (i+j) (r-j)

theorem first (i : ℕ) : s.F i 0 = Real.sqrt (s.x i) := by
  rw [s.same i 0 rfl i 0 le_rfl le_rfl]
  simp [jet,half]

theorem G_same (i r : ℕ) (h : s.x i = s.x (i+r)) :
    s.G i r = s.x i / (s.x i)^r * squareCoef r := by
  rw [G,squareCoef,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [s.same i r h i j le_rfl (by omega),s.same i r h (i+j) (r-j) (by omega) (by omega)]
  unfold jet
  rw [pow_zero,mul_one,mul_one,div_mul_div_comm,←pow_add,Nat.add_sub_of_le hj',
      mul_mul_mul_comm (half 0 j),←sq,Real.sq_sqrt (s.pos i).le]
  ring

theorem G_step (i r : ℕ) :
    (s.x i - s.x (i+(r+1))) * s.G i (r+1) = s.G i r - s.G (i+1) r := by
  let f := fun j : ℕ => (s.x i - s.x (i+j)) * s.F i j * s.F (i+j) (r+1-j)
  let g := fun j : ℕ => s.F i j * ((s.x (i+j) - s.x (i+(r+1))) * s.F (i+j) (r+1-j))
  calc
    _ = ∑ j ∈ range (r+2), (f j + g j) := by
      rw [G,mul_sum]
      apply sum_congr rfl
      intro j _
      unfold f g
      ring
    _ = ∑ j ∈ range (r+1), (f (j+1) + g j) :=
      split_sum r f g (by simp [f]) (by simp [g])
    _ = _ := by
      rw [G,G,←sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hd : (s.x (i+j) - s.x (i+(r+1))) * s.F (i+j) (r+1-j) =
          s.F (i+j) (r-j) - s.F (i+j+1) (r-j) := by
        have h := s.step (i+j) (r-j)
        rw [show i+j+(r-j+1) = i+(r+1) by omega,show r-j+1 = r+1-j by omega] at h
        exact h
      unfold f g
      rw [s.step,hd,Nat.add_sub_add_right,←Nat.add_assoc,show i+1+j = i+j+1 by omega]
      ring

theorem G_zero (i : ℕ) : s.G i 0 = s.x i := by
  simp [s.G_same i 0 rfl,squareCoef,half]

theorem G_one (i : ℕ) : s.G i 1 = 1 := by
  by_cases h : s.x i = s.x (i+1)
  · rw [s.G_same i 1 h,squareCoef_one,pow_one,div_self (s.pos i).ne',mul_one]
  · apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    rw [s.G_step,s.G_zero,s.G_zero,mul_one]

theorem G_vanish (i r : ℕ) : s.G i (r+2) = 0 := by
  induction r generalizing i with
  | zero =>
    by_cases h : s.x i = s.x (i+(0+2))
    · rw [s.G_same i _ h,squareCoef_zero,mul_zero]
    · apply mul_left_cancel₀ (sub_ne_zero.mpr h)
      rw [s.G_step,s.G_one,s.G_one,sub_self,mul_zero]
  | succ r ih =>
    by_cases h : s.x i = s.x (i+(r+1+2))
    · rw [s.G_same i _ h,squareCoef_zero,mul_zero]
    · apply mul_left_cancel₀ (sub_ne_zero.mpr h)
      rw [s.G_step,ih,ih,sub_self,mul_zero]

theorem F_one (i : ℕ) :
    (Real.sqrt (s.x i)+Real.sqrt (s.x (i+1))) * s.F i 1 = 1 := by
  have h := s.G_one i
  simp only [G,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,s.first,
    Nat.add_zero] at h
  linarith only [h]

theorem F_rec (i r : ℕ) :
    (Real.sqrt (s.x i)+Real.sqrt (s.x (i+(r+2)))) * s.F i (r+2) =
      -(∑ j ∈ range (r+1), s.F i (j+1) * s.F (i+(j+1)) (r-j+1)) := by
  have h := s.G_vanish i r
  rw [G,split_ends (r+1),s.first,Nat.add_zero,Nat.sub_zero,Nat.sub_self,s.first] at h
  have he : (∑ j ∈ range (r+1), s.F i (j+1) * s.F (i+(j+1)) (r+2-(j+1))) =
      ∑ j ∈ range (r+1), s.F i (j+1) * s.F (i+(j+1)) (r-j+1) := by
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [show r+2-(j+1) = r-j+1 by omega]
  rw [he,Nat.add_zero i] at h
  linarith only [h]

end Row
end Dn.Fiber.Small
end
end

/-! Source module Dn.FiberSmallBound -/
section
/-! Uniform divided-difference estimate by comparison with the repeated-node row. -/
noncomputable section
namespace Dn.Fiber.Small.Row
open Finset
set_option maxHeartbeats 600000
variable (s : Row) {T : ℝ}

def mass (T : ℝ) (i n : ℕ) := |s.F i (n+1)| * Real.sqrt T * T^n

theorem mass_nn (hT : 0 ≤ T) (i n : ℕ) : 0 ≤ s.mass T i n := by
  unfold mass
  positivity

theorem abs_pivot (hx : ∀ i, T ≤ s.x i) (i j : ℕ) :
    2*Real.sqrt T ≤ |Real.sqrt (s.x i) + Real.sqrt (s.x j)| := by
  rw [two_mul]
  exact (add_le_add (Real.sqrt_le_sqrt (hx i)) (Real.sqrt_le_sqrt (hx j))).trans (le_abs_self _)

theorem mass_zero (hx : ∀ i, T ≤ s.x i) (i : ℕ) : s.mass T i 0 ≤ major 0 := by
  have h := mul_le_mul_of_nonneg_right (s.abs_pivot hx i (i+1)) (abs_nonneg (s.F i 1))
  rw [←abs_mul,s.F_one,abs_one] at h
  rw [mass,major_zero,pow_zero]
  linarith only [h]

theorem mass_step (hT : 0 ≤ T) (hx : ∀ i, T ≤ s.x i) (i n : ℕ) :
    2 * s.mass T i (n+1) ≤
      ∑ j ∈ range (n+1), s.mass T i j * s.mass T (i+(j+1)) (n-j) := by
  calc
    _ = 2*Real.sqrt T * |s.F i (n+2)| * T^(n+1) := by rw [mass]; ring
    _ ≤ |Real.sqrt (s.x i) + Real.sqrt (s.x (i+(n+2)))| * |s.F i (n+2)| * T^(n+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (s.abs_pivot hx _ _)
        (abs_nonneg _)) (by positivity)
    _ ≤ (∑ j ∈ range (n+1), |s.F i (j+1) * s.F (i+(j+1)) (n-j+1)|) * T^(n+1) := by
      rw [←abs_mul,s.F_rec,abs_neg]
      exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      unfold mass
      rw [abs_mul,mul_mul_mul_comm _ (T^j),←pow_add,Nat.add_sub_of_le hj',
        mul_mul_mul_comm _ (Real.sqrt T),← sq,Real.sq_sqrt hT,pow_succ]
      ring

theorem mass_le (hT : 0 ≤ T) (hx : ∀ i, T ≤ s.x i) (i n : ℕ) : s.mass T i n ≤ major n := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    cases n with
    | zero => exact s.mass_zero hx i
    | succ n =>
      apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
      refine (s.mass_step hT hx i n).trans ?_
      rw [←major_rec]
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      exact mul_le_mul (ih j hj' i) (ih (n-j) (by omega) _) (s.mass_nn hT _ _) (major_bounds j).1

theorem small (hT : 1 ≤ T) (hx : ∀ i, s.x i ∈ Set.Icc T (4*T)) (i n : ℕ) :
    |s.F i n| ≤ 2*T/T^n := by
  have ht := zero_lt_one.trans_le hT
  rw [le_div_iff₀ (by positivity)]
  cases n with
  | zero =>
    rw [s.first,abs_of_nonneg (Real.sqrt_nonneg _),pow_zero,mul_one]
    have h := (hx i).2
    nlinarith only [Real.sq_sqrt (s.pos i).le,h,hT,sq_nonneg (T-1)]
  | succ n =>
    have h := (s.mass_le ht.le (fun i => (hx i).1) i n).trans (major_bounds n).2
    have hs : (1:ℝ) ≤ Real.sqrt T := (Real.le_sqrt zero_le_one ht.le).2 (by simpa using hT)
    have h' := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg (s.F i (n+1))) hs)
      (show 0 ≤ T^n by positivity)
    rw [pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((h'.trans h).trans (by norm_num)) ht.le

end Dn.Fiber.Small.Row
end
end

/-! Source module Dn.FiberSmallRow -/
section
/-!
For fixed multiplicities a and b, take an infinite row of a copies of x,
b copies of y, and then copies of z. Counts in contiguous intervals are
differences of prefix counts.
-/
noncomputable section
namespace Dn.Fiber.Small

set_option maxHeartbeats 1500000

def node (t : Nodes) (a b i : ℕ) := if i < a then t.x else if i < a+b then t.y else t.z

def nx (a i r : ℕ) := min a (i+r+1) - min a i
def ny (a b i r : ℕ) := min b (i+r+1-a) - min b (i-a)
def nz (a b i r : ℕ) := (i+r+1-(a+b)) - (i-(a+b))
def entry (f : Grid) (a b i r : ℕ) := f (nx a i r) (ny a b i r) (nz a b i r)

variable {t : Nodes} {f : Grid}
    (hf : Table t 0 (Real.sqrt t.x) (Real.sqrt t.y) (Real.sqrt t.z) f)

theorem entry_x {a b i r : ℕ} (h : i+r < a) :
    entry f a b i r = f (r+1) 0 0 := by
  unfold entry nx ny nz
  congr 1 <;> omega
theorem entry_y {a b i r : ℕ} (ha : a ≤ i) (h : i+r < a+b) :
    entry f a b i r = f 0 (r+1) 0 := by
  unfold entry nx ny nz
  congr 1 <;> omega
theorem entry_z {a b i r : ℕ} (h : a+b ≤ i) :
    entry f a b i r = f 0 0 (r+1) := by
  unfold entry nx ny nz
  congr 1 <;> omega

include hf in
theorem entry_same (a b i r : ℕ) (h : node t a b i = node t a b (i+r))
    (u v : ℕ) (hi : i ≤ u) (hr : u+v ≤ i+r) :
    entry f a b u v = jet 0 (node t a b i) (Real.sqrt (node t a b i)) v := by
  unfold node at *
  split_ifs at h ⊢
  all_goals first
    | exact False.elim (t.xy h)
    | exact False.elim (t.xz h)
    | exact False.elim (t.yz h)
    | omega
    | rw [entry_x (by omega),hf.x]
    | rw [entry_y (by omega) (by omega),hf.y]
    | rw [entry_z (by omega),hf.z]

include hf in
theorem entry_step (a b i r : ℕ) :
    (node t a b i - node t a b (i+(r+1))) * entry f a b i (r+1) =
      entry f a b i r - entry f a b (i+1) r := by
  unfold node
  split_ifs
  · rw [sub_self,zero_mul,entry_x (i:=i) (r:=r) (by omega),entry_x (i:=i+1) (by omega),sub_self]
  · convert hf.xy (a-(i+1)) (i+r+1-a) 0 using 2 <;> unfold entry nx ny nz <;> congr 1 <;> omega
  · convert hf.xz (a-(i+1)) b (i+r+1-(a+b)) using 2 <;> unfold entry nx ny nz <;> congr 1 <;> omega
  · omega
  · rw [sub_self,zero_mul,entry_y (i:=i) (r:=r) (by omega) (by omega),
      entry_y (i:=i+1) (by omega) (by omega),sub_self]
  · convert hf.yz 0 (a+b-(i+1)) (i+r+1-(a+b)) using 2 <;> unfold entry nx ny nz <;> congr 1 <;> omega
  · omega
  · omega
  · rw [sub_self,zero_mul,entry_z (i:=i) (r:=r) (by omega),entry_z (i:=i+1) (by omega),sub_self]

def gridRow (a b : ℕ) (hf : Table t 0 (Real.sqrt t.x) (Real.sqrt t.y) (Real.sqrt t.z) f) : Row where
  x := node t a b
  F := entry f a b
  pos := by
    intro i
    unfold node
    split_ifs <;> first | exact t.hx | exact t.hy | exact t.hz
  same := entry_same hf a b
  step := entry_step hf a b

include hf in
theorem table_zero_small {T : ℝ} (hT : 1 ≤ T) (hx : t.x ∈ Set.Icc T (4*T))
    (hy : t.y ∈ Set.Icc T (4*T)) (hz : t.z ∈ Set.Icc T (4*T)) (a b c r : ℕ)
    (h : a+b+c = r+1) : |f a b c| ≤ 2*T/T^r := by
  have hn : ∀ i, node t a b i ∈ Set.Icc T (4*T) := by
    intro i
    unfold node
    split_ifs <;> assumption
  have he : entry f a b 0 r = f a b c := by
    unfold entry nx ny nz
    congr 1 <;> omega
  rw [←he]
  exact (gridRow a b hf).small hT hn 0 r

end Dn.Fiber.Small
end
end

/-! Source module Dn.FiberExist -/
section
/-! Construction of a simultaneous three-node divided difference table. -/
noncomputable section
namespace Dn.Fiber

def dd (t : Nodes) (k : ℕ) (A B C : ℝ) : Grid
  | 0,0,0 => 0
  | a+1,0,0 => jet k t.x A a
  | 0,b+1,0 => jet k t.y B b
  | 0,0,c+1 => jet k t.z C c
  | a+1,b+1,c => (dd t k A B C (a+1) b c-dd t k A B C a (b+1) c)/(t.x-t.y)
  | a+1,0,c+1 => (dd t k A B C (a+1) 0 c-dd t k A B C a 0 (c+1))/(t.x-t.z)
  | 0,b+1,c+1 => (dd t k A B C 0 (b+1) c-dd t k A B C 0 b (c+1))/(t.y-t.z)
termination_by a b c => a+b+c
decreasing_by all_goals omega

theorem dd_table (t : Nodes) (k : ℕ) (A B C : ℝ) :
    Table t k A B C (dd t k A B C) := by
  let f := dd t k A B C
  have xy (a b c : ℕ) : (t.x-t.y)*f (a+1) (b+1) c = f (a+1) b c - f a (b+1) c := by
    unfold f
    rw [dd,mul_div_cancel₀ _ (sub_ne_zero.mpr t.xy)]
  have both (a b c : ℕ) :
      ((t.x-t.z)*f (a+1) b (c+1) = f (a+1) b c - f a b (c+1)) ∧
      ((t.y-t.z)*f a (b+1) (c+1) = f a (b+1) c - f a b (c+1)) := by
    suffices ∀ m : ℕ, ∀ i j : ℕ, i+j=m →
        ((t.x-t.z)*f (i+1) j (c+1) = f (i+1) j c - f i j (c+1)) ∧
        ((t.y-t.z)*f i (j+1) (c+1) = f i (j+1) c - f i j (c+1)) from this _ a b rfl
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i j e
      have step (p q : ℕ) (hp : p+q < m) :
          (t.x-t.z)*f (p+1) (q+1) (c+1) = f (p+1) (q+1) c - f p (q+1) (c+1) := by
        obtain ⟨hl,hr⟩ := ih _ hp p q rfl
        apply mul_left_cancel₀ (sub_ne_zero.mpr t.xy)
        linear_combination (t.x-t.z)*xy p q (c+1) - xy p q c + hl - hr
      constructor
      · cases j with
        | zero => unfold f; rw [dd,mul_div_cancel₀ _ (sub_ne_zero.mpr t.xz)]
        | succ j => exact step i j (by omega)
      · cases i with
        | zero => unfold f; rw [dd,mul_div_cancel₀ _ (sub_ne_zero.mpr t.yz)]
        | succ i => linear_combination step i j (by omega) - xy i j (c+1)
  exact ⟨by rw [dd],fun a => by rw [dd],fun b => by rw [dd],fun c => by rw [dd],
    xy,fun a b c => (both a b c).1,fun a b c => (both a b c).2⟩

theorem table_exists (t : Nodes) (k : ℕ) (A B C : ℝ) : ∃ f, Table t k A B C f :=
  ⟨_,dd_table t k A B C⟩

variable {t : Nodes} {k : ℕ} {A B C : ℝ} {f g : Grid}

private theorem jet_step (u A : ℝ) (hu : 0 < u) (k r : ℕ) :
    jet (k+1) u A (r+1) = u * jet k u A (r+1) + jet k u A r := by
  unfold jet
  rw [half_step, pow_succ u k, pow_succ u r]
  field_simp
  ring

private theorem all_steps (hf : Table t (k+1) A B C f) (hg : Table t k A B C g)
    (m a b c : ℕ) (hm : a+b+c=m) :
    f (a+1) b c = t.x*g (a+1) b c + g a b c ∧
    f a (b+1) c = t.y*g a (b+1) c + g a b c ∧
    f a b (c+1) = t.z*g a b (c+1) + g a b c := by
  induction m using Nat.strong_induction_on generalizing a b c with
  | h m ih =>
    refine ⟨?_,?_,?_⟩
    · cases b with
      | zero =>
        cases c with
        | zero =>
          cases a with
          | zero => simp [hf.x,hg.x,hg.zero,jet,half_zero,pow_succ,mul_assoc,mul_comm,mul_left_comm]
          | succ a => rw [hf.x,hg.x,hg.x]; exact jet_step _ _ t.hx _ _
        | succ c =>
          have e := ih _ (by omega : a+0+c < m) a 0 c rfl
          apply mul_left_cancel₀ (sub_ne_zero.mpr t.xz)
          linear_combination hf.xz a 0 c - t.x * hg.xz a 0 c + e.1 - e.2.2
      | succ b =>
        have e := ih _ (by omega : a+b+c < m) a b c rfl
        apply mul_left_cancel₀ (sub_ne_zero.mpr t.xy)
        linear_combination hf.xy a b c - t.x * hg.xy a b c + e.1 - e.2.1
    · cases a with
      | zero =>
        cases c with
        | zero =>
          cases b with
          | zero => simp [hf.y,hg.y,hg.zero,jet,half_zero,pow_succ,mul_assoc,mul_comm,mul_left_comm]
          | succ b => rw [hf.y,hg.y,hg.y]; exact jet_step _ _ t.hy _ _
        | succ c =>
          have e := ih _ (by omega : 0+b+c < m) 0 b c rfl
          apply mul_left_cancel₀ (sub_ne_zero.mpr t.yz)
          linear_combination hf.yz 0 b c - t.y * hg.yz 0 b c + e.2.1 - e.2.2
      | succ a =>
        have e := ih _ (by omega : a+b+c < m) a b c rfl
        apply mul_left_cancel₀ (sub_ne_zero.mpr t.xy)
        linear_combination hf.xy a b c - t.y * hg.xy a b c + e.1 - e.2.1
    · cases a with
      | zero =>
        cases b with
        | zero =>
          cases c with
          | zero => simp [hf.z,hg.z,hg.zero,jet,half_zero,pow_succ,mul_assoc,mul_comm,mul_left_comm]
          | succ c => rw [hf.z,hg.z,hg.z]; exact jet_step _ _ t.hz _ _
        | succ b =>
          have e := ih _ (by omega : 0+b+c < m) 0 b c rfl
          apply mul_left_cancel₀ (sub_ne_zero.mpr t.yz)
          linear_combination hf.yz 0 b c - t.z * hg.yz 0 b c + e.2.1 - e.2.2
      | succ a =>
        have e := ih _ (by omega : a+b+c < m) a b c rfl
        apply mul_left_cancel₀ (sub_ne_zero.mpr t.xz)
        linear_combination hf.xz a b c - t.z * hg.xz a b c + e.1 - e.2.2

theorem Table.step_x (hf : Table t (k+1) A B C f) (hg : Table t k A B C g) (a b c : ℕ) :
    f (a+1) b c = t.x * g (a+1) b c + g a b c :=
  (all_steps hf hg _ a b c rfl).1

theorem Table.step_y (hf : Table t (k+1) A B C f) (hg : Table t k A B C g) (a b c : ℕ) :
    f a (b+1) c = t.y * g a (b+1) c + g a b c :=
  (all_steps hf hg _ a b c rfl).2.1

theorem Table.step_z (hf : Table t (k+1) A B C f) (hg : Table t k A B C g) (a b c : ℕ) :
    f a b (c+1) = t.z * g a b (c+1) + g a b c :=
  (all_steps hf hg _ a b c rfl).2.2

end Dn.Fiber
end
end

/-! Source module Dn.FiberSmall -/
section
/-!
For x, y, z in [T, 4T], the divided differences of X^(k+1/2) on
k+r+1 nodes are bounded by 5^(k+1) T / T^r. The estimate includes
arbitrarily close distinct nodes and arbitrary repetitions.
-/
noncomputable section
namespace Dn.Fiber

private theorem abs_step {T u X Y : ℝ} {k r : ℕ} (ht : 0 < T)
    (hu : u ∈ Set.Icc T (4*T)) (hx : |X| ≤ 5^(k+1)*T/T^(r+1))
    (hy : |Y| ≤ 5^(k+1)*T/T^r) :
    |u*X+Y| ≤ 5^(k+1+1)*T/T^r := by
  calc
    _ ≤ |u*X|+|Y| := abs_add_le _ _
    _ ≤ (4*T)*(5^(k+1)*T/T^(r+1)) + (5^(k+1)*T/T^r) := by
      rw [abs_mul,abs_of_pos (ht.trans_le hu.1)]
      exact add_le_add (mul_le_mul hu.2 hx (abs_nonneg _) (by positivity)) hy
    _ = _ := by
      rw [pow_succ T,pow_succ (5:ℝ) (k+1)]
      field_simp
      ring

theorem Table.small {t : Nodes} {k : ℕ} {f : Grid}
    (hf : Table t k (Real.sqrt t.x) (Real.sqrt t.y) (Real.sqrt t.z) f)
    {T : ℝ} (hT : 1 ≤ T) (hx : t.x ∈ Set.Icc T (4*T))
    (hy : t.y ∈ Set.Icc T (4*T)) (hz : t.z ∈ Set.Icc T (4*T))
    (a b c r : ℕ) (h : a+b+c = k+r+1) :
    |f a b c| ≤ 5^(k+1)*T/T^r := by
  have ht := zero_lt_one.trans_le hT
  induction k generalizing f a b c r with
  | zero =>
    apply le_trans (Small.table_zero_small hf hT hx hy hz a b c r (by omega))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) ht.le)
      (by positivity)
  | succ k ih =>
    obtain ⟨g,hg⟩ := table_exists t k (Real.sqrt t.x) (Real.sqrt t.y) (Real.sqrt t.z)
    have h₁ := ih hg a b c (r+1) (by omega)
    cases a with
    | succ a =>
      rw [hf.step_x hg]
      exact abs_step ht hx h₁ (ih hg a b c r (by omega))
    | zero =>
      cases b with
      | succ b =>
        rw [hf.step_y hg]
        exact abs_step ht hy h₁ (ih hg 0 b c r (by omega))
      | zero =>
        cases c with
        | zero => omega
        | succ c =>
          rw [hf.step_z hg]
          exact abs_step ht hz h₁ (ih hg 0 0 c r (by omega))

theorem table_small {t : Nodes} {k : ℕ} {f : Grid}
    (hf : Table t k (Real.sqrt t.x) (Real.sqrt t.y) (Real.sqrt t.z) f)
    {T : ℝ} (hT : 1 ≤ T) (hx : t.x ∈ Set.Icc T (4*T))
    (hy : t.y ∈ Set.Icc T (4*T)) (hz : t.z ∈ Set.Icc T (4*T))
    (a b c : ℕ) (h : a+b+c = 3*k+1) :
    |f a b c| ≤ 5^(k+1)*T/T^(2*k) :=
  hf.small hT hx hy hz a b c (2*k) (by omega)

end Dn.Fiber
end
end

/-! Source module Dn.FiberRank -/
section
/-! The Euler identity for divided differences of the power k+1/2.
A zero in each of three adjacent entries propagates all the way back
to the data at the three nodes. -/
noncomputable section
namespace Dn.Fiber
variable {t : Nodes} {k : ℕ} {A B C A' B' C' : ℝ} {f g : Grid}

theorem Table.sub_smul (hf : Table t k A B C f) (hg : Table t k A' B' C' g) (R : ℝ) :
    Table t k (A-R*A') (B-R*B') (C-R*C') (fun a b c => f a b c - R*g a b c) := by
  constructor
  · rw [hf.zero,hg.zero]; ring
  · intro a; rw [hf.x,hg.x]; unfold jet; ring
  · intro b; rw [hf.y,hg.y]; unfold jet; ring
  · intro c; rw [hf.z,hg.z]; unfold jet; ring
  · intro a b c; linear_combination hf.xy a b c - R * hg.xy a b c
  · intro a b c; linear_combination hf.xz a b c - R * hg.xz a b c
  · intro a b c; linear_combination hf.yz a b c - R * hg.yz a b c

private def defect (t : Nodes) (k : ℕ) (f : Grid) (a b c : ℕ) : ℝ :=
  a*t.x*f (a+1) b c + b*t.y*f a (b+1) c + c*t.z*f a b (c+1) -
    ((k:ℝ)+3/2-a-b-c)*f a b c

private theorem Euler_axis (k r : ℕ) (x A : ℝ) (hx : 0 < x) :
    ((r:ℝ)+1)*x*jet k x A (r+1) - (k+3/2-(r+1:ℝ))*jet k x A r = 0 := by
  rw [jet,jet,half_succ,pow_succ x r]
  field_simp
  ring

private theorem Euler_xy (hf : Table t k A B C f) (a b c : ℕ) :
    (t.x-t.y)*defect t k f (a+1) (b+1) c =
      defect t k f (a+1) b c - defect t k f a (b+1) c := by
  simp only [defect, Nat.cast_succ]
  linear_combination
    ((a:ℝ)+1)*t.x * hf.xy (a+1) b c +
    ((b:ℝ)+1)*t.y * hf.xy a (b+1) c +
    (c:ℝ)*t.z * hf.xy a b (c+1) +
    ((a:ℝ)+b+c-k-1/2)*hf.xy a b c

private theorem Euler_xz (hf : Table t k A B C f) (a b c : ℕ) :
    (t.x-t.z)*defect t k f (a+1) b (c+1) =
      defect t k f (a+1) b c - defect t k f a b (c+1) := by
  simp only [defect, Nat.cast_succ]
  linear_combination
    ((a:ℝ)+1)*t.x * hf.xz (a+1) b c +
    (b:ℝ)*t.y * hf.xz a (b+1) c +
    ((c:ℝ)+1)*t.z * hf.xz a b (c+1) +
    ((a:ℝ)+b+c-k-1/2)*hf.xz a b c

private theorem Euler_yz (hf : Table t k A B C f) (a b c : ℕ) :
    (t.y-t.z)*defect t k f a (b+1) (c+1) =
      defect t k f a (b+1) c - defect t k f a b (c+1) := by
  simp only [defect, Nat.cast_succ]
  linear_combination
    (a:ℝ)*t.x * hf.yz (a+1) b c +
    ((b:ℝ)+1)*t.y * hf.yz a (b+1) c +
    ((c:ℝ)+1)*t.z * hf.yz a b (c+1) +
    ((a:ℝ)+b+c-k-1/2)*hf.yz a b c

private theorem Euler (hf : Table t k A B C f) (m a b c : ℕ) (hm : a+b+c=m) :
    defect t k f a b c = 0 := by
  induction m using Nat.strong_induction_on generalizing a b c with
  | h m ih =>
    cases a with
    | zero =>
      cases b with
      | zero =>
        cases c with
        | zero => simp [defect,hf.zero]
        | succ c => simpa [defect,hf.z] using Euler_axis k c t.z C t.hz
      | succ b =>
        cases c with
        | zero => simpa [defect,hf.y] using Euler_axis k b t.y B t.hy
        | succ c =>
          apply mul_left_cancel₀ (sub_ne_zero.mpr t.yz)
          rw [Euler_yz hf,ih _ (by omega : 0+(b+1)+c < m) 0 (b+1) c rfl,
            ih _ (by omega : 0+b+(c+1) < m) 0 b (c+1) rfl,sub_zero,mul_zero]
    | succ a =>
      cases b with
      | zero =>
        cases c with
        | zero => simpa [defect,hf.x] using Euler_axis k a t.x A t.hx
        | succ c =>
          apply mul_left_cancel₀ (sub_ne_zero.mpr t.xz)
          rw [Euler_xz hf,ih _ (by omega : (a+1)+0+c < m) (a+1) 0 c rfl,
            ih _ (by omega : a+0+(c+1) < m) a 0 (c+1) rfl,sub_zero,mul_zero]
      | succ b =>
        apply mul_left_cancel₀ (sub_ne_zero.mpr t.xy)
        rw [Euler_xy hf,ih _ (by omega : (a+1)+b+c < m) (a+1) b c rfl,
          ih _ (by omega : a+(b+1)+c < m) a (b+1) c rfl,sub_zero,mul_zero]

private theorem prev_zero (hf : Table t k A B C f) (a b c : ℕ)
    (hx : f (a+1) b c = 0) (hy : f a (b+1) c = 0) (hz : f a b (c+1) = 0) :
    f a b c = 0 := by
  have hn : (k:ℝ)+3/2-a-b-c ≠ 0 := by
    have hi : 2*(k:ℤ)+3-2*a-2*b-2*c ≠ 0 := by omega
    have h : 2*(k:ℝ)+3-2*a-2*b-2*c ≠ 0 := by exact_mod_cast hi
    intro he
    apply h
    linarith
  have he := Euler hf _ a b c rfl
  simp only [defect,hx,hy,hz,mul_zero,add_zero,zero_sub,neg_eq_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hn

theorem Table.rank (hf : Table t k A B C f) (a b c : ℕ)
    (hx : f (a+1) b c = 0) (hy : f a (b+1) c = 0) (hz : f a b (c+1) = 0) :
    A=0 ∧ B=0 ∧ C=0 := by
  generalize he : a+b+c = m
  induction m using Nat.strong_induction_on generalizing a b c with
  | h m ih =>
    have h := prev_zero hf a b c hx hy hz
    cases a with
    | succ a =>
      apply ih _ (by omega : a+b+c < m) a b c h _ _ rfl
      · have e := hf.xy a b c; rw [hy,h,mul_zero] at e; exact by linarith
      · have e := hf.xz a b c; rw [hz,h,mul_zero] at e; exact by linarith
    | zero =>
      cases b with
      | succ b =>
        apply ih _ (by omega : 0+b+c < m) 0 b c _ h _ rfl
        · have e := hf.xy 0 b c; rw [hx,h,mul_zero] at e; exact by linarith
        · have e := hf.yz 0 b c; rw [hz,h,mul_zero] at e; exact by linarith
      | zero =>
        cases c with
        | succ c =>
          apply ih _ (by omega : 0+0+c < m) 0 0 c _ _ h rfl
          · have e := hf.xz 0 0 c; rw [hx,h,mul_zero] at e; exact by linarith
          · have e := hf.yz 0 0 c; rw [hy,h,mul_zero] at e; exact by linarith
        | zero =>
          rw [hf.x] at hx
          rw [hf.y] at hy
          rw [hf.z] at hz
          simp only [jet,half_zero,one_mul,pow_zero,div_one] at hx hy hz
          exact ⟨(mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ t.hx.ne'),
            (mul_eq_zero.mp hy).resolve_left (pow_ne_zero _ t.hy.ne'),
            (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ t.hz.ne')⟩

end Dn.Fiber
end
end

/-! Source module Dn.FiberApprox -/
section
/-! Simultaneous approximation by divided differences on three nodes. -/

namespace Dn.Fiber
set_option maxHeartbeats 1500000

private theorem scale_gap {t : Nodes}
    (tx : ∃ z:ℤ, t.x = z) (ty : ∃ z:ℤ, t.y = z) (tz : ∃ z:ℤ, t.z = z) :
    1 ≤ (4*(t.x-t.y)*(t.x-t.z)*(t.y-t.z))^4 := by
  let D := 4*(t.x-t.y)*(t.x-t.z)*(t.y-t.z)
  have hd : D ≠ 0 := by
    unfold D
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (sub_ne_zero.mpr t.xy)) (sub_ne_zero.mpr t.xz)) (sub_ne_zero.mpr t.yz)
  obtain ⟨x,hx⟩ := tx
  obtain ⟨y,hy⟩ := ty
  obtain ⟨z,hz⟩ := tz
  have he : D = ((4*(x-y)*(x-z)*(y-z):ℤ):ℝ) := by
    unfold D
    rw [hx,hy,hz]
    push_cast
    rfl
  have hl : 1 ≤ |D| := by
    rw [he] at hd ⊢
    exact_mod_cast Int.one_le_abs (show 4*(x-y)*(x-z)*(y-z) ≠ 0 by exact_mod_cast hd)
  have hu := one_le_pow₀ (n:=4) hl
  rwa [show |D|^4=D^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]] at hu

private theorem zero_by_spacing {X Y R D F G : ℝ} {k : ℕ} (hr : 0 < R)
    (hd : 1 ≤ D^4)
    (hi : ∃ z:ℤ, D^(4*(k+1))*X = z)
    (hf : |Y| ≤ F) (hg : |X-R*Y| ≤ G)
    (hsmall : (D^4)^(k+1)*(R*F+G)<1) : X = 0 := by
  have hx : |X| ≤ R*F+G := by
    have hu := abs_add_le (R*Y) (X-R*Y)
    rw [add_sub_cancel,abs_mul,abs_of_pos hr] at hu
    exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left hf hr.le) hg)
  obtain ⟨z,hz⟩ := hi
  rw [pow_mul] at hz
  have hpos : 0 < (D^4)^(k+1) := pow_pos (zero_lt_one.trans_le hd) _
  have hsmall' : |(z:ℝ)| < 1 := by
    rw [← hz,abs_mul,abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_left hx hpos.le).trans_lt hsmall
  have hz0 : z = 0 := by
    by_contra hn
    exact hsmall'.not_le (by exact_mod_cast Int.one_le_abs hn)
  rw [hz0,Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left hpos.ne'

/-- The order can be chosen uniformly in the integer triple A, B, C. -/
theorem approx : Approx := by
  intro t T tx ty tz ht ux uy uz hbig
  have hd := scale_gap tx ty tz
  obtain ⟨R₀,hscale⟩ := scale_choice hd hbig
  refine ⟨R₀,?_⟩
  intro R A B C hR hr ta tb tc ua ub uc
  obtain ⟨k,hk⟩ := hscale R hR
  obtain ⟨f,hf⟩ := table_exists t k A B C
  obtain ⟨g,hg⟩ := table_exists t k (Real.sqrt t.x) (Real.sqrt t.y) (Real.sqrt t.z)
  have hdiff := hf.sub_smul hg R
  have hz : ∀ a b c : ℕ, a ≤ k+1 → b ≤ k+1 → c ≤ k+1 → a+b+c = 3*k+1 → f a b c=0 := by
    intro a b c ha hb hc hs
    exact zero_by_spacing hr hd (hf.integral tx ty tz ta tb tc ha hb hc)
      (table_small hg ht ux uy uz a b c hs)
      (hdiff.bound tx ty tz ux.2 uy.2 uz.2 ua ub uc ha hb hc) hk
  exact (hf.rank k k k
    (hz _ _ _ (by omega) (by omega) (by omega) (by omega))
    (hz _ _ _ (by omega) (by omega) (by omega) (by omega))
    (hz _ _ _ (by omega) (by omega) (by omega) (by omega))).1

end Dn.Fiber
end

/-! Source module Dn.ThirdScale -/
section
/-! Effective uniform choice of the approximation order for Section 3.
We select the geometric scale T^(3/2), written as the sixth power of
the positive fourth root, and reserve T^(1/4) of decay per step. -/


namespace Dn.Fiber
set_option maxHeartbeats 1500000

theorem third_scale {T W R : ℝ} (hw : 1 ≤ W) (ht : (10000*W)^20 ≤ T)
    (hR : T^18 ≤ R) : ∃ k : ℕ,
    W^(k+1) * (R * (5^(k+1)*T/T^(2*k)) + 2^(4*(k+1))*(4*T)^k * (T^2/R)) < 1 := by
  let D := Real.sqrt (Real.sqrt T)
  let A := D^6
  have hw0 : 0 < W := by linarith
  have ht1 : 1 ≤ T := (one_le_pow₀ (by linarith : 1 ≤ 10000*W)).trans ht
  have ht0 : 0 < T := by linarith
  have hd0 : 0 < D := by unfold D; positivity
  have hd4 : D^4=T := by
    unfold D
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt ht0.le]
  have hd : 10000*W ≤ D := by
    by_contra! h
    have hu := (pow_le_pow_right₀ (by linarith : 1 ≤ 10000*W)
      (by decide : (4:ℕ) ≤ 20)).trans ht
    exact (pow_lt_pow_left₀ h hd0.le (show (4:ℕ) ≠ 0 by decide)).not_le (hu.trans hd4.ge)
  have hd1 : 1 < D := by linarith only [hw,hd]
  have ha : 1 < A := one_lt_pow₀ hd1 (by decide : (6:ℕ) ≠ 0)
  have ha0 : 0 < A := by linarith
  have hsmall : D*W*5*A ≤ T^2 := by
    unfold A
    rw [←hd4]
    linarith only [mul_le_mul_of_nonneg_right (show 5*W ≤ D by linarith)
      (show 0 ≤ D^7 by positivity)]
  have hlarge : D*W*16*4*T ≤ A := by
    unfold A
    rw [←hd4]
    linarith only [mul_le_mul_of_nonneg_right (show 64*W ≤ D by linarith)
      (show 0 ≤ D^5 by positivity)]
  have hm : 5*W*T*A+16*W*T^2 < D^12 := by
    unfold A
    rw [←hd4]
    have h5 : 10*W ≤ D := by linarith
    have h6 : 32*W ≤ D := by linarith
    have h7 : D^9 ≤ D^11 := pow_le_pow_right₀ hd1.le (by decide)
    have h8 : D^11 < D^12 := pow_lt_pow_right₀ hd1 (by decide)
    linarith only [h7,h8,mul_le_mul_of_nonneg_right h5 (show 0 ≤ D^10 by positivity),
      mul_le_mul_of_nonneg_right h6 (show 0 ≤ D^8 by positivity)]
  have hr1 := (one_le_pow₀ ht1).trans hR
  have hr0 : 0 < R := by linarith
  obtain ⟨k,hl,hu⟩ := exists_nat_pow_near hr1 ha
  have hmk : 12 ≤ k := by
    have he : A^12=T^18 := by unfold A; rw [←hd4,←pow_mul,←pow_mul]
    apply le_of_not_gt; intro h
    exact hu.not_le ((pow_le_pow_right₀ ha.le (Nat.succ_le_of_lt h)).trans (he.le.trans hR))
  have hc : 5*W*T*A+16*W*T^2 < D^k :=
    hm.trans_le (pow_le_pow_right₀ hd1.le hmk)
  have h1 : D^k * (W^(k+1) * (R * (5^(k+1)*T/T^(2*k)))) ≤ 5*W*T*A := by
    calc
      _ ≤ D^k * (W^(k+1) * (A^(k+1) * (5^(k+1)*T/T^(2*k)))) := by gcongr
      _ = 5*W*T*A * ((D*W*5*A)^k/(T^2)^k) := by
        rw [pow_mul]
        simp only [pow_succ,mul_pow]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hsmall k))
  have h2 : D^k * (W^(k+1) * (2^(4*(k+1))*(4*T)^k * (T^2/R))) ≤ 16*W*T^2 := by
    calc
      _ = 16*W*T^2 * ((D*W*16*4*T)^k/R) := by
        rw [pow_mul]
        norm_num
        simp only [pow_succ,mul_pow]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        ((div_le_one hr0).mpr ((pow_le_pow_left₀ (by positivity) hlarge k).trans hl))
  refine ⟨k,?_⟩
  apply lt_of_mul_lt_mul_left _ (pow_pos hd0 k).le
  rw [mul_one,mul_add (W^(k+1)),mul_add]
  exact (add_le_add h1 h2).trans_lt hc

theorem third_approx : ∀ (t : Nodes) (T : ℝ),
    (∃ z : ℤ, t.x = z) → (∃ z : ℤ, t.y = z) → (∃ z : ℤ, t.z = z) →
    1 ≤ T → t.x ∈ Set.Icc T (4*T) → t.y ∈ Set.Icc T (4*T) → t.z ∈ Set.Icc T (4*T) →
    (10000*(4*(t.x-t.y)*(t.x-t.z)*(t.y-t.z))^4)^20 ≤ T →
    ∀ R A B C : ℝ, T^18 ≤ R → 0 < R →
    (∃ z : ℤ, A = z) → (∃ z : ℤ, B = z) → (∃ z : ℤ, C = z) →
    |A-R*Real.sqrt t.x| ≤ T^2/R → |B-R*Real.sqrt t.y| ≤ T^2/R →
    |C-R*Real.sqrt t.z| ≤ T^2/R → A = 0 := by
  intro t T tx ty tz ht ux uy uz hbig
  have hd := Dn.Fiber.scale_gap tx ty tz
  intro R A B C hR hr ta tb tc ua ub uc
  obtain ⟨k,hk⟩ := third_scale hd hbig hR
  obtain ⟨f,hf⟩ := table_exists t k A B C
  obtain ⟨g,hg⟩ := table_exists t k (Real.sqrt t.x) (Real.sqrt t.y) (Real.sqrt t.z)
  have hdiff := hf.sub_smul hg R
  have hz : ∀ a b c : ℕ, a ≤ k+1 → b ≤ k+1 → c ≤ k+1 → a+b+c = 3*k+1 → f a b c=0 := by
    intro a b c ha hb hc hs
    exact Dn.Fiber.zero_by_spacing hr hd (hf.integral tx ty tz ta tb tc ha hb hc)
      (table_small hg ht ux uy uz a b c hs)
      (hdiff.bound tx ty tz ux.2 uy.2 uz.2 ua ub uc ha hb hc) hk
  exact (hf.rank k k k
    (hz _ _ _ (by omega) (by omega) (by omega) (by omega))
    (hz _ _ _ (by omega) (by omega) (by omega) (by omega))
    (hz _ _ _ (by omega) (by omega) (by omega) (by omega))).1

end Dn.Fiber
end

/-! Source module Dn.FiberTriple -/
section
/-!
Applying simultaneous approximation to a fixed triple. For two extensions
d₀,d, the product of the shifted values at d₀ and d is a square after
scaling the three linear functions to the common slope abc.
-/
noncomputable section
namespace Dn.Fiber
open Set
set_option maxHeartbeats 800000

private theorem large_member {S : Set ℤ} (hs : S.Infinite) (hp : ∀ d ∈ S, 0 < d)
    {m : ℤ} (hm : 0 < m) (C : ℝ) : ∃ d ∈ S, C < ((m*d:ℤ):ℝ) := by
  obtain ⟨z,hz⟩ := exists_int_gt C
  have he : ∃ d ∈ S, z < d := by
    by_contra! h
    exact hs ((finite_Icc (0:ℤ) z).subset fun d hd => ⟨(hp d hd).le,h d hd⟩)
  obtain ⟨d,hd,hz'⟩ := he
  refine ⟨d,hd,hz.trans_le ?_⟩
  exact_mod_cast hz'.le.trans (le_mul_of_one_le_left (hp d hd).le (show 1 ≤ m by omega))

private theorem error {T R x u A : ℝ} (hT : 4 ≤ T) (hR : 0 < R)
    (hx : x ∈ Icc T (4*T)) (hu : |u| ≤ T) (ha : 0 ≤ A) (hs : A^2 = x*(R^2+u)) :
    |A - R*Real.sqrt x| ≤ T^2/R := by
  have ht : 0 < T := by linarith
  have hp := ht.trans_le hx.1
  have he : Real.sqrt x ≤ T := by
    have hh := hx.2
    nlinarith only [Real.sq_sqrt hp.le,hh,hT,ht,mul_le_mul_of_nonneg_right hT ht.le]
  have hw := Real.sqrt_pos.mpr hp
  have h₀ : (A - R*Real.sqrt x)*(A + R*Real.sqrt x) = x*u := by
    rw [mul_comm,←sq_sub_sq,mul_pow,Real.sq_sqrt hp.le,hs]
    ring
  rw [le_div_iff₀ hR]
  apply le_of_mul_le_mul_right _ hw
  calc
    _ = |A - R*Real.sqrt x| * (R*Real.sqrt x) := mul_assoc _ _ _
    _ ≤ |A - R*Real.sqrt x| * |A + R*Real.sqrt x| :=
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left ha).trans (le_abs_self _)) (abs_nonneg _)
    _ = x * |u| := by rw [←abs_mul,h₀,abs_mul,abs_of_pos hp]
    _ = Real.sqrt x * (Real.sqrt x * |u|) := by rw [←mul_assoc,←sq,Real.sq_sqrt hp.le]
    _ ≤ Real.sqrt x * (T*T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul he hu (abs_nonneg _) ht.le) hw.le
    _ = T^2 * Real.sqrt x := by ring

private theorem get_integer {P Q u : ℤ} {T R : ℝ} (hT : 4 ≤ T) (hR : 0 < R)
    (hQ : R^2 = Q) (hx : ((P+u:ℤ):ℝ) ∈ Icc T (4*T))
    (hu : |(u:ℝ)| ≤ T) (hq : T < (Q:ℝ)) (hs : Square ((P+u)*(Q+u))) :
    ∃ A : ℤ, (0:ℝ) < A ∧ |(A:ℝ)-R*Real.sqrt (P+u:ℤ)| ≤ T^2/R := by
  obtain ⟨a,ha⟩ := hs
  have hh : ((|a|:ℤ):ℝ)^2 = ((P+u:ℤ):ℝ) * (R^2 + u) := by
    rw [hQ]
    exact_mod_cast (show |a|^2=(P+u)*(Q+u) by rw [sq_abs,ha])
  have hn : (0:ℝ) ≤ (|a|:ℤ) := by exact_mod_cast (abs_nonneg a)
  refine ⟨|a|, ?_, error hT hR hx hu hn hh⟩
  have hp : (0:ℝ) < ((P+u:ℤ):ℝ) := by linarith only [hx.1,hT]
  have hq' : 0 < R^2 + u := by linarith only [hQ,hq,hu,neg_le_abs (u:ℝ)]
  have hs' := mul_pos hp hq'
  rw [←hh] at hs'
  exact lt_of_le_of_ne hn (fun h => by rw [←h] at hs'; norm_num at hs')

private theorem node_bounds {u P : ℤ} {T : ℝ}
    (hu : |(u:ℝ)| ≤ T) (hP : (P:ℝ) = 2*T) : ((P+u:ℤ):ℝ) ∈ Icc T (4*T) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  rw [Int.cast_add,hP]
  constructor <;> linarith

private theorem finite_products (h : Approx) {m u v w : ℤ} (hm : 0 < m)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {S : Set ℤ} (hp : ∀ d ∈ S, 0 < d)
    (hs : ∀ e ∈ S, ∀ d ∈ S, Square ((m*e+u)*(m*d+u)) ∧
       Square ((m*e+v)*(m*d+v)) ∧ Square ((m*e+w)*(m*d+w))) : S.Finite := by
  by_contra hi
  let K : ℝ := (10000*(4*((u:ℝ)-v)*(u-w)*(v-w))^4)^20
  obtain ⟨e,he,h₀⟩ := large_member hi hp hm (2 * max (max 4 K) (max |(u:ℝ)| (max |(v:ℝ)| |(w:ℝ)|)))
  let P := m*e
  let T := (P:ℝ)/2
  have hP : (P:ℝ) = 2*T := by unfold T; ring
  have ht : max (max 4 K) (max |(u:ℝ)| (max |(v:ℝ)| |(w:ℝ)|)) ≤ T := by
    unfold T P
    linarith only [h₀]
  obtain ⟨⟨hT,hK⟩,hu,hv,hw⟩ := by
    simpa only [max_le_iff] using ht
  have hx := node_bounds hu hP
  have hy := node_bounds hv hP
  have hz := node_bounds hw hP
  have ht' : 0 < T := by linarith only [hT]
  let t : Nodes :=
    ⟨(P+u:ℤ),(P+v:ℤ),(P+w:ℤ),ht'.trans_le hx.1,ht'.trans_le hy.1,ht'.trans_le hz.1,
      by exact_mod_cast (show P+u ≠ P+v from fun h => huv (add_left_cancel h)),
      by exact_mod_cast (show P+u ≠ P+w from fun h => huw (add_left_cancel h)),
      by exact_mod_cast (show P+v ≠ P+w from fun h => hvw (add_left_cancel h))⟩
  have hK' : (10000*(4*(t.x-t.y)*(t.x-t.z)*(t.y-t.z))^4)^20 ≤ T := by
    simpa only [t,Int.cast_add,add_sub_add_left_eq_sub] using hK
  obtain ⟨R₀,hR₀⟩ := h t T ⟨P+u,rfl⟩ ⟨P+v,rfl⟩ ⟨P+w,rfl⟩
    (by linarith only [hT]) hx hy hz hK'
  obtain ⟨d,hd,hd'⟩ := large_member hi hp hm (max T (R₀^2))
  obtain ⟨hq,hr⟩ := max_lt_iff.mp hd'
  let R := Real.sqrt ((m*d:ℤ):ℝ)
  have hR : 0 < R := Real.sqrt_pos.2 (ht'.trans hq)
  have hQ : R^2 = ((m*d:ℤ):ℝ) := Real.sq_sqrt (ht'.trans hq).le
  have hr' : R₀ ≤ R := by nlinarith only [hr,hQ,hR]
  obtain ⟨ha,hb,hc⟩ := hs e he d hd
  obtain ⟨A,hA,hA'⟩ := get_integer hT hR hQ hx hu hq ha
  obtain ⟨B,_,hB'⟩ := get_integer hT hR hQ hy hv hq hb
  obtain ⟨C,_,hC'⟩ := get_integer hT hR hQ hz hw hq hc
  exact hA.ne' (hR₀ R A B C hr' hR ⟨A,rfl⟩ ⟨B,rfl⟩ ⟨C,rfl⟩ hA' hB' hC')

private theorem square_prod {a e d n : ℤ} (r : ℤ)
    (he : Square (a*e+n)) (hd : Square (a*d+n)) :
    Square ((a*r*e+r*n)*(a*r*d+r*n)) := by
  obtain ⟨x,hx⟩ := he
  obtain ⟨y,hy⟩ := hd
  refine ⟨r*x*y,?_⟩
  rw [mul_pow,mul_pow,hx,hy]
  ring

/-- Finiteness of all positive extensions of any fixed triple of distinct
positive integers, assuming the three-node approximation estimate. -/
theorem triple (h : Approx) {n a b c : ℤ} (hn : n ≠ 0)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    {d : ℤ | 0 < d ∧ Square (a*d+n) ∧ Square (b*d+n) ∧ Square (c*d+n)}.Finite := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  refine finite_products h (m:=a*b*c) (u:=b*c*n) (v:=a*c*n) (w:=a*b*n)
    (by positivity) ?_ ?_ ?_ (fun _ hd => hd.1) ?_
  · exact fun h => hab.ne' (mul_right_cancel₀ hc.ne' (mul_right_cancel₀ hn h))
  · intro h
    rw [mul_comm a b] at h
    exact (hab.trans hbc).ne' (mul_left_cancel₀ hb.ne' (mul_right_cancel₀ hn h))
  · exact fun h => hbc.ne' (mul_left_cancel₀ ha.ne' (mul_right_cancel₀ hn h))
  · rintro e ⟨_,hea,heb,hec⟩ d ⟨_,hda,hdb,hdc⟩
    refine ⟨?_,?_,?_⟩
    · rw [mul_assoc a b c]
      exact square_prod (b*c) hea hda
    · rw [show a*b*c=b*(a*c) by ring]
      exact square_prod (a*c) heb hdb
    · rw [show a*b*c=c*(a*b) by ring]
      exact square_prod (a*b) hec hdc

end Dn.Fiber
end
end

/-! Source module Dn.ThirdBounds -/
section
/-! Integer nodes for the polynomial bound on the third entry. The first
two products are squares. The last differs from a square by m² n. -/

namespace Dn.Fiber
open Set
set_option maxHeartbeats 180000

private theorem scale_upper {m c d T : ℝ} (hc : 1 ≤ c) (hm : 2 ≤ m)
    (hu : m ≤ c^2) (hd : c^360 < d) (ht : m*c=2*T) :
    c ≤ T ∧ T < m*d ∧ T^36 ≤ m*d := by
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := (pow_pos hc0 _).trans hd
  have h1 : c ≤ T := by linarith only [mul_le_mul_of_nonneg_right hm hc0.le,ht]
  have h2 : T ≤ c^3 := by
    linarith only [ht,mul_le_mul_of_nonneg_right hu hc0.le,h1,hc0]
  have h3 := hd.trans_le (le_mul_of_one_le_left hd0.le (show 1 ≤ m by linarith))
  refine ⟨h1,(h2.trans (pow_le_pow_right₀ hc (by decide : (3:ℕ) ≤ 360))).trans_lt h3,?_⟩
  apply (pow_le_pow_left₀ (hc0.trans_le h1).le h2 36).trans
  rw [←pow_mul]
  exact (pow_le_pow_right₀ hc (by decide : 3*36 ≤ (360:ℕ))).trans h3.le

private theorem scale_lower {L c T u v : ℝ}
    (hL : 3000 ≤ L) (hc : L^360 < c) (ht : c ≤ T)
    (hu : |u| ≤ L) (hv : |v| ≤ L) (huv : |u-v| ≤ L) :
    4 ≤ T ∧ |u| ≤ T ∧ |v| ≤ T ∧ (10000*(4*(u-v)*u*v)^4)^20 ≤ T := by
  have hl : 1 ≤ L := by linarith
  have hl0 : 0 < L := by linarith
  have ht' := hc.le.trans ht
  have hLT : L ≤ T := by
    have h := (pow_le_pow_right₀ hl (by decide : (1:ℕ) ≤ 360)).trans ht'
    simpa using h
  refine ⟨by linarith,hu.trans hLT,hv.trans hLT,?_⟩
  have h1 : |4*(u-v)*u*v| ≤ L^4 := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    calc
      _ ≤ L*L*L*L := by gcongr; linarith
      _ = _ := by ring
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 4
  rw [show |4*(u-v)*u*v|^4=(4*(u-v)*u*v)^4 by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]] at h2
  have h3 : 10000 ≤ L^2 := by nlinarith only [hL]
  have h4 : 10000*(4*(u-v)*u*v)^4 ≤ L^18 := by
    apply (mul_le_mul h3 h2 (by positivity) (sq_nonneg _)).trans
    rw [←pow_mul,←pow_add]
  apply (pow_le_pow_left₀ (by positivity) h4 20).trans
  rw [←pow_mul]
  exact ht'

private theorem origin {n m c d : ℤ} {T R : ℝ}
    (hm : 0 < m) (hc : 2 ≤ (c:ℝ)) (hn : |(n:ℝ)| ≤ c)
    (hT : 4 ≤ T) (hr : 0 < R) (hQ : R^2=((m*d:ℤ):ℝ))
    (hP : ((m*c:ℤ):ℝ) = 2*T) (hz : Square (c*d+n)) :
    ∃ C : ℤ, |(C:ℝ)-R*Real.sqrt ((m*c:ℤ):ℝ)| ≤ T^2/R := by
  obtain ⟨z,hz⟩ := hz
  have hc0 : (0:ℝ)<c := by linarith
  have hm0 : (0:ℝ)<m := by exact_mod_cast hm
  let u := (m:ℝ)*n/c
  have hP' : (m:ℝ)*c=2*T := by exact_mod_cast hP
  have hu : |u| ≤ T := by
    unfold u
    rw [abs_div,abs_mul,abs_of_pos hm0,abs_of_pos hc0]
    apply (div_le_iff₀ hc0).mpr
    have hh : (m:ℝ) ≤ T := by linarith only [hP',mul_le_mul_of_nonneg_left hc hm0.le]
    exact mul_le_mul hh hn (abs_nonneg _) (by linarith)
  have he : (((m*|z|:ℤ):ℝ))^2 = ((m*c:ℤ):ℝ)*(R^2+u) := by
    have hzr : (z:ℝ)^2=(c:ℝ)*d+n := by exact_mod_cast hz
    unfold u
    rw [hQ]
    push_cast
    rw [mul_pow,sq_abs,hzr]
    field_simp
    ring
  refine ⟨m*|z|,Dn.Fiber.error hT hr ?_ hu ?_ he⟩
  · rw [hP]
    constructor <;> linarith
  · exact_mod_cast mul_nonneg hm.le (abs_nonneg z)

theorem third_exclude {n m c d L u v : ℤ}
    (hm : 2 ≤ m) (hm' : m ≤ c^2) (hL : 3000 ≤ L)
    (hc : L^360 < c) (hd : c^360 < d) (hn : |n| ≤ L)
    (hu : |u| ≤ L) (hv : |v| ≤ L) (huv : |u-v| ≤ L)
    (huz : u ≠ 0) (hvz : v ≠ 0) (hne : u ≠ v)
    (hs : Square ((m*c+u)*(m*d+u))) (ht : Square ((m*c+v)*(m*d+v)))
    (hz : Square (c*d+n)) : False := by
  let P := m*c
  let Q := m*d
  let T := (P:ℝ)/2
  have hP : (P:ℝ) = 2*T := by unfold T; ring
  have hm0 : 0 < m := by omega
  have hL1 : 1 ≤ L := by omega
  have hLc : L < c := by
    have hh := (pow_le_pow_right₀ hL1 (by decide : (1:ℕ) ≤ 360)).trans_lt hc
    simpa using hh
  have hc' : (2:ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c by omega)
  have hPm : (m:ℝ)*c=2*T := by rw [←Int.cast_mul]; exact hP
  obtain ⟨hcT,hQ,hQ'⟩ := scale_upper (m:=(m:ℝ)) (c:=(c:ℝ)) (d:=(d:ℝ)) (T:=T)
    (by linarith only [hc']) (by exact_mod_cast hm) (by exact_mod_cast hm') (by exact_mod_cast hd) hPm
  obtain ⟨hT,huT,hvT,hD⟩ := scale_lower (L:=(L:ℝ)) (c:=(c:ℝ)) (T:=T) (u:=(u:ℝ)) (v:=(v:ℝ))
    (by exact_mod_cast hL) (by exact_mod_cast hc) hcT
    (by exact_mod_cast hu) (by exact_mod_cast hv) (by exact_mod_cast huv)
  have hT0 : 0 < T := by linarith only [hT]
  have hQ0 : T < (Q:ℝ) := by unfold Q; rw [Int.cast_mul]; exact hQ
  let R := Real.sqrt (Q:ℝ)
  have hR : 0 < R := Real.sqrt_pos.2 (hT0.trans hQ0)
  have hR2 : R^2=(Q:ℝ) := Real.sq_sqrt (hT0.trans hQ0).le
  have hR' : T^18 ≤ R := by
    have hh : (T^18)^2 ≤ R^2 := by rw [←pow_mul,hR2]; unfold Q; rw [Int.cast_mul]; exact hQ'
    exact le_of_sq_le_sq hh hR.le
  have hx := Dn.Fiber.node_bounds huT hP
  have hy := Dn.Fiber.node_bounds hvT hP
  have hz0 : (P:ℝ) ∈ Icc T (4*T) := by rw [hP]; constructor <;> linarith only [hT]
  let t : Nodes :=
    ⟨(P+u:ℤ),(P+v:ℤ),(P:ℝ),hT0.trans_le hx.1,hT0.trans_le hy.1,hT0.trans_le hz0.1,
      by exact_mod_cast (show P+u ≠ P+v from fun h => hne (add_left_cancel h)),
      by exact_mod_cast (show P+u ≠ P by omega),
      by exact_mod_cast (show P+v ≠ P by omega)⟩
  have hD' : (10000*(4*(t.x-t.y)*(t.x-t.z)*(t.y-t.z))^4)^20 ≤ T := by
    simpa only [t,Int.cast_add,add_sub_add_left_eq_sub,add_sub_cancel_left] using hD
  obtain ⟨A,hA,hA'⟩ := Dn.Fiber.get_integer hT hR hR2 hx huT hQ0 hs
  obtain ⟨B,_,hB'⟩ := Dn.Fiber.get_integer hT hR hR2 hy hvT hQ0 ht
  obtain ⟨C,hC'⟩ := origin hm0 hc' (by exact_mod_cast (hn.trans hLc.le)) hT hR hR2 hP hz
  exact hA.ne' (third_approx t T ⟨P+u,rfl⟩ ⟨P+v,rfl⟩ ⟨P,rfl⟩ (by linarith only [hT]) hx hy hz0 hD'
    R A B C hR' hR ⟨A,rfl⟩ ⟨B,rfl⟩ ⟨C,rfl⟩ hA' hB' hC')

end Dn.Fiber
end

/-! Source module Dn.Third -/
section
/-! Section 3 in the superpolynomial growth range. The effective constant
is independent of n. -/


namespace Dn
set_option maxHeartbeats 1000000

theorem third_explicit {n : ℤ} (hn : ¬Square n) (p : Quad) (hp : Valid n p)
    (hd : p.c^360 < p.d) : p.c ≤ (max 3000 |n| * p.b)^360 := by
  obtain ⟨a,b,c,d⟩ := p
  change c^360 < d at hd
  change c ≤ (max 3000 |n| * b)^360
  have ha : 0 < a := hp.pos
  have hab : a < b := hp.ab
  have hbc : b < c := hp.bc
  have hb := ha.trans hab
  have hc := hb.trans hbc
  let L := max 3000 |n| * b
  have hL : 3000 ≤ L := (le_max_left 3000 |n|).trans
    (le_mul_of_one_le_right (by have := abs_nonneg n; omega) (show 1 ≤ b from hb))
  have hnL : |n| ≤ L := (le_max_right 3000 |n|).trans
    (le_mul_of_one_le_right (by have := abs_nonneg n; omega) (show 1 ≤ b from hb))
  have hmul {u : ℤ} (hu : 0 < u) (hub : u ≤ b) : |u*n| ≤ L := by
    rw [abs_mul,abs_of_pos hu,mul_comm]
    exact mul_le_mul (le_max_right _ _) hub hu.le ((abs_nonneg n).trans (le_max_right _ _))
  have huv : |b*n-a*n| ≤ L := by
    rw [←sub_mul]
    exact hmul (sub_pos.mpr hab) (by omega)
  have hn0 := nonsquare_ne_zero hn
  have hm : 2 ≤ a*b :=
    (show 2 ≤ b by omega).trans (le_mul_of_one_le_left hb.le (show 1 ≤ a from ha))
  have hm' : a*b ≤ c^2 := by rw [sq]; exact mul_le_mul (by omega) hbc.le hb.le hc.le
  by_contra! hlarge
  apply Fiber.third_exclude hm hm' hL hlarge hd hnL (hmul hb le_rfl) (hmul ha hab.le) huv
    (mul_ne_zero hb.ne' hn0) (mul_ne_zero ha.ne' hn0)
    (fun h => hab.ne' (mul_right_cancel₀ hn0 h)) _ _ hp.scd
  · exact Dn.Fiber.square_prod b hp.sac hp.sad
  · rw [mul_comm a b]
    exact Dn.Fiber.square_prod a hp.sbc hp.sbd

theorem third_bound {n : ℤ} (hn : ¬Square n) :
    ∃ K : ℕ, ∀ p : Quad, Valid n p → p.c^K < p.d → p.c ≤ (max 3000 |n| * p.b)^K :=
  ⟨360,third_explicit hn⟩

end Dn
end

/-! Source module Dn.GrowingSeed -/
section
/-! Effective descent through four steps, with integral numerators. -/
namespace Dn.Growing
open Descent.Pell
set_option maxHeartbeats 2000000

variable {n p c s d x z : ℤ}

def E (n p c s x z d : ℤ) := seed n p c s (x,z) d
def W (p c s x z : ℤ) (i : ℕ) := (reduce p c s (x,z) i).2
def U (p c s x z : ℤ) (i : ℕ) := (reduce p c s (x,z) i).1

lemma adjacent (hs : s^2=p*c+n) (hx : x^2=p*d+n) (hz : z^2=c*d+n) (i : ℕ) :
    let f := E n p c s x z d
    n^2 * f i * f (i+2) =
      (n*f (i+1) - n^(i+2)*(p+c))^2 - 4*(n^(i+2))^2*s^2 ∧
    n^2 * f i + f (i+2) = 2*(n^(i+2)*(p+c)+(n+2*p*c)*f (i+1)) := by
  let f := E n p c s x z d
  let u := U p c s x z
  let w := W p c s x z
  have squares (j : ℕ) : (u j)^2=p*f j+n^(j+1) ∧ (w j)^2=c*f j+n^(j+1) :=
    seed_squares hs hx hz j
  have h0 : f (i+1) = n^(i+1)*(p+c)+(n+2*p*c)*f i-2*s*u i*w i := rfl
  have h1 : f (i+2) = n^(i+2)*(p+c)+(n+2*p*c)*f (i+1)-2*s*u (i+1)*w (i+1) := rfl
  have h2 : n^2*f i = n^(i+2)*(p+c)+(n+2*p*c)*f (i+1)+2*s*u (i+1)*w (i+1) := by
    rw [show u (i+1)=s*u i-p*w i from rfl,show w (i+1)=s*w i-c*u i from rfl]
    rw [pow_succ n (i+1)]
    linear_combination -(n+2*p*c)*h0 + 2*s^2*c*(squares i).1 + 2*s^2*p*(squares i).2 +
      (4*p*c*f i + 2*(p+c)*n^(i+1)-2*s*u i*w i)*hs
  change n^2*f i * f (i+2) = _ ∧ n^2*f i + f (i+2) = _
  constructor
  · rw [h2,h1,←sq_sub_sq, mul_pow, mul_pow, mul_pow, (squares (i+1)).1, (squares (i+1)).2,hs]
    change _ = (n*f (i+1) - n^(i+2)*(p+c))^2 - 4*(n^(i+2))^2*(p*c+n)
    ring
  · change _ = 2*(n^(i+2)*(p+c)+(n+2*p*c)*f (i+1))
    rw [h2,h1]; ring

lemma defect {b t y : ℤ}
    (hn : 0 < |n|) (hb0 : 0 < b) (hbc : b < c) (hcd : c < d)
    (hc : 4*|n| < c) (ht0 : 0 ≤ t) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (ht : t^2=b*c+n) (hy : y^2=b*d+n) (hz : z^2=c*d+n) :
    |n*(b+c+d)+2*b*c*d-2*t*y*z| * (b*c) ≤ 9*n^2*d := by
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  let P := n*(b+c+d)+2*b*c*d+2*t*y*z
  let M := n*(b+c+d)+2*b*c*d-2*t*y*z
  have hp : b*c*d ≤ P := by
    have h1 : |n*(b+c+d)| ≤ b*c*d := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ b+c+d by omega)]
      have h2 := mul_le_mul_of_nonneg_left (show b+c+d ≤ 3*d by omega) hn.le
      have h3 := mul_le_mul_of_nonneg_right (show 3*|n| ≤ c by omega) hd0.le
      have h4 := mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) (mul_pos hc0 hd0).le
      linarith only [h2,h3,h4]
    unfold P
    linarith only [neg_le_abs (n*(b+c+d)),h1,show 0 ≤ 2*t*y*z by positivity]
  have hq : |(b+c-d)^2-4*t^2| ≤ 9*d^2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (show |b+c-d| ≤ d by rw [abs_le]; omega) 2
    rw [sq_abs] at h1
    have h2 : b*c ≤ d*d := mul_le_mul (by omega) hcd.le hc0.le hd0.le
    have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) hd0.le
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (b+c-d),sq_nonneg t,ht,h1,h2,h3,
      le_abs_self n,hc,hcd]
  change |M| * (b*c) ≤ _
  apply le_of_mul_le_mul_right _ hd0
  calc
    |M| * (b*c) * d = |M| * (b*c*d) := by ring
    _ ≤ |M| * |P| := mul_le_mul_of_nonneg_left (hp.trans (le_abs_self P)) (abs_nonneg _)
    _ = n^2 * |(b+c-d)^2-4*t^2| := by
      rw [←abs_mul,Gap.defect_identity ht hy hz,abs_mul,abs_of_nonneg (sq_nonneg _)]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg n)]

def C (n N T : ℤ) := (|n|+2*|N| *T)^2+8*N^2*T^2

variable {N T A B D H K : ℤ}

lemma adjacent_bound (hn : n ≠ 0) (hp : 0 < p) (hpc : p < c)
    (hs : s^2=p*c+n) (hc : |n| < c) (_ht : 0 < T)
    (hb : |A| ≤ B) (hB : c ≤ T*B)
    (he : n^2 * D * H = (n*A-N*(p+c))^2-4*N^2*s^2) :
    |D| * |H| ≤ C n N T * B^2 := by
  have hc0 : 0 < c := by omega
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hb
  have h1 : |n*A-N*(p+c)| ≤ (|n|+2*|N| *T)*B := by
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul,abs_mul,abs_of_pos (show 0<p+c by omega)]
    linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg n),
      mul_le_mul_of_nonneg_left (show p+c ≤ 2*(T*B) by omega) (abs_nonneg N)]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h2
  have h3 : s^2 ≤ 2*T^2*B^2 := by
    linarith only [hs,mul_le_mul_of_nonneg_right hpc.le hc0.le,hc,
      le_abs_self n,show c ≤ c^2 by nlinarith only [hc0],pow_le_pow_left₀ hc0.le hB 2]
  rw [← abs_mul]
  have h4 : |D*H| ≤ |n^2*D*H| := by
    rw [mul_assoc,abs_mul (n^2)]
    exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs (pow_ne_zero 2 hn))
  apply h4.trans
  rw [he]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (show 0 ≤ 4*N^2*s^2 by positivity)]
  unfold C
  linarith only [h2,mul_le_mul_of_nonneg_left h3 (sq_nonneg N)]

lemma move (hK : 0 < K) (hA : A ≠ 0)
    (h1 : |A| *(p*c) ≤ K*|D|) (h2 : |D| *|H| ≤ B*A^2) :
    |H| *(p*c) ≤ K*B*|A| := by
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hA)
  rw [mul_assoc _ |A|,←sq, sq_abs]
  linarith only [mul_le_mul_of_nonneg_right h1 (abs_nonneg H),mul_le_mul_of_nonneg_left h2 hK.le]

lemma adjacent_lower (hn : n ≠ 0) (hN : |n| ≤ |N|)
    (hp : 0 < p) (hpc : 100*p < c)
    (hs : s^2=p*c+n) (hc : 100*|n| < c)
    (hA : 2*|A| ≤ c)
    (he : n^2 * D * H = (n*A-N*(p+c))^2-4*N^2*s^2) :
    c^2 ≤ 8*|D| *|H| := by
  have hn0 := abs_pos.mpr hn
  have hc0 : 0 < c := by omega
  have h1 : |N| *c ≤ 2*|n*A-N*(p+c)| := by
    have hu := abs_sub_abs_le_abs_sub (N*(p+c)) (n*A)
    rw [abs_sub_comm,abs_mul,abs_mul,abs_of_pos (show 0<p+c by omega)] at hu
    linarith only [hu,mul_le_mul_of_nonneg_right hN (abs_nonneg A),
      mul_le_mul_of_nonneg_left hA (abs_nonneg N),mul_pos (show 0 < |N| by omega) hp]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow,mul_pow,sq_abs,sq_abs] at h2
  have h3 : 100*s^2 ≤ 2*c^2 := by
    linarith only [hs,mul_le_mul_of_nonneg_right hpc.le hc0.le,hc,
      le_abs_self n,show c ≤ c^2 by nlinarith only [hc0]]
  have h4 : c^2*n^2 ≤ c^2*N^2 := by
    have hh := pow_le_pow_left₀ hn0.le hN 2
    rw [sq_abs,sq_abs] at hh
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg c)
  have h5 := le_abs_self (n^2*D*H)
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)] at h5
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hn)
  linarith only [h2,h4,h5,he,mul_le_mul_of_nonneg_left h3 (sq_nonneg N),show 0 ≤ N^2*c^2 by positivity]

lemma C_pos (hn : n ≠ 0) (N T : ℤ) (ht : 0 < T) : 0 < C n N T := by
  have := abs_pos.mpr hn
  unfold C
  positivity

lemma two_steps {L : ℤ} (hn : n ≠ 0) (hp : 0 < p) (hpc : p < c)
    (hs : s^2=p*c+n) (hc : 4*|n| < c)
    (hcd : c < d) (hd : c^3 ≤ d) (hp1 : C n (n^2) 1 < c)
    (hs0 : 0 ≤ s) (hx0 : 0 ≤ x) (hz0 : 0 ≤ z)
    (hx : x^2=p*d+n) (hz : z^2=c*d+n)
    (hL : L = (9*n^2)^2*C n (n^2) 1)
    (he : E n p c s x z d 2 ≠ 0) :
    |E n p c s x z d 2| * (p*c)^2 ≤ L*d ∧
      |E n p c s x z d 2| * (p*c) ≤ 9*n^2*C n (n^2) 1 * |E n p c s x z d 1| := by
  let f := E n p c s x z d
  have hn0 := abs_pos.mpr hn
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have h1 : |f 1| * (p*c) ≤ 9*n^2*d := by
    change |n^(0+1)*(p+c)+(n+2*p*c)*d-2*s*x*z| * (p*c) ≤ _
    rw [show n^(0+1)*(p+c)+(n+2*p*c)*d-2*s*x*z=n*(p+c+d)+2*p*c*d-2*s*x*z by ring]
    exact defect hn0 hp hpc hcd hc hs0 hx0 hz0 hs hx hz
  have h2 := (adjacent hs hx hz 0).1
  change n^2*d*f 2=(n*f 1-n^2*(p+c))^2-4*(n^2)^2*s^2 at h2
  have h3 {B : ℤ} := adjacent_bound hn hp hpc hs (show |n| < c by omega) (T:=1) (by decide) (A:=f 1) (B:=B) (N:=n^2) (D:=d) (H:=f 2)
  have hc1 : c ≤ |f 1| := by
    by_contra! h
    have hu := h3 h.le (le_of_eq (one_mul c).symm) h2
    rw [abs_of_pos hd0] at hu
    have h4 : 1 ≤ |f 2| := Int.one_le_abs he
    linarith only [mul_le_mul_of_nonneg_left h4 hd0.le,hu,hd,
      mul_lt_mul_of_pos_right hp1 (sq_pos_of_pos hc0)]
  have hu := h3 le_rfl (by simpa using hc1 : c ≤ 1*|f 1|) h2
  rw [sq_abs] at hu
  have hk : 0 < 9*n^2 := by positivity
  have h4 := move (p:=p) (c:=c) hk (abs_pos.mp (hc0.trans_le hc1)) (by simpa only [abs_of_pos hd0] using h1) hu
  refine ⟨?_,h4⟩
  subst L
  change |f 2| * (p*c)^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right h4 (mul_pos hp hc0).le,
    mul_le_mul_of_nonneg_left h1 (mul_pos hk (C_pos hn (n^2) 1 (by decide))).le]

def L (n : ℤ) := (9*n^2)^2*C n (n^2) 1
def J (n T : ℤ) := 9*n^2*C n (n^2) 1*C n (n^3) T
def lim (n T : ℤ) :=
  max (C n (n^2) 1) (max (2*J n T*L n) (T*C n (n^4) 1*J n T))

lemma high_steps (hn : n ≠ 0) (hp : 0 < p) (hpc : 100*p < c)
    (hs : s^2=p*c+n) (hc : 100*|n| < c) (ht : 0 < T)
    (hcd : c < d) (hd : c^3 ≤ d) (hu : d ≤ c^4)
    (hp1 : lim n T < p)
    (hs0 : 0 ≤ s) (hx0 : 0 ≤ x) (hz0 : 0 ≤ z)
    (hx : x^2=p*d+n) (hz : z^2=c*d+n)
    (h2 : c ≤ T*|E n p c s x z d 2|) :
    let f := E n p c s x z d
    2*|f 3| ≤ c ∧
    (f 3=0 ∨ T*|f 4| < c ∧ c^2 ≤ 8*|f 2| *|f 4|) := by
  let f := E n p c s x z d
  have hn0 := abs_pos.mpr hn
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have hpc' : p < c := by omega
  simp only [lim,max_lt_iff] at hp1
  have h2' : f 2 ≠ 0 := by
    intro he
    change c ≤ T*|f 2| at h2
    rw [he,abs_zero,mul_zero] at h2
    omega
  obtain ⟨h12,h21⟩ := two_steps hn hp hpc' hs (by omega) hcd hd (hp1.1.trans hpc') hs0 hx0 hz0 hx hz (L:=L n) rfl h2'
  have k1 : 0 < 9*n^2 := by positivity
  have k2 := C_pos hn (n^2) 1 (by decide)
  have k3 := C_pos hn (n^3) T ht
  have k4 := C_pos hn (n^4) 1 (by decide)
  have kJ : 0 < J n T := mul_pos (mul_pos k1 k2) k3
  have h23 : |f 3| * (p*c) ≤ J n T * |f 2| := by
    have hh := adjacent_bound hn hp hpc' hs (show |n| < c by omega) ht le_rfl h2
      (adjacent hs hx hz 1).1
    rw [sq_abs] at hh
    exact move (mul_pos k1 k2) h2' h21 hh
  change |f 2| * (p*c)^2 ≤ L n*d at h12
  have kL : 0 < L n := mul_pos (sq_pos_of_pos k1) k2
  have h3 : 2*|f 3| ≤ c := by
    have h3' : |f 3| * p^3 ≤ J n T*L n*c := by
      apply le_of_mul_le_mul_right _ (show 0 < c^3 by positivity)
      linarith only [mul_le_mul_of_nonneg_right h23 (sq_nonneg (p*c)),
        mul_le_mul_of_nonneg_left h12 kJ.le,mul_le_mul_of_nonneg_left hu (mul_pos kJ kL).le]
    apply le_of_mul_le_mul_right _ (show 0 < p^3 by positivity)
    have hpow : p ≤ p^3 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ p by omega) (show 1≤3 by decide)
    linarith only [h3',mul_le_mul_of_nonneg_right (hp1.2.1.le.trans hpow) hc0.le]
  refine ⟨h3,?_⟩
  by_cases hh : f 3 = 0
  · exact Or.inl hh
  have hadj := (adjacent hs hx hz 2).1
  change n^2*f 2*f 4=(n*f 3-n^4*(p+c))^2-4*(n^4)^2*s^2 at hadj
  have hN : |n| ≤ |n^4| := by
    rw [abs_pow]
    simpa using pow_le_pow_right₀ (Int.one_le_abs hn) (show 1 ≤ 4 by decide)
  refine Or.inr ⟨?_,adjacent_lower hn hN hp hpc hs hc h3 hadj⟩
  have h4 := adjacent_bound hn hp hpc' hs (show |n| < c by omega) (T:=1) (by decide)
    (show |f 3| ≤ c by omega) (by simp) hadj
  have hp2 : p*c ≤ J n T*|f 2| := by
    exact (le_mul_of_one_le_left (mul_pos hp hc0).le (Int.one_le_abs hh)).trans h23
  apply lt_of_mul_lt_mul_left _ (mul_pos hp hc0).le
  linarith only [mul_le_mul_of_nonneg_right hp2 (show 0 ≤ T*|f 4| by positivity),
    mul_le_mul_of_nonneg_left h4 (mul_pos ht kJ).le,
    mul_lt_mul_of_pos_right hp1.2.2 (sq_pos_of_pos hc0)]

end Dn.Growing
end

/-! Source module Dn.SeedDescent -/
section
/-! A bounded Pell reduction for every polynomial upper bound on d.

The integral numerator of an even seed is requested to be smaller than c/T.
As long as neither stopping event occurs, every step contracts by a factor
at least c. A small nonzero odd seed would force the next even seed to be
small, by the product identity for adjacent seeds. -/

namespace Dn.Growing
set_option maxHeartbeats 1500000

variable {n p c s d x z T : ℤ} {M : ℕ}

/-- An explicit loss in the ratio of successive seed numerators. -/
def descentCost (n T : ℤ) : ℕ → ℤ
  | 0 => 9*n^2
  | i+1 => descentCost n T i * C n (n^(i+2)) T

lemma descentCost_pos (hn : n ≠ 0) (ht : 0 < T) (i : ℕ) :
    0 < descentCost n T i := by
  induction i with
  | zero => rw [descentCost]; positivity
  | succ i ih => rw [descentCost]; exact mul_pos ih (C_pos hn _ T ht)

lemma descentCost_mono (hn : n ≠ 0) (ht : 0 < T) :
    Monotone (descentCost n T) := by
  refine monotone_nat_of_le_succ (fun i => ?_)
  rw [descentCost]
  exact le_mul_of_one_le_right (descentCost_pos hn ht i).le (C_pos hn _ T ht)

private lemma next_large {D A H K N : ℤ} (hn : n ≠ 0) (ht : 0 < T)
    (hp : 0 < p) (hpc : p < c) (hs : s^2=p*c+n) (hc : |n| < c)
    (hk : 0 < K) (hpK : T*(K*C n N T) < p)
    (he : n^2 * D * H = (n*A-N*(p+c))^2-4*N^2*s^2)
    (hA : A ≠ 0) (hD : |A| *(p*c) ≤ K*|D|) (hH : c ≤ T*|H|) :
    c ≤ T*|A| := by
  have hc0 : 0 < c := by omega
  by_contra! hsmall
  have hh : |A| ≤ c :=
    (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ T from ht)).trans hsmall.le
  have hcd := le_mul_of_one_le_left hc0.le (show 1 ≤ T from ht)
  have hv := adjacent_bound hn hp hpc hs hc ht hh hcd he
  have hu := (le_mul_of_one_le_left (mul_pos hp hc0).le (Int.one_le_abs hA)).trans hD
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ T*|H| by positivity),
    mul_le_mul_of_nonneg_left hH (mul_pos hp hc0).le,
    mul_le_mul_of_nonneg_left hv (mul_pos ht hk).le,
    mul_lt_mul_of_pos_right hpK (sq_pos_of_pos hc0)]

/-- Section 5, reduction of a pair. This works even for p comparable to c
and needs only d > c on the lower side. All seed values are unnormalised. -/
theorem seed_descent (hn : n ≠ 0) (ht : 0 < T)
    (hp : 0 < p) (hpc : p < c) (hc : 4*|n| < c)
    (hcd : c < d) (hu : d ≤ c^M) (hpM : T*descentCost n T M < p)
    (hs0 : 0 ≤ s) (hx0 : 0 ≤ x) (hz0 : 0 ≤ z)
    (hs : s^2=p*c+n) (hx : x^2=p*d+n) (hz : z^2=c*d+n) :
    let f := E n p c s x z d
    ∃ j : ℕ, 0 < j ∧ j ≤ M+1 ∧
      ((Odd j ∧ f j=0) ∨ (Even j ∧ T*|f j| < c)) := by
  intro f
  have hn0 := abs_pos.mpr hn
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have hp0 (i : ℕ) (hi : i ≤ M) : T*descentCost n T i < p :=
    (mul_le_mul_of_nonneg_left (descentCost_mono hn ht hi) ht.le).trans_lt hpM
  by_contra hnone
  have nonzero (i : ℕ) (hi : 0 < i) (hi' : i ≤ M+1) : f i ≠ 0 := by
    intro he
    apply hnone
    refine ⟨i,hi,hi',?_⟩
    rcases Nat.even_or_odd i with h|h
    · exact Or.inr ⟨h,by rw [he,abs_zero,mul_zero]; exact hc0⟩
    · exact Or.inl ⟨h,he⟩
  have big (i : ℕ) (hi : 0 < i) (hi' : i ≤ M+1) (he : Even i) : c ≤ T*|f i| :=
    le_of_not_gt (fun hm => hnone ⟨i,hi,hi',Or.inr ⟨he,hm⟩⟩)
  have decrease (i : ℕ) (hi : i ≤ M) :
      |f (i+1)| *(p*c) ≤ descentCost n T i * |f i| := by
    induction i with
    | zero =>
      change |n^(0+1)*(p+c)+(n+2*p*c)*d-2*s*x*z| * (p*c) ≤ 9*n^2*|d|
      rw [show n^(0+1)*(p+c)+(n+2*p*c)*d-2*s*x*z=n*(p+c+d)+2*p*c*d-2*s*x*z by ring,
        abs_of_pos hd0]
      exact defect hn0 hp hpc hcd hc hs0 hx0 hz0 hs hx hz
    | succ i ih =>
      have hprev := ih (by omega)
      have hne := nonzero (i+1) (by omega) (by omega)
      have hadj := (adjacent hs hx hz i).1
      have hsize : c ≤ T*|f (i+1)| := by
        rcases Nat.even_or_odd (i+1) with he|ho
        · exact big _ (by omega) (by omega) he
        · have hev : Even (i+2) := by
            obtain ⟨k,hk⟩ := ho
            exact ⟨k+1,by omega⟩
          exact next_large hn ht hp hpc hs (by omega) (descentCost_pos hn ht i)
            (hp0 (i+1) hi) hadj hne hprev (big _ (by omega) (by omega) hev)
      have hprod := adjacent_bound hn hp hpc hs (by omega) ht le_rfl hsize hadj
      rw [sq_abs] at hprod
      exact move (descentCost_pos hn ht i) hne hprev hprod
  have shrink (i : ℕ) (hi : i ≤ M+1) : |f i| *c^i ≤ d := by
    induction i with
    | zero =>
      change |d| *c^0 ≤ d
      rw [abs_of_pos hd0,pow_zero,mul_one]
    | succ i ih =>
      have hi' : i ≤ M := by omega
      have hpcost := (le_mul_of_one_le_left (descentCost_pos hn ht i).le
        (show 1 ≤ T from ht)).trans (hp0 i hi').le
      have hstep : |f (i+1)| *c ≤ |f i| := by
        apply le_of_mul_le_mul_left _ hp
        linarith only [decrease i hi',mul_le_mul_of_nonneg_right hpcost (abs_nonneg (f i))]
      rw [pow_succ',←mul_assoc]
      exact (mul_le_mul_of_nonneg_right hstep (pow_pos hc0 i).le).trans (ih (by omega))
  have hl := (le_mul_of_one_le_left (pow_pos hc0 (M+1)).le
    (Int.one_le_abs (nonzero (M+1) (by omega) le_rfl))).trans (shrink (M+1) le_rfl)
  have hgt : c^M < c^(M+1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos hc0 M) (by omega)
  exact hgt.not_le (hl.trans hu)

end Dn.Growing
end

/-! Source module Dn.GrowingPair -/
section
/-! Matching two small reductions modulo c. -/
namespace Dn.Growing
open Descent.Pell
set_option maxHeartbeats 1500000
variable {n p c s d x z q y t r : ℤ}

lemma mod2 (hs : s^2=p*c+n) :
    W p c s x z 2 = n*z-2*c*(s*x-p*z) := by
  change s*(s*z-c*x)-c*(s*x-p*z)=_
  linear_combination z*hs

lemma recover (hs : s^2=p*c+n) :
    n^2*z=(n+2*p*c)*W p c s x z 2+2*c*s*U p c s x z 2 := by
  have hh := congrArg Prod.snd (inverse hs (x,z))
  change (step n p c s (run n p c (-s) (x,z) 1)).2=n^2*z at hh
  rw [← reduce_even hs (x,z) 1] at hh
  exact (hh.symm :
    n^2*z=2*c*s*U p c s x z 2+(n+2*p*c)*W p c s x z 2).trans (add_comm _ _)

lemma mod4 (hs : s^2=p*c+n) : c ∣ W p c s x z 4-n^2*z := by
  have h : W p c s x z 4 = n*W p c s x z 2-2*c*(s*U p c s x z 2-p*W p c s x z 2) :=
    mod2 hs
  refine ⟨-2*n*(s*x-p*z)-2*(s*U p c s x z 2-p*W p c s x z 2),?_⟩
  linear_combination h+n*mod2 (x:=x) (z:=z) hs

lemma mixed_aux {σ τ : ℤ}
    (hn : n ≠ 0) (hp : 100*|n| < p) (hq : 0 < q)
    (hpc : p < c) (hqc : q < c)
    (hs : s^2=p*c+n) (ht : t^2=q*c+n) (hr : r^2=p*q+n)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hr0 : 0 ≤ r)
    (hσ : σ^2=1) (hτ : τ^2=1)
    (he : (4*p-2*q)*s+σ*(4*p*c+3*n)=2*τ*r*t) : False := by
  have hn0 := abs_pos.mpr hn
  have hp0 : 0 < p := by omega
  have hc : 0 < c := by omega
  have hs1 : 0 < s := by
    have hu := mul_le_mul_of_nonneg_right (show 1 ≤ p by omega) hc.le
    have hpos : 0 < s^2 := by linarith only [hu,hs,neg_le_abs n,hpc,hp,hn0]
    exact lt_of_le_of_ne hs0 (fun h => by rw [←h] at hpos; norm_num at hpos)
  have he1 : (r*t-q*s)*(r*t+q*s) = n*(q*(p+c-q)+n) := by
    rw [mul_comm (_-_),←sq_sub_sq,mul_pow,mul_pow,hr,ht,hs]; ring
  have hsmall : |r*t-q*s| * s ≤ 3*|n| * c := by
    apply le_of_mul_le_mul_left _ hq
    have h0 : |q*(p+c-q)+n| ≤ 3*q*c := by
      rw [abs_le]
      constructor <;> linarith only [mul_le_mul_of_nonneg_left (show 0 ≤ p+c-q by omega) hq.le,
        mul_le_mul_of_nonneg_left (show p+c-q ≤ 2*c by omega) hq.le,
        mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) hc.le,le_abs_self n,neg_le_abs n,
        hp,hpc,hn0]
    calc
      _ = |r*t-q*s| * (q*s) := by ring
      _ ≤ |r*t-q*s| * |r*t+q*s| := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (le_add_of_nonneg_left (mul_nonneg hr0 ht0)).trans (le_abs_self _)
      _ = |n| * |q*(p+c-q)+n| := by rw [←abs_mul,he1,abs_mul]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h0 hn0.le]
  let V := 2*p-q-τ*q+2*σ*s
  have hV : V*(2*s)=2*τ*(r*t-q*s)+σ*n := by
    unfold V
    linear_combination he+4*σ*hs
  have hu : |σ| = 1 := by nlinarith only [hσ,sq_abs σ,abs_nonneg σ]
  have hv : |τ| = 1 := by nlinarith only [hτ,sq_abs τ,abs_nonneg τ]
  have hV0 : V = 0 := by
    by_contra hv0
    have hh := le_mul_of_one_le_left (show 0 ≤ 2*s by omega) (Int.one_le_abs hv0)
    rw [←abs_of_pos (show 0 < 2*s by omega),←abs_mul,hV] at hh
    have hh' := hh.trans (abs_add_le _ _)
    rw [abs_mul (2*τ),abs_mul 2 τ,abs_mul σ n,hu,hv,abs_of_pos (show (0:ℤ)<2 by decide),
      abs_of_pos (show 0 < 2*s by omega)] at hh'
    have hsc : s ≤ 2*c := by
      by_contra! h
      linarith only [hs,mul_le_mul_of_nonneg_right hpc.le hc.le,le_abs_self n,hpc,hp,hn0,
        pow_le_pow_left₀ (show 0 ≤ 2*c by omega) h.le 2,show c ≤ c^2 by nlinarith only [hc]]
    linarith only [mul_le_mul_of_nonneg_right hh' hs0,hsmall,hs,
      mul_lt_mul_of_pos_right hp hc,mul_le_mul_of_nonneg_left hsc hn0.le,
      mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) hn0.le,neg_le_abs n,hn0]
  have he2 : q=p+σ*s := by
    unfold V at hV0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show τ^2=(1:ℤ)^2 by simpa using hτ) with h|h
    · rw [h] at hV0
      linarith only [hV0]
    rw [h] at hV0
    have h0 : σ*s= -p := by linarith only [hV0]
    have hsq := congrArg (fun i : ℤ => i^2) h0
    dsimp at hsq
    rw [mul_pow,hσ] at hsq
    linarith only [hs,hsq,mul_le_mul_of_nonneg_left (show p+1 ≤ c by omega) hp0.le,
      hp,hn0,neg_le_abs n]
  have htau : τ=1 := by
    apply mul_right_cancel₀ hq.ne'
    unfold V at hV0
    linarith only [hV0,he2]
  rw [htau,hV0] at hV
  have h4 : 2*r*t=2*q*s-σ*n := by linarith only [hV]
  have h5 := congrArg (fun i : ℤ => i^2) h4
  dsimp at h5
  rw [mul_pow,mul_pow,ht,hr] at h5
  have h6 : n*(4*q*c+3*n)=0 := by
    linear_combination h5 + n^2*hσ + 4*q^2*hs + 4*q*n*he2
  have h7 := (mul_eq_zero.mp h6).resolve_left hn
  linarith only [h7,mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) hc.le,neg_le_abs n,hp,hpc,hn0]


def OddRoot (n p c s x z w : ℤ) : Prop :=
  ∃ α β : ℤ, α^2=1 ∧ β^2=1 ∧ w=n^2*α*s ∧
    W p c s x z 2=n*(α*s+β*c) ∧ U p c s x z 2=n*(β*s+α*p)

lemma signs {a b : ℤ} (h : a^2=b^2) : ∃ t : ℤ, t^2=1 ∧ a=t*b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact ⟨1,by decide,by simpa using h⟩
  · exact ⟨-1,by decide,by simpa using h⟩

lemma odd_root (hn : n ≠ 0) (hs : s^2=p*c+n) (hx : x^2=p*d+n) (hz : z^2=c*d+n)
    (he : E n p c s x z d 3=0) :
    ∃ w, OddRoot n p c s x z w := by
  have hh := seed_squares hs hx hz 3
  change (U p c s x z 3)^2 = p*E n p c s x z d 3+n^4 ∧
    (W p c s x z 3)^2 = c*E n p c s x z d 3+n^4 at hh
  rw [he,mul_zero,mul_zero,zero_add,show n^4=(n^2)^2 by ring] at hh
  obtain ⟨α,hα,hwa⟩ := signs hh.2
  obtain ⟨β,hβ,hub⟩ := signs hh.1
  change s*W p c s x z 2-c*U p c s x z 2=α*n^2 at hwa
  change s*U p c s x z 2-p*W p c s x z 2=β*n^2 at hub
  refine ⟨_,α,β,hα,hβ,rfl,?_,?_⟩ <;> apply mul_left_cancel₀ hn
  · linear_combination s*hwa+c*hub-W p c s x z 2*hs
  · linear_combination s*hub+p*hwa-U p c s x z 2*hs

lemma mixed {w : ℤ}
    (hn : n ≠ 0) (hp : 100*|n| < p) (hq : 0 < q)
    (hpc : p < c) (hqc : q < c)
    (hs : s^2=p*c+n) (ht : t^2=q*c+n) (hr : r^2=p*q+n)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hr0 : 0 ≤ r)
    (hy : y^2=q*d+n) (hz : z^2=c*d+n)
    (ho : OddRoot n p c s x z w) (he : w=n*W q c t y z 2) : False := by
  obtain ⟨α,β,hα,hβ,hw,hw2,hu2⟩ := ho
  have hwq : W q c t y z 2=n*α*s := mul_left_cancel₀ hn (by linear_combination hw-he)
  have hh := seed_squares ht hy hz 2
  let e := E n q c t y z d 2
  change (U q c t y z 2)^2=q*e+n^3 ∧ (W q c t y z 2)^2=c*e+n^3 at hh
  have hc : 0 < c := by omega
  have he' : e=n^2*p := by
    apply mul_right_cancel₀ hc.ne'
    have h2 := hh.2
    rw [hwq,mul_pow,mul_pow,hα,hs] at h2
    linear_combination -h2
  have hu : (U q c t y z 2)^2=(n*r)^2 := by
    rw [hh.1,he',mul_pow,hr]; ring
  obtain ⟨γ,hγ,huq⟩ := signs hu
  apply mixed_aux hn hp hq hpc hqc hs ht hr hs0 ht0 hr0
    (σ:=α*β) (τ:=α*γ) (by rw [mul_pow,hα,hβ]; norm_num) (by rw [mul_pow,hα,hγ]; norm_num)
  have ha1 := recover (x:=x) (z:=z) hs
  have ha2 := recover (x:=y) (z:=z) ht
  rw [hw2,hu2] at ha1
  rw [hwq,huq] at ha2
  apply mul_left_cancel₀ (mul_ne_zero hn hc.ne')
  linear_combination -α*ha1 + α*ha2 - 2*α*β*n*c*hs -
    n*c*(4*p-2*q)*s*hα

lemma same_two
    (hn : ¬Square n) (hp : 0 < p) (hpq : p < q) (hqc : q < c) (hcd : c < d)
    (hs : s^2=p*c+n) (ht : t^2=q*c+n) (hr : r^2=p*q+n)
    (hx : x^2=p*d+n) (hy : y^2=q*d+n) (hz : z^2=c*d+n)
    (he : n*W p c s x z 2=n*W q c t y z 2) : False := by
  have hn' : ¬IsSquare n := by
    rintro ⟨v,hv⟩
    exact hn ⟨v,by rw [sq,←hv]⟩
  have h0 := mul_left_cancel₀ (nonsquare_ne_zero hn) he
  rw [mod2 hs,mod2 ht] at h0
  have aux {a b k : ℤ} (hb : b^2=a*c+n) (hk : k^2=a*d+n) :
      a*(2*z*(b*k-a*z)-n*(c+d-a)) = n^2-(b*k-a*z)^2 := by
    linear_combination k^2*hb+(a*c+n)*hk-a^2*hz
  apply Gap.errors_ne hn' hp hpq hqc hcd hr (aux hs hx) (aux ht hy)
  apply mul_left_cancel₀ (show (2:ℤ)*c ≠ 0 by omega)
  linear_combination -h0

end Dn.Growing
end

/-! Source module Dn.SeedDescentCongruence -/
section
/-! Section 5 with a common denominator for all bounded indices. The signs
are included in the integer coordinates, so the index itself is unsigned. -/

namespace Dn.Growing
open Descent.Pell
set_option maxHeartbeats 1500000

variable {n p c s d x z w u r : ℤ} {k m : ℕ}

/-- After division by n^(2m+1), the right-hand expansion for z reads
w/n^m + c r/n^(m+1), up to a multiple of c² with bounded denominator. -/
def SecondResidue (n c z w r : ℤ) (m : ℕ) : Prop :=
  c^2 ∣ n^m * (n^(m+1)*z-n*w-c*r)

def evenTerm (p s w u : ℤ) (k : ℕ) : ℤ := 2*((k:ℤ)^2*p*w+k*s*u)
def oddTerm (n p w β : ℤ) (k m : ℕ) : ℤ :=
  2*k*(k+1:ℤ)*p*w+(2*k+1:ℤ)*β*n^(m+1)

private lemma W_first (hs : s^2=p*c+n) (x z : ℤ) (k : ℕ) :
    c ∣ W p c s x z (2*k)-n^k*z := by
  unfold W
  rw [reduce_even hs]
  induction k with
  | zero => simp [run]
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    let v := run n p c (-s) (x,z) k
    rw [run,pow_succ]
    refine ⟨n*q-2*s*v.1+2*p*v.2,?_⟩
    dsimp [v,step]
    linear_combination n*hq

lemma scaled_residue (hs : s^2=p*c+n) (hk : k ≤ m)
    (hw : w=n^(m-k)*W p c s x z (2*k))
    (hu : u=n^(m-k)*U p c s x z (2*k)) :
    c ∣ w-n^m*z ∧ SecondResidue n c z w (evenTerm p s w u k) m := by
  have hn : n^m=n^(m-k)*n^k := by rw [←pow_add,Nat.sub_add_cancel hk]
  constructor
  · obtain ⟨q,hq⟩ := W_first hs x z k
    refine ⟨n^(m-k)*q,?_⟩
    rw [hw,hn]
    linear_combination n^(m-k)*hq
  · have hinv := congrArg Prod.snd (inverse_run hs (x,z) k)
    rw [← reduce_even hs] at hinv
    change (run n p c s (U p c s x z (2*k),W p c s x z (2*k)) k).2 = n^(2*k)*z at hinv
    obtain ⟨q,hq⟩ := even_expansion hs (U p c s x z (2*k)) (W p c s x z (2*k)) k
    rw [hinv,show n^(2*k)=(n^k)^2 by rw [← pow_mul,Nat.mul_comm]] at hq
    unfold SecondResidue evenTerm
    refine ⟨(n^(m-k))^2*q,?_⟩
    rw [hw,hu,pow_succ n m,hn]
    linear_combination (n^(m-k))^2*hq

/-- The two sign choices one step before an odd zero seed. -/
lemma odd_coordinates (hn : n ≠ 0) (hs : s^2=p*c+n) (hx : x^2=p*d+n)
    (hz : z^2=c*d+n) (he : E n p c s x z d (2*k+1)=0) :
    ∃ α β : ℤ, α^2=1 ∧ β^2=1 ∧
      W p c s x z (2*k)=n^k*(α*s+β*c) ∧ U p c s x z (2*k)=n^k*(β*s+α*p) := by
  have hh := seed_squares hs hx hz (2*k+1)
  change (U p c s x z (2*k+1))^2 = p*E n p c s x z d (2*k+1)+n^(2*k+1+1) ∧
    (W p c s x z (2*k+1))^2 = c*E n p c s x z d (2*k+1)+n^(2*k+1+1) at hh
  have hp : n^(2*k+1+1)=(n^(k+1))^2 := by rw [←pow_mul,show 2*k+1+1=(k+1)*2 by omega]
  rw [he,mul_zero,mul_zero,zero_add,hp] at hh
  obtain ⟨α,hα,hwa⟩ := signs hh.2
  obtain ⟨β,hβ,hub⟩ := signs hh.1
  change s*W p c s x z (2*k)-c*U p c s x z (2*k)=α*n^(k+1) at hwa
  change s*U p c s x z (2*k)-p*W p c s x z (2*k)=β*n^(k+1) at hub
  rw [pow_succ] at hwa hub
  refine ⟨α,β,hα,hβ,?_,?_⟩ <;> apply mul_left_cancel₀ hn
  · linear_combination s*hwa+c*hub-W p c s x z (2*k)*hs
  · linear_combination s*hub+p*hwa-U p c s x z (2*k)*hs

lemma odd_residue {α β : ℤ} (hs : s^2=p*c+n) (hk : k ≤ m)
    (hw : W p c s x z (2*k)=n^k*(α*s+β*c))
    (hu : U p c s x z (2*k)=n^k*(β*s+α*p))
    (hw' : w=n^m*α*s) :
    c ∣ w-n^m*z ∧ SecondResidue n c z w (oddTerm n p w β k m) m := by
  have hn : n^m=n^(m-k)*n^k := by rw [←pow_add,Nat.sub_add_cancel hk]
  have hw0 : n^m*(α*s+β*c) = n^(m-k)*W p c s x z (2*k) := by rw [hn,hw]; ring
  have hu0 : n^m*(β*s+α*p) = n^(m-k)*U p c s x z (2*k) := by rw [hn,hu]; ring
  obtain ⟨⟨q,hq⟩,⟨r,hr⟩⟩ := scaled_residue hs hk hw0 hu0
  rw [hw']
  refine ⟨⟨q-n^m*β,by linear_combination hq⟩,?_⟩
  unfold SecondResidue oddTerm
  unfold evenTerm at hr
  rw [pow_succ n m] at hr ⊢
  refine ⟨r + 2*(k:ℤ)*(k+1)*p*β*(n^m)^2,?_⟩
  linear_combination hr + 2*(k:ℤ)*c*β*(n^m)^2*hs

lemma SecondResidue.match_mod {r' : ℤ} (hc : 0 < c)
    (h : SecondResidue n c z w r m) (h' : SecondResidue n c z w r' m) :
    c ∣ n^m*(r-r') := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨q',hq'⟩ := h'
  refine ⟨q'-q,?_⟩
  apply mul_left_cancel₀ hc.ne'
  linear_combination hq' - hq

end Dn.Growing
end

/-! Source module Dn.SeedDescentPair -/
section
/-! Common-denominator form of the reduction for two pairs. All coordinates
are integers. The seed e represents e / n^(2m), and w and u represent their
values divided by n^m. Signs are retained in w and u. -/
namespace Dn.Growing
open Descent.Pell
set_option maxHeartbeats 1500000

variable {n p c s d x z T w e r : ℤ} {k m M : ℕ}

def scaledCut (n T : ℤ) (m : ℕ) := T*(n^m)^2

def descentThreshold (n T : ℤ) (M : ℕ) :=
  scaledCut n T (M+1) * descentCost n (scaledCut n T (M+1)) M

def EvenReduction (n p c s d x z w e r : ℤ) (m : ℕ) : Prop :=
  ∃ (k : ℕ) (u : ℤ), 0 < k ∧ 2*k ≤ m ∧
    u^2=p*e+n^(2*m+1) ∧ r=evenTerm p s w u k ∧
    e=(n^(m-k))^2*E n p c s x z d (2*k) ∧
    w=n^(m-k)*W p c s x z (2*k) ∧ u=n^(m-k)*U p c s x z (2*k)

def OddReduction (n p c s d x z w e r : ℤ) (m : ℕ) : Prop :=
  ∃ (k : ℕ) (α β : ℤ), 2*k+1 ≤ m ∧
    α^2=1 ∧ β^2=1 ∧ e=(n^m)^2*p ∧ w=n^m*α*s ∧ r=oddTerm n p w β k m ∧
    E n p c s x z d (2*k+1)=0 ∧
    W p c s x z (2*k)=n^k*(α*s+β*c) ∧ U p c s x z (2*k)=n^k*(β*s+α*p)

structure ReducedSeed (n p c s d x z T w e r : ℤ) (m : ℕ) : Prop where
  pos : 0 < e
  small : T*e < c
  low : 2*|w| < c
  sq : w^2=c*e+n^(2*m+1)
  first : c ∣ w-n^m*z
  second : SecondResidue n c z w r m
  shape : EvenReduction n p c s d x z w e r m ∨ OddReduction n p c s d x z w e r m

private lemma scaled_square {v j : ℤ} (hk : k ≤ m)
    (hs : v^2=p*j+n^(2*k+1)) :
    (n^(m-k)*v)^2=p*((n^(m-k))^2*j)+n^(2*m+1) := by
  have he : n^(2*m+1)=(n^(m-k))^2*n^(2*k+1) := by
    rw [←pow_mul,←pow_add,show (m-k)*2+(2*k+1)=2*m+1 by omega]
  rw [mul_pow,hs,he]
  ring

private lemma seed_small {N : ℤ} (ht : 8 ≤ T) (hc : 4*|N| < c)
    (he : e ≠ 0) (hs : w^2=c*e+N) (hb : T*|e| < c) :
    0 < e ∧ T*e < c ∧ 2*|w| < c := by
  have hc0 : 0 < c := by have := abs_nonneg N; omega
  have he0 : 0 < e := by
    by_contra! h
    have he' : e ≤ -1 := by omega
    linarith only [hs,mul_le_mul_of_nonneg_left he' hc0.le,le_abs_self N,
      hc,sq_nonneg w,abs_nonneg N]
  rw [abs_of_pos he0] at hb
  have h8 : 8*e < c := (mul_le_mul_of_nonneg_right ht he0.le).trans_lt hb
  have hc2 : 2*c ≤ c^2 := by nlinarith only [show 2 ≤ c by omega]
  refine ⟨he0,hb,?_⟩
  by_contra! h
  have h1 := pow_le_pow_left₀ hc0.le h 2
  rw [mul_pow,sq_abs] at h1
  linarith only [h1,hs,hc,le_abs_self N,mul_lt_mul_of_pos_left h8 hc0,hc2]

private lemma even_reduction (hn : ¬Square n) (ht : 8 ≤ T)
    (hc : 4*|n^(2*m+1)| < c)
    (hs : s^2=p*c+n) (hx : x^2=p*d+n) (hz : z^2=c*d+n)
    (hk : 0 < k) (hm : 2*k ≤ m)
    (hb : scaledCut n T m * |E n p c s x z d (2*k)| < c) :
    ∃ w e r : ℤ, ReducedSeed n p c s d x z T w e r m := by
  let f := E n p c s x z d (2*k)
  let w := n^(m-k)*W p c s x z (2*k)
  let u := n^(m-k)*U p c s x z (2*k)
  let e := (n^(m-k))^2*f
  have hn0 := nonsquare_ne_zero hn
  have hk' : k ≤ m := by omega
  have he : e ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (pow_ne_zero _ hn0)) (even_seed_nonzero hn hs hx hz k)
  have he' : T*|e| < c := by
    have hpow : (n^(m-k))^2 ≤ (n^m)^2 := by
      have hh := pow_le_pow_left₀ (pow_nonneg (abs_nonneg n) (m-k))
        (pow_le_pow_right₀ (Int.one_le_abs hn0) (Nat.sub_le m k)) 2
      rwa [← abs_pow n (m-k),← abs_pow n m,sq_abs,sq_abs] at hh
    unfold e
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ T by omega)) (abs_nonneg f)).trans_lt hb
  have hh := seed_squares hs hx hz (2*k)
  have hw : w^2=c*e+n^(2*m+1) := scaled_square hk' hh.2
  have hu : u^2=p*e+n^(2*m+1) := scaled_square hk' hh.1
  obtain ⟨hp,hb',hl⟩ := seed_small ht hc he hw he'
  have hr := scaled_residue (w:=w) (u:=u) (x:=x) (z:=z) hs hk' rfl rfl
  exact ⟨w,e,evenTerm p s w u k,hp,hb',hl,hw,hr.1,hr.2,
    Or.inl ⟨k,u,hk,hm,hu,rfl,rfl,rfl,rfl⟩⟩

private lemma odd_reduction (hn : n ≠ 0) (ht : 8 ≤ T) (hp : 0 < p)
    (hc : 4*|n^(2*m+1)| < c) (hpc : scaledCut n T m*p < c)
    (hs : s^2=p*c+n) (hx : x^2=p*d+n) (hz : z^2=c*d+n)
    (hm : 2*k+1 ≤ m) (he : E n p c s x z d (2*k+1)=0) :
    ∃ w e r : ℤ, ReducedSeed n p c s d x z T w e r m := by
  obtain ⟨α,β,hα,hβ,hw,hu⟩ := odd_coordinates hn hs hx hz he
  let w := n^m*α*s
  let e := (n^m)^2*p
  have hw' : w^2=c*e+n^(2*m+1) := by
    unfold w e
    rw [mul_pow,mul_pow,hα,hs,pow_succ n (2*m),show n^(2*m)=(n^m)^2 by
      rw [←pow_mul,Nat.mul_comm]]
    ring
  have he0 : 0 < e := by unfold e; positivity
  have he' : T*|e| < c := by
    rw [abs_of_pos he0]
    unfold e
    rw [←mul_assoc]
    exact hpc
  obtain ⟨hp',hb',hl⟩ := seed_small ht hc he0.ne' hw' he'
  have hr := odd_residue (w:=w) (m:=m) hs (by omega) hw hu rfl
  exact ⟨w,e,oddTerm n p w β k m,hp',hb',hl,hw',hr.1,hr.2,
    Or.inr ⟨k,α,β,hm,hα,hβ,rfl,rfl,rfl,he,hw,hu⟩⟩

/-- Uniform reduction for an arbitrary polynomial window. -/
theorem seed_reduction (hn : ¬ Square n) (ht : 8 ≤ T)
    (hp : 0 < p) (hpc : p < c) (hc : 4*|n| < c)
    (hcd : c < d) (hu : d ≤ c^M) (hpM : descentThreshold n T M < p)
    (hc' : 4*|n^(2*(M+1)+1)| < c) (hpc' : scaledCut n T (M+1)*p < c)
    (hs0 : 0 ≤ s) (hx0 : 0 ≤ x) (hz0 : 0 ≤ z)
    (hs : s^2=p*c+n) (hx : x^2=p*d+n) (hz : z^2=c*d+n) :
    ∃ w e r : ℤ, ReducedSeed n p c s d x z T w e r (M+1) := by
  have hn0 := nonsquare_ne_zero hn
  have hcut : 0 < scaledCut n T (M+1) := by
    unfold scaledCut
    have ht0 : 0 < T := by omega
    positivity
  obtain ⟨j,hj,hj',halt⟩ := seed_descent hn0 hcut hp hpc hc hcd hu hpM hs0 hx0 hz0 hs hx hz
  rcases halt with ⟨⟨k,hk⟩,he⟩|⟨⟨k,hk⟩,he⟩
  · rw [hk] at he
    exact odd_reduction hn0 ht hp hc' hpc' hs hx hz (by omega) he
  · rw [show j=2*k by omega] at he
    exact even_reduction hn ht hc' hs hx hz (by omega) (by omega) he

variable {q t y w' e' r' : ℤ}

/-- The two small representatives agree, including their signs. -/
theorem ReducedSeed.shared (hc : 0 < c)
    (h : ReducedSeed n p c s d x z T w e r m)
    (h' : ReducedSeed n q c t d y z T w' e' r' m) :
    w=w' ∧ e=e' ∧ c ∣ n^m*(r-r') := by
  have hd : c ∣ w-w' := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub h.first h'.first
  have hw : w=w' := by
    by_contra hm
    have hc' := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hm)) ((dvd_abs _ _).mpr hd)
    linarith only [hc',h.low,h'.low,abs_sub w w']
  subst w'
  have he : e=e' := by
    apply mul_left_cancel₀ hc.ne'
    linarith only [h.sq,h'.sq]
  exact ⟨rfl,he,h.second.match_mod hc h'.second⟩

/-- At most one of the two reductions has an odd index. -/
theorem OddReduction.distinct (hn : n ≠ 0) (hpq : p ≠ q)
    (h : OddReduction n p c s d x z w e r m) :
    ¬ OddReduction n q c t d y z w e r' m := by
  intro h'
  obtain ⟨_,_,_,_,_,_,he,_⟩ := h
  obtain ⟨_,_,_,_,_,_,he',_⟩ := h'
  exact hpq (mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero m hn)) (he.symm.trans he'))

/-- For an even index, the common seed differs from the original entry
once the latter is larger than the fixed shift in the scaled equation. -/
theorem EvenReduction.distinct (hn : n ≠ 0) (hp : |n^(2*m+1)| < p)
    (h : EvenReduction n p c s d x z w e r m) : e ≠ (n^m)^2*p := by
  obtain ⟨_,u,_,_,hu,_⟩ := h
  intro he
  rw [he] at hu
  let v := |n^m| *p
  have hv : p ≤ v :=
    le_mul_of_one_le_left ((abs_nonneg _).trans hp.le) (Int.one_le_abs (pow_ne_zero _ hn))
  have hv' : v^2=p*((n^m)^2*p) := by unfold v; rw [mul_pow,sq_abs]; ring
  have hf : n^(2*m+1)=(|u|-v)*(|u|+v) := by
    rw [mul_comm (|u|-v),← sq_sub_sq,sq_abs,hu,hv']
    ring
  have hne : |u|-v ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hf
    exact pow_ne_zero _ hn hf
  have hpos : 0 ≤ |u|+v := by have := abs_nonneg u; have := abs_nonneg (n^(2*m+1)); omega
  have hlt : |n^(2*m+1)| < |u|+v := hp.trans_le (hv.trans (le_add_of_nonneg_left (abs_nonneg _)))
  rw [hf,abs_mul,abs_of_nonneg hpos] at hlt
  exact hlt.not_le (le_mul_of_one_le_left hpos (Int.one_le_abs hne))

/-- Shared reduction and the three possible parity cases. -/
theorem seed_pair (hn : ¬ Square n) (ht : 8 ≤ T)
    (hp : 0 < p) (hpq : p < q) (hqc : q < c) (hc : 4*|n| < c)
    (hcd : c < d) (hu : d ≤ c^M) (hpM : descentThreshold n T M < p)
    (hc' : 4*|n^(2*(M+1)+1)| < c) (hqc' : scaledCut n T (M+1)*q < c)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hs : s^2=p*c+n) (ht' : t^2=q*c+n)
    (hx : x^2=p*d+n) (hy : y^2=q*d+n) (hz : z^2=c*d+n) :
    ∃ w e r r' : ℤ, ReducedSeed n p c s d x z T w e r (M+1) ∧
      ReducedSeed n q c t d y z T w e r' (M+1) ∧ c ∣ n^(M+1)*(r-r') ∧
      (EvenReduction n p c s d x z w e r (M+1) ∨ EvenReduction n q c t d y z w e r' (M+1)) := by
  have hcut : 0 ≤ scaledCut n T (M+1) := by
    unfold scaledCut
    exact mul_nonneg (by omega) (sq_nonneg _)
  have hpc' := (mul_le_mul_of_nonneg_left hpq.le hcut).trans_lt hqc'
  obtain ⟨w,e,r,hr⟩ :=
    seed_reduction hn ht hp (hpq.trans hqc) hc hcd hu hpM hc' hpc' hs0 hx0 hz0 hs hx hz
  obtain ⟨w',e',r',hr'⟩ :=
    seed_reduction hn ht (hp.trans hpq) hqc hc hcd hu (hpM.trans hpq) hc' hqc' ht0 hy0 hz0 ht' hy hz
  obtain ⟨rfl,rfl,hm⟩ := ReducedSeed.shared (by omega) hr hr'
  refine ⟨_,_,_,_,hr,hr',hm,?_⟩
  rcases hr.shape with he|ho
  · exact Or.inl he
  · exact Or.inr (hr'.shape.resolve_right (ho.distinct (nonsquare_ne_zero hn) hpq.ne))

end Dn.Growing
end

/-! Source module Dn.FixedSeed -/
section
/-! Section 6. A positive even index with seed bounded by a fixed
multiple of c. The constants are independent of the first entry p. -/

namespace Dn.Growing
open Descent.Pell
set_option maxHeartbeats 1500000

variable {n p c s d x z : ℤ} {M j : ℕ}

/-- Maximum permitted size ratio of the reduced seed to c. -/
def fixedCost (n : ℤ) (M : ℕ) :=
  max (descentCost n 1 (M+1)) (6*|n|^(M+2))

lemma fixedCost_pos (hn : n ≠ 0) (M : ℕ) : 0 < fixedCost n M :=
  (descentCost_pos hn (by decide : (0:ℤ)<1) (M+1)).trans_le (le_max_left _ _)

/-- The immediate successor of a zero seed has size O(c), without a
lower bound on p. -/
private lemma after_zero (hp : 0 < p) (hpc : p < c) (hc : |n| < c)
    (hs : s^2=p*c+n) (hx : x^2=p*d+n) (hz : z^2=c*d+n)
    (hj : E n p c s x z d j = 0) :
    |E n p c s x z d (j+1)| ≤ 6*|n|^(j+1)*c := by
  let u := U p c s x z j
  let w := W p c s x z j
  have hc0 : 0 < c := by omega
  have hh := seed_squares hs hx hz j
  change u^2=p*E n p c s x z d j+n^(j+1) ∧ w^2=c*E n p c s x z d j+n^(j+1) at hh
  rw [hj,mul_zero,mul_zero,zero_add] at hh
  have huw : |u*w|=|n|^(j+1) := by
    have hh' : (u*w)^2=(n^(j+1))^2 := by rw [mul_pow,hh.1,hh.2,sq (n^(j+1))]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh' with h|h
    · rw [h,abs_pow]
    · rw [h,abs_neg,abs_pow]
  have hs' : |s| ≤ 2*c := by
    by_contra! h
    linarith only [hs,hc0,mul_le_mul_of_nonneg_right hpc.le hc0.le,le_abs_self n,hc,
      show c ≤ c^2 by nlinarith only [hc0],
      pow_le_pow_left₀ (show 0 ≤ 2*c by omega) h.le 2,sq_abs s]
  change |n^(j+1)*(p+c)+(n+2*p*c)*E n p c s x z d j-2*s*u*w| ≤ _
  rw [hj,mul_zero,add_zero,mul_assoc (2*s) u w]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_pow,abs_of_pos (show 0<p+c by omega),abs_mul,huw,abs_mul,
    abs_of_pos (show (0:ℤ)<2 by decide)]
  linarith only [mul_le_mul_of_nonneg_left hpc.le (pow_nonneg (abs_nonneg n) (j+1)),
    mul_le_mul_of_nonneg_right hs' (pow_nonneg (abs_nonneg n) (j+1))]

private lemma next_after_small {A B D K : ℤ} (hn : n ≠ 0)
    (hp : 0 < p) (hpc : p < c) (hs : s^2=p*c+n) (hc : |n| < c)
    (hk : 0 < K) (N : ℤ)
    (he : n^2 * D * B = (n*A-N*(p+c))^2-4*N^2*s^2)
    (hA : A ≠ 0) (hD : |A| *(p*c) ≤ K*|D|) (hsmall : |A| ≤ c) :
    |B| ≤ K*C n N 1*c := by
  have hc0 : 0 < c := by omega
  have h1 := adjacent_bound hn hp hpc hs hc (T:=1) (by decide) hsmall (by simp) he
  have h2 := (le_mul_of_one_le_left (mul_pos hp hc0).le (Int.one_le_abs hA)).trans hD
  have h3 := (le_mul_of_one_le_left hc0.le (show 1 ≤ p from hp)).trans h2
  apply le_of_mul_le_mul_right _ hc0
  linarith only [mul_le_mul_of_nonneg_right h3 (abs_nonneg B),mul_le_mul_of_nonneg_left h1 hk.le]

theorem fixed_descent (hn : n ≠ 0)
    (hp : 0 < p) (hpc : p < c) (hc : 4*|n| < c)
    (hcd : c < d) (hu : d ≤ c^M) (hcost : (fixedCost n M)^(M+1) < c)
    (hs0 : 0 ≤ s) (hx0 : 0 ≤ x) (hz0 : 0 ≤ z)
    (hs : s^2=p*c+n) (hx : x^2=p*d+n) (hz : z^2=c*d+n) :
    ∃ k : ℕ, 0 < k ∧ 2*k ≤ M+2 ∧ |E n p c s x z d (2*k)| ≤ fixedCost n M*c := by
  let f := E n p c s x z d
  let K := fixedCost n M
  have hn0 := abs_pos.mpr hn
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have hk : 0 < K := fixedCost_pos hn M
  have hk' (i : ℕ) (hi : i ≤ M+1) : descentCost n 1 i ≤ K :=
    (descentCost_mono hn (by decide) hi).trans (le_max_left _ _)
  by_contra hnone
  have big (i : ℕ) (hi : 0 < i) (hi' : i ≤ M+2) (he : Even i) : K*c < |f i| := by
    obtain ⟨k,hk⟩ := he
    by_contra! hb
    apply hnone
    refine ⟨k,by omega,by omega,?_⟩
    rwa [show 2*k=i by omega]
  have decrease (i : ℕ) (hi : i ≤ M+1) :
      |f (i+1)| *(p*c) ≤ descentCost n 1 i * |f i| ∧ c ≤ |f i| := by
    induction i with
    | zero =>
      change |n^(0+1)*(p+c)+(n+2*p*c)*d-2*s*x*z| * (p*c) ≤ 9*n^2*|d| ∧ c ≤ |d|
      rw [show n^(0+1)*(p+c)+(n+2*p*c)*d-2*s*x*z=n*(p+c+d)+2*p*c*d-2*s*x*z by ring,
        abs_of_pos hd0]
      exact ⟨defect hn0 hp hpc hcd hc hs0 hx0 hz0 hs hx hz,hcd.le⟩
    | succ i ih =>
      have hprev := (ih (by omega)).1
      have hki := descentCost_pos hn (by decide : (0:ℤ)<1) i
      have hadj := (adjacent hs hx hz i).1
      have hsize : c ≤ |f (i+1)| := by
        rcases Nat.even_or_odd (i+1) with he|ho
        · exact (le_mul_of_one_le_left hc0.le (show 1 ≤ K from hk)).trans
            (big _ (by omega) (by omega) he).le
        · have hev : Even (i+2) := by
            obtain ⟨k,hk⟩ := ho
            exact ⟨k+1,by omega⟩
          by_contra! hm
          apply (big (i+2) (by omega) (by omega) hev).not_le
          by_cases hne : f (i+1)=0
          · have hpow : 6*|n|^(i+1+1) ≤ K :=
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Int.one_le_abs hn)
                (by omega : i+1+1 ≤ M+2)) (by decide : (0:ℤ) ≤ 6)).trans (le_max_right _ _)
            exact (after_zero hp hpc (by omega) hs hx hz hne).trans
              (mul_le_mul_of_nonneg_right hpow hc0.le)
          · exact (next_after_small hn hp hpc hs (by omega) hki _ hadj hne hprev hm.le).trans
              (mul_le_mul_of_nonneg_right (hk' (i+1) hi) hc0.le)
      have hprod := adjacent_bound hn hp hpc hs (by omega) (T:=1) (by decide) le_rfl
        (show c ≤ 1*|f (i+1)| by simpa using hsize) hadj
      rw [sq_abs] at hprod
      exact ⟨move hki (abs_pos.mp (hc0.trans_le hsize)) hprev hprod,hsize⟩
  have shrink (i : ℕ) (hi : i ≤ M+1) : |f i| * c^i ≤ K^i*d := by
    induction i with
    | zero =>
      change |d| * c^0 ≤ K^0*d
      rw [abs_of_pos hd0,pow_zero,pow_zero,mul_one,one_mul]
    | succ i ih =>
      have hi' : i ≤ M+1 := by omega
      have hstep : |f (i+1)| * c ≤ K * |f i| := by
        have h1 := (decrease i hi').1
        exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hc0.le
          (show 1 ≤ p from hp)) (abs_nonneg _)).trans
            (h1.trans (mul_le_mul_of_nonneg_right (hk' i hi') (abs_nonneg _)))
      rw [pow_succ' c,←mul_assoc,pow_succ' K,mul_assoc K]
      apply (mul_le_mul_of_nonneg_right hstep (pow_pos hc0 i).le).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih hi') hk.le
  have hf := (decrease (M+1) le_rfl).2
  have hl := (le_mul_of_one_le_left (pow_pos hc0 (M+1)).le
    (show 1 ≤ |f (M+1)| by omega)).trans (shrink (M+1) le_rfl)
  have he := hl.trans (mul_le_mul_of_nonneg_left hu (pow_pos hk (M+1)).le)
  rw [pow_succ' c] at he
  exact hcost.not_le (le_of_mul_le_mul_right he (pow_pos hc0 M))

end Dn.Growing
end

/-! Source module Dn.FixedSeedPair -/
section
/-! The even index for the fixed entry and its comparison with an
arbitrary growing middle entry. The common scaling exponent is M+2. -/


namespace Dn.Growing
open Descent.Pell
set_option maxHeartbeats 1500000
variable {n p c s d x z T w e r q t y : ℤ} {M m : ℕ}

def fixedScale (n : ℤ) (M : ℕ) := (n^(M+2))^2*fixedCost n M

/-- All coordinates have been scaled by the same factors as in
ReducedSeed, but only linear bounds are asserted. -/
structure FixedSeed (n p c s d x z w e r : ℤ) (M : ℕ) : Prop where
  pos : 0 < e
  entry : e ≤ fixedScale n M*c
  low : |w| ≤ (fixedScale n M+1)*c
  sq : w^2=c*e+n^(2*(M+2)+1)
  first : c ∣ w-n^(M+2)*z
  second : SecondResidue n c z w r (M+2)
  shape : EvenReduction n p c s d x z w e r (M+2)

private lemma scaled_linear {N K : ℤ} (hc : |N| < c)
    (he : e ≠ 0) (hs : w^2=c*e+N) (hb : |e| ≤ K*c) :
    0 < e ∧ e ≤ K*c ∧ |w| ≤ (K+1)*c := by
  have hc0 : 0 < c := (abs_nonneg N).trans_lt hc
  have he0 : 0 < e := by
    by_contra! h
    have he' : e ≤ -1 := by omega
    linarith only [hs,mul_le_mul_of_nonneg_left he' hc0.le,le_abs_self N,hc,sq_nonneg w]
  rw [abs_of_pos he0] at hb
  have hk : 0 < K := pos_of_mul_pos_left (he0.trans_le hb) hc0.le
  refine ⟨he0,hb,?_⟩
  by_contra! h
  have h1 := pow_le_pow_left₀ (show 0 ≤ (K+1)*c by positivity) h.le 2
  rw [sq_abs] at h1
  linarith only [h1,hs,hc,le_abs_self N,mul_le_mul_of_nonneg_left hb hc0.le,
    show c ≤ c^2 by nlinarith only [hc0],
    show 0 ≤ K*c^2 by positivity,show 0 ≤ K^2*c^2 by positivity]

theorem fixed_reduction (hn : ¬Square n)
    (hp : 0 < p) (hpc : p < c) (hc : 4*|n| < c)
    (hcd : c < d) (hu : d ≤ c^M) (hcost : (fixedCost n M)^(M+1) < c)
    (hc' : |n^(2*(M+2)+1)| < c)
    (hs0 : 0 ≤ s) (hx0 : 0 ≤ x) (hz0 : 0 ≤ z)
    (hs : s^2=p*c+n) (hx : x^2=p*d+n) (hz : z^2=c*d+n) :
    ∃ w e r : ℤ, FixedSeed n p c s d x z w e r M := by
  have hn0 := nonsquare_ne_zero hn
  obtain ⟨k,hk,hm,hb⟩ := fixed_descent hn0 hp hpc hc hcd hu hcost hs0 hx0 hz0 hs hx hz
  let m := M+2
  let f := E n p c s x z d (2*k)
  let w := n^(m-k)*W p c s x z (2*k)
  let u := n^(m-k)*U p c s x z (2*k)
  let e := (n^(m-k))^2*f
  have hk' : k ≤ m := by unfold m; omega
  have he : e ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (pow_ne_zero _ hn0)) (even_seed_nonzero hn hs hx hz k)
  have he' : |e| ≤ fixedScale n M*c := by
    have hpow : (n^(m-k))^2 ≤ (n^m)^2 := by
      have hh := pow_le_pow_left₀ (pow_nonneg (abs_nonneg n) (m-k))
        (pow_le_pow_right₀ (Int.one_le_abs hn0) (Nat.sub_le m k)) 2
      rwa [← abs_pow n (m-k),← abs_pow n m,sq_abs,sq_abs] at hh
    unfold e fixedScale
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),mul_assoc]
    exact mul_le_mul hpow hb (abs_nonneg _) (sq_nonneg _)
  have hh := seed_squares hs hx hz (2*k)
  have hw : w^2=c*e+n^(2*m+1) := Dn.Growing.scaled_square hk' hh.2
  have hu : u^2=p*e+n^(2*m+1) := Dn.Growing.scaled_square hk' hh.1
  obtain ⟨hp',hb',hl⟩ := scaled_linear hc' he hw he'
  have hr := scaled_residue (w:=w) (u:=u) (x:=x) (z:=z) hs hk' rfl rfl
  exact ⟨w,e,evenTerm p s w u k,hp',hb',hl,hw,hr.1,hr.2,k,u,hk,hm,hu,rfl,rfl,rfl,rfl⟩

/-- For the growing middle entry, the odd alternative need not have
a small representative when q and c are comparable. -/
structure MiddleSeed (n q c t d y z T w e r : ℤ) (m : ℕ) : Prop where
  first : c ∣ w-n^m*z
  second : SecondResidue n c z w r m
  low : |w| ≤ (1+2*|n|^m)*c
  shape : (ReducedSeed n q c t d y z T w e r m ∧
    EvenReduction n q c t d y z w e r m) ∨ OddReduction n q c t d y z w e r m

theorem middle_reduction (hn : ¬ Square n) (ht : 8 ≤ T)
    (hp : 0 < p) (hpc : p < c) (hc : 4*|n| < c)
    (hcd : c < d) (hu : d ≤ c^M) (hpM : descentThreshold n T M < p)
    (hc' : 4*|n^(2*(M+1)+1)| < c)
    (hs0 : 0 ≤ s) (hx0 : 0 ≤ x) (hz0 : 0 ≤ z)
    (hs : s^2=p*c+n) (hx : x^2=p*d+n) (hz : z^2=c*d+n) :
    ∃ w e r : ℤ, MiddleSeed n p c s d x z T w e r (M+1) := by
  have hn0 := nonsquare_ne_zero hn
  have hc0 := hp.trans hpc
  have hcut : 0 < scaledCut n T (M+1) := by
    unfold scaledCut
    have ht0 : 0 < T := by omega
    positivity
  obtain ⟨j,hj,hj',halt⟩ := seed_descent hn0 hcut hp hpc hc hcd hu hpM hs0 hx0 hz0 hs hx hz
  rcases halt with ⟨⟨k,hk⟩,he⟩|⟨⟨k,hk⟩,he⟩
  · rw [hk] at he
    obtain ⟨α,β,hα,hβ,hw,hu⟩ := odd_coordinates hn0 hs hx hz he
    let w := n^(M+1)*α*s
    have hr := odd_residue (w:=w) (m:=M+1) hs (by omega) hw hu rfl
    refine ⟨w,(n^(M+1))^2*p,oddTerm n p w β k (M+1),hr.1,hr.2,?_,
      Or.inr ⟨k,α,β,by omega,hα,hβ,rfl,rfl,rfl,he,hw,hu⟩⟩
    have hα' : |α| = 1 := by nlinarith only [hα,sq_abs α,abs_nonneg α]
    have hs' : s ≤ 2*c := by
      by_contra! h
      linarith only [hs,hc0,mul_le_mul_of_nonneg_right hpc.le hc0.le,le_abs_self n,
        show |n| < c by have := abs_nonneg n; omega,
        show c ≤ c^2 by nlinarith only [hc0],pow_le_pow_left₀ (show 0 ≤ 2*c by omega) h.le 2]
    unfold w
    rw [abs_mul,abs_mul,abs_pow,hα',abs_of_nonneg hs0]
    linarith only [hc0,mul_le_mul_of_nonneg_left hs' (pow_nonneg (abs_nonneg n) (M+1))]
  · rw [show j=2*k by omega] at he
    obtain ⟨w,e,r,hr⟩ := Dn.Growing.even_reduction hn ht hc' hs hx hz (by omega) (by omega) he
    refine ⟨w,e,r,hr.first,hr.second,?_,?_⟩
    · linarith only [hr.low,abs_nonneg w,show 0 ≤ |n|^(M+1)*c by positivity]
    · rcases hr.shape with ev|od
      · exact Or.inl ⟨hr,ev⟩
      · exact Or.inr od

variable {w' e' r' : ℤ}

def translateBound (n : ℤ) (M : ℕ) := fixedScale n M+2+2*|n|^(M+2)

/-- The integer translation includes the factor n^(M+2). Its denominator
in the rational formulation therefore depends only on n and M. -/
theorem FixedSeed.translation (hc : 0 < c)
    (h : FixedSeed n p c s d x z w e r M)
    (h' : MiddleSeed n q c t d y z T w' e' r' (M+2)) :
    ∃ J : ℤ, |J| ≤ translateBound n M ∧ w=w'+J*c ∧
      c ∣ n^(M+2)*(n*J+r-r') := by
  have hd : c ∣ w-w' := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub h.first h'.first
  obtain ⟨J,hJ⟩ := hd
  refine ⟨J,?_,by linarith only [hJ],?_⟩
  · have hh := abs_sub w w'
    rw [hJ,abs_mul,abs_of_pos hc] at hh
    unfold translateBound
    apply le_of_mul_le_mul_left _ hc
    linarith only [hh,h.low,h'.low]
  · obtain ⟨v,hv⟩ := h.second
    obtain ⟨v',hv'⟩ := h'.second
    refine ⟨v'-v,?_⟩
    apply mul_left_cancel₀ hc.ne'
    linear_combination hv' - hv - n^(M+2)*n*hJ

/-- Fixed first entry and growing second entry, including comparable
middle entries. Both parity alternatives use the same second-order
congruence, expressed in terms of the two integer corrections r, r'. -/
theorem fixed_pair (hn : ¬Square n) (hT : 8 ≤ T)
    (hp : 0 < p) (hpq : p < q) (hqc : q < c) (hc : 4*|n| < c)
    (hcd : c < d) (hu : d ≤ c^M)
    (hcost : (fixedCost n M)^(M+1) < c)
    (hqM : descentThreshold n T (M+1) < q)
    (hc' : 4*|n^(2*(M+2)+1)| < c)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hs : s^2=p*c+n) (ht : t^2=q*c+n)
    (hx : x^2=p*d+n) (hy : y^2=q*d+n) (hz : z^2=c*d+n) :
    ∃ w e r w' e' r' J : ℤ, FixedSeed n p c s d x z w e r M ∧
      MiddleSeed n q c t d y z T w' e' r' (M+2) ∧ |J| ≤ translateBound n M ∧
      w=w'+J*c ∧ c ∣ n^(M+2)*(n*J+r-r') := by
  have hc0 := (hp.trans hpq).trans hqc
  have hc'' : |n^(2*(M+2)+1)| < c := by have := abs_nonneg (n^(2*(M+2)+1)); omega
  have hu' := hu.trans (pow_le_pow_right₀ (show 1 ≤ c from hc0) (Nat.le_succ M))
  obtain ⟨w,e,r,hr⟩ :=
    fixed_reduction hn hp (hpq.trans hqc) hc hcd hu hcost hc'' hs0 hx0 hz0 hs hx hz
  obtain ⟨w',e',r',hr'⟩ :=
    middle_reduction hn hT (hp.trans hpq) hqc hc hcd hu' hqM hc' ht0 hy0 hz0 ht hy hz
  obtain ⟨J,hJ,hj,hdiv⟩ := hr.translation hc0 hr'
  exact ⟨w,e,r,w',e',r',J,hr,hr',hJ,hj,hdiv⟩

end Dn.Growing
end

/-! Source module Dn.OddUpperStatement -/
section
namespace Dn.Growing

def OddUpper (n : ℤ) (M : ℕ) : Prop :=
  ∃ B : ℤ, 0 < B ∧ ∀ {b c t y z d α β : ℤ} {l : ℕ},
    0 < b → b < c → 4*|n| < c → t^2=b*c+n →
    2*l+1 ≤ M+2 → α^2=1 → β^2=1 →
    E n b c t y z d (2*l+1)=0 →
    W b c t y z (2*l)=n^l*(α*t+β*c) →
    U b c t y z (2*l)=n^l*(β*t+α*b) →
    |z| ≤ B*c^(2*l+1)

end Dn.Growing
end

/-! Source module Dn.MiddleOddSize -/
section
/-! The even upward orbit grows by a factor at least c after the first
step. The nonsquare shift forces the first step to have size at least a
fixed multiple of c, even if its two summands nearly cancel. -/

namespace Dn.Growing.MiddleOdd
open Descent.Pell
set_option maxHeartbeats 400000
variable {n a c s z x K N w u e : ℤ}

def factor (a K : ℤ) := 4*(2*a+1)*K

private lemma first {F : ℤ} (ha : 0 < a) (hk : 0 < K) (hn : N ≠ 0)
    (hc : 2*a < c) (hc' : 2*|n| < c)
    (hbig : 2*(1+n^2*K^2) < c)
    (hs : s^2=a*c+n) (hu : u^2=a*e+N) (hw : w^2=c*e+N)
    (hl : |w| ≤ K*c) (hf : F=2*c*s*u+(n+2*a*c)*w) :
    c ≤ factor a K * |F| := by
  have hc0 : 0 < c := by omega
  have hk1 : 1 ≤ factor a K := by
    have hh : 0 < factor a K := by unfold factor; positivity
    omega
  have hs2 : c ≤ 2*s^2 := by
    linarith only [hs,hc',neg_le_abs n,le_mul_of_one_le_left hc0.le (show 1 ≤ a by omega)]
  have hh : c^3 ≤ |4*c*s^2*N*(c-a)| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 4*c*s^2 by positivity),
      abs_of_pos (show 0<c-a by omega)]
    have h1 := mul_le_mul hs2 (show c ≤ 2*(c-a) by omega) hc0.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h1 hc0.le,
      mul_le_mul_of_nonneg_left (Int.one_le_abs hn) (show 0 ≤ c*s^2*(c-a) by
        have : 0<c-a := by omega
        positivity)]
  have hG : |n+2*a*c| ≤ (2*a+1)*c := by
    rw [abs_le]
    constructor <;> linarith only [hc',neg_le_abs n,le_abs_self n,abs_nonneg n,mul_pos ha hc0]
  have hid : 4*c*s^2*N*(c-a)=F^2-2*(n+2*a*c)*w*F+n^2*w^2 := by
    rw [hf]
    linear_combination -4*c^2*s^2*hu + 4*c*s^2*a*hw - 4*a*c*w^2*hs
  by_contra! h
  have hf' := (le_mul_of_one_le_left (abs_nonneg F) hk1).trans h.le
  have hm := hh
  rw [hid] at hm
  have hm' := hm.trans ((abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _))
  rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2),
    abs_of_nonneg (show 0 ≤ n^2*w^2 by positivity)] at hm'
  have hu' := mul_le_mul hG hl (abs_nonneg _) (by positivity)
  have hv := pow_le_pow_left₀ (abs_nonneg _) hf' 2
  have hw' := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at hv hw'
  unfold factor at h
  linarith only [hm',hv,mul_le_mul_of_nonneg_right hu' (abs_nonneg F),
    mul_le_mul_of_nonneg_left hw' (sq_nonneg n),
    mul_lt_mul_of_pos_right h (sq_pos_of_pos hc0),
    mul_lt_mul_of_pos_right hbig (sq_pos_of_pos hc0)]

private lemma recurrence (hs : s^2=a*c+n) (u w : ℤ) (i : ℕ) :
    let f := fun j => (run n a c s (u,w) j).2
    f (i+2)+n^2*f i=2*(n+2*a*c)*f (i+1) := by
  dsimp only
  rw [run,run]
  dsimp only [step]
  linear_combination 4*a*c*(run n a c s (u,w) i).2*hs

def threshold (n a K : ℤ) :=
  max (max (2*a) (2*|n|)) (max (2*(1+n^2*K^2)) (n^2*K*factor a K))

theorem lower (ha : 0<a) (hk : 0<K) (hn : N ≠ 0)
    (hbig : threshold n a K < c)
    (hs : s^2=a*c+n) (hu : u^2=a*e+N) (hw : w^2=c*e+N) (hl : |w| ≤ K*c)
    (k : ℕ) (h0 : 0 < k) :
    c^k ≤ factor a K * |(run n a c s (u,w) k).2| := by
  simp only [threshold,max_lt_iff] at hbig
  obtain ⟨⟨hc,hc'⟩,h1,h2⟩ := hbig
  have hc0 : 0 < c := by omega
  have hf : 0 < factor a K := by unfold factor; positivity
  have hf1 : 1 ≤ factor a K := hf
  let f := fun i => (run n a c s (u,w) i).2
  have hb : c ≤ factor a K * |f 1| :=
    first ha hk hn hc hc' h1 hs hu hw hl rfl
  have hG : c ≤ n+2*a*c := by
    linarith only [hc',neg_le_abs n,abs_nonneg n,
      le_mul_of_one_le_left hc0.le (show 1 ≤ a by omega)]
  have h3 : n^2 ≤ c := by
    have hh := le_mul_of_one_le_right (sq_nonneg n) (show 1 ≤ K from hk)
    exact (hh.trans (le_mul_of_one_le_right (by positivity) hf1)).trans h2.le
  have step (i : ℕ) : c*|f (i+1)| ≤ |f (i+2)| := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hp : n^2*|f i| ≤ c*|f (i+1)| := by
        cases i with
        | zero =>
          change n^2*|w| ≤ c*|f 1|
          linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg n),
            mul_le_mul_of_nonneg_left hb (show 0 ≤ n^2*K by positivity),
            mul_le_mul_of_nonneg_right h2.le (abs_nonneg (f 1))]
        | succ i =>
          have hv := (le_mul_of_one_le_left (abs_nonneg (f (i+1)))
            (show 1 ≤ c from hc0)).trans (ih i (by omega))
          exact mul_le_mul h3 hv (abs_nonneg _) hc0.le
      have hh := abs_add_le (f (i+2)) (n^2*f i)
      have hr : f (i+2)+n^2*f i=2*(n+2*a*c)*f (i+1) := recurrence hs u w i
      rw [hr,abs_mul,abs_of_pos (show 0<2*(n+2*a*c) by omega),abs_mul (n^2),
        abs_of_nonneg (sq_nonneg n)] at hh
      linarith only [hp,hh,mul_le_mul_of_nonneg_right hG (abs_nonneg (f (i+1)))]
  change c^k ≤ factor a K * |f k|
  cases k with
  | zero => omega
  | succ k =>
    clear h0
    induction k with
    | zero => simpa using hb
    | succ k ih =>
      rw [pow_succ' c]
      linarith only [mul_le_mul_of_nonneg_left ih hc0.le,
        mul_le_mul_of_nonneg_left (step k) hf.le]

private lemma run_scale (n a c s D u w : ℤ) (k : ℕ) :
    run n a c s (D*u,D*w) k =
      (D*(run n a c s (u,w) k).1,D*(run n a c s (u,w) k).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,ih,run]
    ext <;> dsimp only [step] <;> ring

def cutoff (n a K B : ℤ) (m : ℕ) :=
  max (threshold n a K) (factor a K * |n|^(2*m) * B)

theorem index_le {B : ℤ} {m k j : ℕ}
    (hn : n ≠ 0) (ha : 0<a) (hk : 0<K) (hb : 0<B)
    (hbig : cutoff n a K B m < c)
    (hs : s^2=a*c+n) (hu : u^2=a*e+n^(2*m+1))
    (hw : w^2=c*e+n^(2*m+1)) (hl : |w| ≤ K*c)
    (h0 : 0<k) (hm : k≤m)
    (hw0 : w=n^(m-k)*W a c s x z (2*k))
    (hu0 : u=n^(m-k)*U a c s x z (2*k))
    (hz : |z| ≤ B*c^(2*j+1)) : k ≤ 2*j+1 := by
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hbig
  have hc : 0 < c := by unfold factor at h2; exact lt_of_le_of_lt (by positivity) h2
  have hL := lower ha hk (pow_ne_zero _ hn) h1 hs hu hw hl k h0
  have hinv := congrArg Prod.snd (inverse_run hs (x,z) k)
  rw [← reduce_even hs] at hinv
  change (run n a c s (U a c s x z (2*k),W a c s x z (2*k)) k).2 = n^(2*k)*z at hinv
  rw [hu0,hw0,run_scale] at hL
  dsimp only at hL
  rw [hinv,←mul_assoc,←pow_add,abs_mul,abs_pow] at hL
  have hp := pow_le_pow_right₀ (Int.one_le_abs hn) (show m-k+2*k≤2*m by omega)
  have hf : 0 < factor a K := by unfold factor; positivity
  have hU := hL.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hp hz (abs_nonneg _) (by positivity)) hf.le)
  by_contra! h
  have hpow := pow_le_pow_right₀ (show 1 ≤ c from hc) (show 2*j+1+1 ≤ k by omega)
  rw [pow_succ' c] at hpow
  linarith only [hpow,hU,mul_lt_mul_of_pos_right h2 (pow_pos hc (2*j+1))]

end Dn.Growing.MiddleOdd
end

/-! Source module Dn.PairData -/
section
namespace Dn.PairRun
def lead (a : ℤ) (k : ℕ) := 2*(4*a)^k

/-- Data at one of the two reductions, in integral coordinates.
Here k is one less than the half-length. -/
structure Data (n a R K c z w A : ℤ) (k : ℕ) : Prop where
  pos : 0 < c
  size : |w| ≤ K*c
  first : c ∣ w^2-n*R^2
  nonzero : 0 < |w|
  small : |A| ≤ K*|w|
  prod : |A*(A-2*a*w)| ≤ K*c
  prod' : c ≤ K*|A| *|w|
  upper : |z| ≤ K*c^(k+1)*|A|
  lower : c^(k+1)*|A| ≤ K*|z|
  rem : |n^(k+1)*R*z-lead a k*c^(k+1)*A| ≤ K*c^k*|w|
  ext : ∃ s u e : ℤ, s^2=a*c+n ∧ u^2=a*e+n*R^2 ∧ w^2=c*e+n*R^2 ∧ A=a*w+s*u

def Match (n a b R c w v : ℤ) (k l : ℕ) (A B : ℤ) : Prop :=
  ∃ J : ℤ, w=v+J*c ∧ c ∣ R*(n*J+
    2*((k+1:ℤ)*((k:ℤ)*a*w+A)-(l+1:ℤ)*((l:ℤ)*b*v+B)))

end Dn.PairRun
end

/-! Source module Dn.PairRun -/
section
/-! Reconstruction for a fixed pair. The first nonconstant coefficient
of the reversed orbit has a uniform error one power of c smaller. -/
namespace Dn.PairRun
open Descent.Pell Growing
set_option maxHeartbeats 900000
variable {n a c z x s u w e L : ℤ} {m k : ℕ}


theorem leading (n a : ℤ) (k : ℕ) :
    ∃ B : ℤ, 0 < B ∧ ∀ {c s u w : ℤ}, 0 < c → s^2=a*c+n →
      let f := fun j => (run n a c s (u,w) j).2
      let S := |w|+|a*w+s*u|
      |f k| ≤ B*c^k*S ∧ |f (k+1)-lead a k*c^(k+1)*(a*w+s*u)| ≤ B*c^k*S := by
  induction k with
  | zero =>
    refine ⟨1+|n|,by positivity,?_⟩
    intro c s u w _ _
    simp only [run,step,lead,pow_zero,pow_one,mul_one,Nat.zero_add]
    rw [show 2*c*s*u+(n+2*a*c)*w-2*c*(a*w+s*u)=n*w by ring,abs_mul]
    have h := mul_nonneg (abs_nonneg n) (abs_nonneg (a*w+s*u))
    constructor <;> linarith only [h,abs_nonneg w,abs_nonneg (a*w+s*u),
      mul_nonneg (abs_nonneg n) (abs_nonneg w)]
  | succ k ih =>
    obtain ⟨B,hB,h⟩ := ih
    let P := B+|lead a k|
    let Q := P+|2*n| *P+|4*a| *B+n^2*B
    have hP : 0 < P := by unfold P; positivity
    refine ⟨Q,by unfold Q; positivity,?_⟩
    intro c s u w hc hs f S
    obtain ⟨h0,h1⟩ := h (u:=u) (w:=w) hc hs
    let A := a*w+s*u
    let D := f (k+1)-lead a k*c^(k+1)*A
    change |D| ≤ B*c^k*S at h1
    change |f k| ≤ B*c^k*S at h0
    have hS : 0 ≤ S := by unfold S; positivity
    have hpow : c^k ≤ c^(k+1) := pow_le_pow_right₀ (show 1 ≤ c from hc) (by omega)
    have h2 : |f (k+1)| ≤ P*c^(k+1)*S := by
      have hh := abs_add_le D (lead a k*c^(k+1)*A)
      rw [show D+lead a k*c^(k+1)*A=f (k+1) by unfold D; ring,abs_mul,abs_mul,
        abs_of_pos (pow_pos hc _)] at hh
      unfold P
      have hA : |A| ≤ S := le_add_of_nonneg_left (abs_nonneg _)
      linarith only [hh,h1,mul_le_mul_of_nonneg_right hpow (mul_nonneg hB.le hS),mul_le_mul_of_nonneg_left hA (show 0 ≤ |lead a k| *c^(k+1) by positivity)]
    have h3 : P ≤ Q := by
      unfold Q
      have := mul_nonneg (abs_nonneg (2*n)) hP.le
      have := mul_nonneg (abs_nonneg (4*a)) hB.le
      have := mul_nonneg (sq_nonneg n) hB.le
      omega
    refine ⟨h2.trans (by gcongr),?_⟩
    have hr : f (k+2)+n^2*f k=2*(n+2*a*c)*f (k+1) :=
      Dn.Growing.MiddleOdd.recurrence hs u w k
    have h4 : f (k+2)-lead a (k+1)*c^(k+2)*A=2*n*f (k+1)+(4*a)*c*D-n^2*f k := by
      unfold D lead
      rw [pow_succ (4*a) k,pow_succ c (k+1)]
      linear_combination hr
    change |f (k+2)-lead a (k+1)*c^(k+2)*A| ≤ _
    rw [h4]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul (2*n),abs_mul (4*a*c),abs_mul (4*a),abs_mul (n^2),abs_of_pos hc,abs_pow,sq_abs]
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ |4*a| *c by positivity)
    have hmul' := mul_le_mul_of_nonneg_left h0 (sq_nonneg n)
    have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (2*n))
    have h6 := mul_le_mul_of_nonneg_right hpow (show 0 ≤ n^2*B*S by positivity)
    unfold Q
    rw [pow_succ c k] at h5 h6 ⊢
    linarith only [hmul,hmul',h5,h6,show 0 ≤ P*(c^k*c)*S by positivity]

private lemma basic {R : ℤ} (hn : n ≠ 0) (ha : 0 < a) (hr : R ≠ 0) (hl : 0 < L) :
    ∃ B : ℤ, 0 < B ∧ ∀ {s w e c u : ℤ},
      B < c → 0 < e → e ≤ L*c → s^2=a*c+n → u^2=a*e+n*R^2 → w^2=c*e+n*R^2 →
      let A := a*w+s*u
      0 < |w| ∧ |A| ≤ B*|w| ∧ |A*(A-2*a*w)| ≤ B*c ∧ c ≤ B*|A| *|w| := by
  let N := n*R^2
  let P := |N| *a + |N| *a^2 + |n| *a*L + |n| *|N|
  have hN : N ≠ 0 := mul_ne_zero hn (pow_ne_zero _ hr)
  have hP : 0 < P := by unfold P; positivity
  let H := 2*a+2*P+2
  refine ⟨2*(H+2*a)+2*|N|+2*a+P,by unfold H; positivity,?_⟩
  intro s w e c u hb he he' hs hu hw A
  have hc : 0 < c := by unfold H at hb; have := abs_nonneg N; omega
  change w^2=c*e+N at hw
  change u^2=a*e+N at hu
  have hW : c ≤ 2*w^2 := by
    have hh := le_mul_of_one_le_right hc.le (show 1 ≤ e by omega)
    unfold H at hb
    linarith only [hh,hb,hw,neg_le_abs N,ha,hP]
  have hw0 : 0 < |w| := abs_pos.mpr (by intro h; rw [h] at hW; norm_num at hW; omega)
  have hid : A*(A-2*a*w)=N*a*(c-a)+n*a*e+n*N := by
    unfold A
    linear_combination u^2*hs+(a*c+n)*hu-a^2*hw
  have hup : |A*(A-2*a*w)| ≤ P*c := by
    rw [hid]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have hca : 0 < c-a := by unfold H at hb; have := abs_nonneg N; omega
    simp only [abs_mul,abs_of_pos ha,abs_of_pos hca,abs_of_pos he]
    unfold P
    linarith only [mul_le_mul_of_nonneg_left he' (show 0 ≤ |n| *a by positivity),
      le_mul_of_one_le_right (show 0 ≤ |n| *|N| by positivity) (show 1 ≤ c by omega),
      show 0 ≤ |N| *a^2*c by positivity,show 0 ≤ |N| *a^2 by positivity]
  have hlo : c ≤ 2*|A*(A-2*a*w)| := by
    rw [hid]
    have hca : c ≤ 2*(c-a) := by unfold H at hb; have := abs_nonneg N; omega
    have hN1 : 1 ≤ |N| *a := by have := abs_pos.mpr hN; exact mul_pos this ha
    have hN2 := le_mul_of_one_le_left (show 0 ≤ c-a by omega) hN1
    rcases lt_or_gt_of_ne hn with h|h
    · have hN0 : N < 0 := mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero hr)
      rw [abs_of_neg hN0] at hN2
      have hh := neg_le_abs (N*a*(c-a)+n*a*e+n*N)
      have hh' : 0 ≤ -n*a*e := (mul_pos (mul_pos (neg_pos.mpr h) ha) he).le
      have heN : 2*(a+|n| *|N|) < c := by
        unfold H P at hb
        have := abs_nonneg N
        linarith only [hb,ha,this,mul_nonneg (abs_nonneg n) (abs_nonneg N),show 0 ≤ |N| *a+|N| *a^2+|n| *a*L by positivity]
      rw [abs_of_neg h,abs_of_neg hN0] at heN
      linarith only [hN2,hh,hh',heN]
    · have hN0 : 0 < N := mul_pos h (sq_pos_of_ne_zero hr)
      rw [abs_of_pos hN0] at hN2
      linarith only [hca,hN2,le_abs_self (N*a*(c-a)+n*a*e+n*N),
        show 0 < n*a*e by positivity,mul_pos h hN0]
  have hA : |A| ≤ H*|w| := by
    apply le_of_not_gt
    intro h
    have hh := abs_sub (A-2*a*w) (-(2*a*w))
    rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_mul,abs_of_pos (show 0<2*a by omega)] at hh
    unfold H at h
    have h1 : |w| ≤ |A-2*a*w| := by linarith only [hh,h,hw0,mul_pos hP hw0]
    rw [abs_mul] at hup
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
    have h3 := mul_lt_mul_of_pos_right h hw0
    rw [mul_assoc,←sq,sq_abs] at h3
    linarith only [hup,h2,h3,mul_le_mul_of_nonneg_left hW hP.le,
      mul_nonneg ha.le (sq_nonneg w),sq_nonneg w]
  have hH : 0 < H := by unfold H; positivity
  have hh : |A-2*a*w| ≤ (H+2*a)*|w| := by
    have h := abs_sub A (2*a*w)
    rw [abs_mul,abs_of_pos (show 0<2*a by omega)] at h
    linarith only [h,hA]
  have hN0 := abs_nonneg N
  refine ⟨hw0,hA.trans (mul_le_mul_of_nonneg_right (by omega) hw0.le),
    hup.trans (mul_le_mul_of_nonneg_right (by omega) hc.le),?_⟩
  rw [abs_mul] at hlo
  apply hlo.trans
  rw [←mul_assoc]
  have htop : 2*(H+2*a) ≤ 2*(H+2*a)+2*|N|+2*a+P := by omega
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg A),
    mul_le_mul_of_nonneg_right htop (show 0 ≤ |A| *|w| by positivity)]

private lemma squeeze {Z D T P F A : ℤ} (hZ : Z ≠ 0) (hD : 0 < D)
    (ht : 0 < T) (hp : 0 < P) (hA : 0 < |A|)
    (h : |Z*z-D*T*A| ≤ P*T) (hl : T ≤ F*|Z*z|) :
    |z| ≤ (D+P)*T*|A| ∧ T*|A| ≤ (1+P*F)*|Z| *|z| := by
  have h1 := abs_sub (Z*z-D*T*A) (-(D*T*A))
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_mul (D*T),abs_of_pos (mul_pos hD ht)] at h1
  have h2 := abs_sub (Z*z) (Z*z-D*T*A)
  rw [sub_sub_cancel,abs_mul (D*T),abs_of_pos (mul_pos hD ht)] at h2
  have h3 := le_mul_of_one_le_right (mul_pos hp ht).le (show 1 ≤ |A| from hA)
  have h4 := le_mul_of_one_le_left (mul_pos ht hA).le (show 1 ≤ D from hD)
  have h5 := mul_le_mul_of_nonneg_left hl hp.le
  rw [abs_mul] at h1 h2 h5
  constructor
  · linarith only [h1,h,h3,le_mul_of_one_le_left (abs_nonneg z) (Int.one_le_abs hZ)]
  · linarith only [h2,h,h4,h5]

theorem get_data {M : ℕ} (hn : ¬Square n) (ha : 0 < a) (k : ℕ) :
    ∃ B : ℤ, 0 < B ∧ ∀ {K s w e c u z x : ℤ}, B ≤ K → B < c →
      0 < e → e ≤ fixedScale n M*c → |w| ≤ (fixedScale n M+1)*c →
      s^2=a*c+n → u^2=a*e+n^(2*(M+2)+1) → w^2=c*e+n^(2*(M+2)+1) →
      k+1 ≤ M+2 → w=n^(M+2-(k+1))*W a c s x z (2*(k+1)) →
      u=n^(M+2-(k+1))*U a c s x z (2*(k+1)) →
      Data n a (n^(M+2)) K c z w (a*w+s*u) k := by
  let R := n^(M+2)
  let L := fixedScale n M+1
  have hn0 := nonsquare_ne_zero hn
  have hR : R ≠ 0 := pow_ne_zero _ hn0
  have hl : 0 < fixedScale n M := mul_pos (sq_pos_of_ne_zero hR) (fixedCost_pos hn0 M)
  have hL : 0 < L := by unfold L; omega
  obtain ⟨B,hB,hb⟩ := basic hn0 ha hR hl
  obtain ⟨E,hE,her⟩ := leading n a k
  let F := MiddleOdd.factor a L
  let P := E*(1+B)
  let Z := n^(k+1)*R
  let D := lead a k
  have hZ : Z ≠ 0 := mul_ne_zero (pow_ne_zero _ hn0) hR
  have hP : 0 < P := by unfold P; positivity
  have hD : 0 < D := by unfold D lead; positivity
  refine ⟨max (max B L) (max (MiddleOdd.threshold n a L)
    (max P (max (D+P*L) ((1+P*L*F)*|Z|)))),hB.trans_le ((le_max_left _ _).trans
      (le_max_left _ _)),?_⟩
  intro K s w e c u z x hK hc he he' hw' hs hu hw hk hwr hur
  simp only [max_le_iff] at hK
  simp only [max_lt_iff] at hc
  obtain ⟨⟨hBK,hLK⟩,_,hPK,huK,hlK⟩ := hK
  obtain ⟨⟨hbc,_⟩,hth,-⟩ := hc
  have hc0 := hB.trans hbc
  have hp : n^(2*(M+2)+1)=n*R^2 := by
    unfold R
    rw [pow_succ',←pow_mul,Nat.mul_comm 2 (M+2)]
  rw [hp] at hw hu
  let A := a*w+s*u
  obtain ⟨hw0,hA,hprod,hprod'⟩ := hb hbc he he' hs hu hw
  change |A| ≤ B*|w| at hA
  change c ≤ B*|A| *|w| at hprod'
  have ha0 : 0 < |A| := by
    apply lt_of_le_of_ne (abs_nonneg _)
    intro heq
    rw [← heq,mul_zero,zero_mul] at hprod'
    omega
  have hinv : (run n a c s (u,w) (k+1)).2=Z*z := by
    have hh := congrArg Prod.snd (inverse_run hs (x,z) (k+1))
    rw [← reduce_even hs] at hh
    change (run n a c s (U a c s x z (2*(k+1)),W a c s x z (2*(k+1))) (k+1)).2 =
      n^(2*(k+1))*z at hh
    rw [hur,hwr,Dn.Growing.MiddleOdd.run_scale]
    dsimp only
    rw [hh,←mul_assoc,←pow_add,show M+2-(k+1)+2*(k+1) = k+1+(M+2) by omega,pow_add]
  have hrem := (her (u:=u) (w:=w) hc0 hs).2
  dsimp only at hrem
  rw [hinv] at hrem
  have herr : |Z*z-D*c^(k+1)*A| ≤ P*c^k*|w| := by
    apply hrem.trans
    unfold P
    change E*c^k*(|w|+|A|) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ E*c^k by positivity)]
  have he2 : |Z*z-D*c^(k+1)*A| ≤ P*L*c^(k+1) := by
    apply herr.trans
    rw [pow_succ c]
    change |w| ≤ L*c at hw'
    linarith only [mul_le_mul_of_nonneg_left hw' (show 0 ≤ P*c^k by positivity)]
  have hb' := MiddleOdd.lower ha hL (mul_ne_zero hn0 (pow_ne_zero 2 hR)) hth hs hu hw hw'
    (k+1) (by omega)
  rw [hinv] at hb'
  obtain ⟨hs1,hs2⟩ := squeeze hZ hD (pow_pos hc0 _) (mul_pos hP hL) ha0 he2 hb'
  exact ⟨hc0,hw'.trans (mul_le_mul_of_nonneg_right hLK hc0.le),⟨e,by rw [hw]; ring⟩,
    hw0,hA.trans (mul_le_mul_of_nonneg_right hBK hw0.le),
    hprod.trans (mul_le_mul_of_nonneg_right hBK hc0.le),
    hprod'.trans (by gcongr),hs1.trans (by gcongr),hs2.trans (by gcongr),
    herr.trans (by gcongr),s,u,e,hs,hu,hw,rfl⟩

end Dn.PairRun
end

/-! Source module Dn.PairLargeIndex -/
section
/-! Selection of the common growth exponent in the large-coordinate
case for a fixed pair. The product estimate controls the distance to
one of two possible leading terms. -/

namespace Dn.PairRun
set_option maxHeartbeats 1000000
variable {n a b R K c z w A v B T : ℤ} {k l : ℕ}

namespace Data

lemma mag_pos (h : Data n a R K c z w A k) : 0 < |A| := by
  by_contra! h0
  have he := le_antisymm h0 (abs_nonneg _)
  have hc := h.prod'
  rw [he,mul_zero,zero_mul] at hc
  exact h.pos.not_le hc

lemma mag_upper (h : Data n a R K c z w A k) (hK : 0 < K) : |A| ≤ K^2*c := by
  rw [sq,mul_assoc]
  exact h.small.trans (mul_le_mul_of_nonneg_left h.size hK.le)

lemma near_second (h : Data n a R K c z w A k) (hT : 0 < T)
    (ht : c ≤ T*|A|) : |A-2*a*w| ≤ T*K := by
  have he := h.prod
  rw [abs_mul] at he
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg (A-2*a*w)),
    mul_le_mul_of_nonneg_left he hT.le]

lemma near_either (h : Data n a R K c z w A k) (ha : 0 < a) (ht : 0 < T)
    (htw : c ≤ T*|w|) : |A| ≤ T*K ∨ c ≤ T*|A| := by
  by_cases hm : c ≤ T*|A|
  · exact Or.inr hm
  left
  have he := h.prod
  rw [abs_mul] at he
  have hd : c ≤ T*|A-2*a*w| := by
    have hu := abs_sub A (A-2*a*w)
    rw [sub_sub_cancel,abs_mul,abs_of_pos (show 0<2*a by omega)] at hu
    have h1 := mul_le_mul_of_nonneg_right (show 2 ≤ 2*a by omega) (abs_nonneg w)
    linarith only [hm,htw,mul_le_mul_of_nonneg_left hu ht.le,mul_le_mul_of_nonneg_left h1 ht.le]
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [mul_le_mul_of_nonneg_right hd (abs_nonneg A),
    mul_le_mul_of_nonneg_left he ht.le]

lemma compare_mag (h : Data n a R K c z w A k) (g : Data n b R K c z v B l)
    (hK : 0 < K) : c^(l+1)*|B| ≤ K^2*c^(k+1)*|A| := by
  linarith only [g.lower,mul_le_mul_of_nonneg_left h.upper hK.le]

lemma equal_index (h : Data n a R K c z w A k) (g : Data n b R K c z v B k)
    (hK : 0 < K) : |B| ≤ K^2*|A| := by
  apply le_of_mul_le_mul_left _ (pow_pos h.pos (k+1))
  linarith only [h.compare_mag g hK]

lemma equal_near (h : Data n a R K c z w A k) (g : Data n b R K c z v B k)
    (ha : 0 < a) (hK : 0 < K) (ht : 0 < T) (htw : c ≤ T*|w|) :
    (|A| ≤ K^3*T ∧ |B| ≤ K^3*T) ∨ (|A-2*a*w| ≤ K^3*T ∧ |B-2*b*v| ≤ K^3*T) := by
  have hu : T*K ≤ K^3*T := by
    have h1 : K ≤ K^3 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ K from hK) (show 1≤3 by decide)
    linarith only [mul_le_mul_of_nonneg_right h1 ht.le]
  rcases h.near_either ha ht htw with h1|h1
  · left
    exact ⟨h1.trans hu,by linarith only [h.equal_index g hK,
      mul_le_mul_of_nonneg_left h1 (sq_nonneg K)]⟩
  right
  have h2 : c ≤ T*K^2*|B| := by
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left (g.equal_index h hK) ht.le)
  exact ⟨(h.near_second ht h1).trans hu,by
    linarith only [g.near_second (show 0<T*K^2 by positivity) h2]⟩

lemma separated (h : Data n a R K c z w A k) (g : Data n b R K c z v B l)
    (hK : 0 < K) (hc : K^4 < c) (hkl : k < l) :
    l=k+1 ∧ |A-2*a*w| ≤ K^3 ∧ |B| ≤ K^4 := by
  have hc0 := h.pos
  have hc1 : 1 ≤ c := hc0
  have hm := h.compare_mag g hK
  have h1 : c*|B| ≤ K^2*|A| := by
    apply le_of_mul_le_mul_left _ (pow_pos hc0 (k+1))
    rw [←mul_assoc,←pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 (by omega : k+1+1 ≤ l+1))
      (abs_nonneg B)).trans (by linarith only [hm])
  have h2 : c ≤ K^2*|A| := (le_mul_of_one_le_right hc0.le (show 1 ≤ |B| from g.mag_pos)).trans h1
  have h3 := h.near_second (sq_pos_of_pos hK) h2
  have h4 := mul_le_mul_of_nonneg_left (h.mag_upper hK) (sq_nonneg K)
  refine ⟨?_,by rw [pow_succ]; exact h3,?_⟩
  · by_contra he
    have hle := pow_le_pow_right₀ hc1 (show k+1+2 ≤ l+1 by omega)
    have hle' := hle.trans (le_mul_of_one_le_right (pow_pos hc0 _).le
      (show 1 ≤ |B| from g.mag_pos))
    rw [pow_add c (k+1) 2] at hle'
    linarith only [hle',hm,mul_le_mul_of_nonneg_left h4 (pow_pos hc0 (k+1)).le,
      mul_lt_mul_of_pos_right hc (mul_pos (pow_pos hc0 (k+1)) hc0)]
  · apply le_of_mul_le_mul_left _ hc0
    linarith only [h1,h4]

end Data

namespace Large

def Near (a w A P : ℤ) (k i : ℕ) : Prop :=
  ∃ E : ℤ, |E| ≤ P ∧
    (k+1:ℤ)*((k:ℤ)*a*w+A)=(i:ℤ)*(i+1)*a*w+(k+1:ℤ)*E

lemma lo {P : ℤ} (h : |A| ≤ P) : Near a w A P k k := ⟨A,h,by ring⟩

lemma hi {P : ℤ} (h : |A-2*a*w| ≤ P) : Near a w A P k (k+1) :=
  ⟨A-2*a*w,h,by push_cast; ring⟩

theorem indices (ha : 0 < a) (hab : a < b) (hK : 0 < K) (ht : 0 < T)
    (h : Data n a R K c z w A k) (g : Data n b R K c z v B l)
    (hc : K^4 < c) (hlarge : c ≤ T*|w| ∨ c ≤ T*|v|) :
    let P := K^4+K^3*T
    ∃ i : ℕ, (i=k ∨ i=k+1) ∧ Near a w A P k i ∧ Near b v B P l i := by
  intro P
  have hp : K^4 ≤ P := le_add_of_nonneg_right (by positivity)
  have hp' : K^3*T ≤ P := le_add_of_nonneg_left (by positivity)
  have hp'' : K^3 ≤ P :=
    (le_mul_of_one_le_right (by positivity) (show 1 ≤ T from ht)).trans hp'
  rcases lt_trichotomy k l with hkl|hkl|hkl
  · obtain ⟨rfl,hA,hB⟩ := h.separated g hK hc hkl
    exact ⟨k+1,Or.inr rfl,hi (hA.trans hp''),lo (hB.trans hp)⟩
  · subst l
    rcases hlarge with hw|hv
    · rcases h.equal_near g ha hK ht hw with ⟨hA,hB⟩|⟨hA,hB⟩
      · exact ⟨k,Or.inl rfl,lo (hA.trans hp'),lo (hB.trans hp')⟩
      · exact ⟨k+1,Or.inr rfl,hi (hA.trans hp'),hi (hB.trans hp')⟩
    · rcases g.equal_near h (ha.trans hab) hK ht hv with ⟨hB,hA⟩|⟨hB,hA⟩
      · exact ⟨k,Or.inl rfl,lo (hA.trans hp'),lo (hB.trans hp')⟩
      · exact ⟨k+1,Or.inr rfl,hi (hA.trans hp'),hi (hB.trans hp')⟩
  · obtain ⟨rfl,hB,hA⟩ := g.separated h hK hc hkl
    exact ⟨l+1,Or.inl rfl,lo (hA.trans hp),hi (hB.trans hp'')⟩

end Large
end Dn.PairRun
end

/-! Source module Dn.PairLarge -/
section
/-! A common large growth exponent fixes a rational residue for w modulo c.
Its square would be the nonsquare shift times R². -/

namespace Dn.PairRun
set_option maxHeartbeats 1300000
variable {n a b R K c z w A v B T : ℤ} {k l i : ℕ}

namespace Large

private lemma scaled (hn : ¬Square n) (hR : R ≠ 0) : ¬Square (n*R^2) := by
  rintro ⟨k,hk⟩
  have hr : (R : ℚ) ≠ 0 := by exact_mod_cast hR
  have hh : IsSquare (n : ℚ) := by
    refine ⟨(k:ℚ)/R,?_⟩
    rw [div_mul_div_comm,eq_div_iff (by positivity),←sq (k:ℚ),←sq (R:ℚ)]
    exact_mod_cast hk.symm
  obtain ⟨v,hv⟩ := Rat.isSquare_intCast_iff.mp hh
  exact hn ⟨v,by rw [sq,←hv]⟩

private lemma obstruction {X Y H : ℤ} (hn : ¬Square n) (hR : R ≠ 0)
    (hX : X ≠ 0) (hY : |Y| ≤ H) (hw : c ∣ w^2-n*R^2)
    (hdiv : c ∣ X*w+Y) : c ≤ |X^2*(n*R^2)|+H^2 := by
  obtain ⟨u,hu⟩ := hw
  obtain ⟨q,hq⟩ := hdiv
  have hsq : w^2=c*u+n*R^2 := by linarith only [hu]
  have hx : X*w= -Y+c*q := by linarith only [hq]
  have h0 : c ≤ |X^2*(n*R^2)-(-Y)^2| :=
    le_of_not_gt (Descent.polynomial_obstruction (scaled hn hR) hX hsq hx)
  apply (h0.trans (abs_sub _ _)).trans
  rw [abs_pow,abs_neg]
  exact add_le_add_left (pow_le_pow_left₀ (abs_nonneg Y) hY 2) _

def offsetBound (n R K P : ℤ) (k l : ℕ) :=
  |R| *(|n| *(2*K)+2*((k+1:ℤ)*P+(l+1:ℤ)*P))

private lemma offset {E F J P : ℤ} (hE : |E| ≤ P) (hF : |F| ≤ P) (hJ : |J| ≤ 2*K) :
    |R*(n*J+2*((k+1:ℤ)*E-(l+1:ℤ)*F))| ≤ offsetBound n R K P k l := by
  unfold offsetBound
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg R)
  apply le_trans (abs_add_le _ _)
  rw [abs_mul n,abs_mul 2,abs_of_pos (by decide : (0:ℤ)<2)]
  apply add_le_add (mul_le_mul_of_nonneg_left hJ (abs_nonneg n))
  apply mul_le_mul_of_nonneg_left _ (by decide : (0:ℤ) ≤ 2)
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (k+1:ℤ)),
    abs_of_pos (by positivity : 0 < (l+1:ℤ))]
  exact add_le_add (mul_le_mul_of_nonneg_left hE (by positivity))
    (mul_le_mul_of_nonneg_left hF (by positivity))

def residueBound (n a b R K P : ℤ) (k l i : ℕ) :=
  |(2*R*(i:ℤ)*(i+1)*(a-b))^2*(n*R^2)|+(offsetBound n R K P k l)^2

lemma bounded {P : ℤ} (hn : ¬Square n) (hab : a < b) (hR : R ≠ 0)
    (h : Data n a R K c z w A k) (g : Data n b R K c z v B l)
    (hm : Match n a b R c w v k l A B) (hi : 0 < i)
    (ha : Near a w A P k i) (hb : Near b v B P l i) :
    c ≤ residueBound n a b R K P k l i := by
  obtain ⟨J,hJ,hdiv⟩ := hm
  obtain ⟨E,hE,he⟩ := ha
  obtain ⟨F,hF,hf⟩ := hb
  have hj : |J| ≤ 2*K := by
    apply le_of_mul_le_mul_right _ h.pos
    have hu := abs_sub w v
    rw [show w-v=J*c by linarith only [hJ],abs_mul,abs_of_pos h.pos] at hu
    linarith only [hu,h.size,g.size]
  have hX : 2*R*(i:ℤ)*(i+1)*(a-b) ≠ 0 :=
    mul_ne_zero (by positivity) (sub_ne_zero.mpr hab.ne)
  apply obstruction hn hR hX (offset (R:=R) (n:=n) (k:=k) (l:=l) hE hF hj) h.first
  obtain ⟨q,hq⟩ := hdiv
  refine ⟨q-2*R*(i:ℤ)*(i+1)*b*J,?_⟩
  linear_combination hq - 2*R*he + 2*R*hf - 2*R*(i:ℤ)*(i+1)*b*hJ

end Large

theorem pair_large {n a b R K : ℤ} (hn : ¬Square n) (ha : 0 < a) (hab : a < b)
    (hR : R ≠ 0) (hK : 0 < K) (k l : ℕ) (hk : 0 < k) (_hl : 0 < l)
    (T : ℤ) (ht : 0 < T) :
    ∃ C : ℤ, ∀ {c z w v A B : ℤ}, C < c → Data n a R K c z w A k →
      Data n b R K c z v B l → Match n a b R c w v k l A B →
      (c ≤ T*|w| ∨ c ≤ T*|v|) → False := by
  let bound := Large.residueBound n a b R K (K^4+K^3*T) k l
  refine ⟨max (K^4) (max (bound k) (bound (k+1))),?_⟩
  intro c z w v A B hc h g hm hlarge
  simp only [max_lt_iff] at hc
  obtain ⟨i,hi,hA,hB⟩ := Large.indices ha hab hK ht h g hc.1 hlarge
  have hle := Large.bounded hn hab hR h g hm (i:=i) (by omega) hA hB
  rcases hi with rfl|rfl
  · exact hc.2.1.not_le hle
  · exact hc.2.2.not_le hle

end Dn.PairRun
end

/-! Source module Dn.PairSmall -/
section
namespace Dn.PairRun
set_option maxHeartbeats 1500000
variable {n a b R K c z w A v B T : ℤ} {k l : ℕ}

private lemma div_zero {x : ℤ} (hd : c ∣ x) (h : |x| < c) : x=0 := by
  apply Classical.byContradiction
  intro hx
  exact h.not_le (Int.le_of_dvd (abs_pos.mpr hx) ((dvd_abs _ _).mpr hd))

private def cost (n a R D Y : ℤ) := 2*|D^2*n*a|+|D^2*n*(n*R^2)-Y^2*(n*R^2)|

private lemma proportional {D Y : ℤ} (hn : n ≠ 0) (hY : Y ≠ 0)
    (h : Data n a R K c z w A k) (hc : |n*R^2| < c) (hsize : |w| < c)
    (hsmall : cost n a R D Y * |w| < c) (he : D*(A-a*w)=Y*w) :
    w^2=c*(a*R^2)+n*R^2 := by
  obtain ⟨s,u,e,hs,hu,hw,rfl⟩ := h.ext
  rw [add_sub_cancel_left] at he
  have hc0 := h.pos
  have hw0 := h.nonzero
  have hE : |e| ≤ 2*|w| := by
    apply le_of_mul_le_mul_left _ hc0
    rw [←abs_of_pos hc0,←abs_mul,show c*e=w^2-n*R^2 by linarith only [hw],abs_of_pos hc0]
    refine (abs_sub _ _).trans ?_
    have h1 := mul_le_mul_of_nonneg_right hsize.le hw0.le
    rw [←sq,sq_abs] at h1
    rw [abs_pow,sq_abs]
    linarith only [h1,hc,le_mul_of_one_le_right hc0.le (show 1 ≤ |w| from hw0)]
  have hid : D^2*(a*c+n)*(a*e+n*R^2)=Y^2*(c*e+n*R^2) := by
    rw [←hs,←hu,←hw,←mul_pow,←mul_pow,←mul_pow,mul_assoc D,he]
  have hconstant : D^2*n*a*e+(D^2*n*(n*R^2)-Y^2*(n*R^2))=0 := by
    apply div_zero (c:=c)
    · exact ⟨Y^2*e-D^2*a*(a*e+n*R^2),by linear_combination hid⟩
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul]
    unfold cost at hsmall
    linarith only [hsmall,mul_le_mul_of_nonneg_left hE (abs_nonneg (D^2*n*a)),
      le_mul_of_one_le_right (abs_nonneg (D^2*n*(n*R^2)-Y^2*(n*R^2))) (show 1 ≤ |w| from hw0)]
  have h₁ : D^2*(a*e+n*R^2)=Y^2*R^2 := by
    apply mul_left_cancel₀ hn
    linear_combination hconstant
  have h₂ : D^2*a*(a*e+n*R^2)=Y^2*e := by
    apply mul_left_cancel₀ hc0.ne'
    linear_combination hid-hconstant
  rw [hw]
  have heq : e=a*R^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hY)
    linear_combination a*h₁-h₂
  rw [heq]

private lemma equal_k (hK : 0 < K) (h : Data n a R K c z w A k)
    (g : Data n b R K c z v B l) (hc : K^4 < c) (hsmall : K^5*|v| < c) :
    l ≤ k := by
  apply le_of_not_gt
  intro hlt
  obtain ⟨_,_,hb⟩ := h.separated g hK hc hlt
  exact hsmall.not_le (g.prod'.trans (by rw [pow_succ']; gcongr))

private lemma squeeze_lead (ha : 0 < a) (hab : a < b) (k : ℕ) (hk : 0 < k) :
    (lead b k-lead a k)*a < (k:ℤ)*(b-a)*lead b k ∧
    (k:ℤ)*(b-a)*lead a k < (lead b k-lead a k)*b := by
  have hb := ha.trans hab
  induction k with
  | zero => omega
  | succ k ih =>
    have h : (lead b k-lead a k)*a ≤ (k:ℤ)*(b-a)*lead b k ∧
        (k:ℤ)*(b-a)*lead a k ≤ (lead b k-lead a k)*b := by
      by_cases h : k=0
      · subst k; norm_num [lead]
      exact ⟨(ih (by omega)).1.le,(ih (by omega)).2.le⟩
    have hab' : 0 < b-a := by omega
    have hy : 0 < lead b k := by unfold lead; positivity
    have hx : 0 < lead a k := by unfold lead; positivity
    have hone : lead a (k+1)=4*a*lead a k := by unfold lead; rw [pow_succ]; ring
    have htwo : lead b (k+1)=4*b*lead b k := by unfold lead; rw [pow_succ]; ring
    rw [hone,htwo,Nat.cast_succ]
    have hk' : (0:ℤ) < k+1 := by omega
    constructor
    · linarith only [mul_le_mul_of_nonneg_right h.1 ha.le,
        show 0 < ((k:ℤ)+1)*(b-a)^2*lead b k by positivity]
    · linarith only [mul_le_mul_of_nonneg_right h.2 hb.le,
        show 0 < ((k:ℤ)+1)*(b-a)^2*lead a k by positivity]

private lemma equal_lead (h : Data n a R K c z w A k) (g : Data n b R K c z w B k)
    (ht : 2*K*|w| < c) : lead a k*A=lead b k*B := by
  have hc := h.pos
  have hh := abs_sub (n^(k+1)*R*z-lead b k*c^(k+1)*B) (n^(k+1)*R*z-lead a k*c^(k+1)*A)
  rw [show n^(k+1)*R*z-lead b k*c^(k+1)*B-(n^(k+1)*R*z-lead a k*c^(k+1)*A) =
    c^(k+1)*(lead a k*A-lead b k*B) by ring,abs_mul,abs_of_pos (pow_pos hc _),pow_succ c] at hh
  apply Classical.byContradiction
  intro hne
  have hl := le_mul_of_one_le_right (show 0 ≤ c^k*c by positivity)
    (Int.one_le_abs (sub_ne_zero.mpr hne))
  have hr := h.rem
  have hr' := g.rem
  rw [pow_succ c] at hr hr'
  linarith only [hh,hl,hr,hr',mul_lt_mul_of_pos_left ht (pow_pos hc k)]

private def weight (R a b K : ℤ) (k : ℕ) :=
  |2*R*((k:ℤ)+1)| * (|(k:ℤ)*(a-b)|+2*K)

private lemma equal_diff (hR : R ≠ 0) (h : Data n a R K c z w A k)
    (g : Data n b R K c z w B k) (hm : Match n a b R c w w k k A B)
    (ht : weight R a b K k * |w| < c) : A-B=k*(b-a)*w := by
  obtain ⟨J,hJ,hdiv⟩ := hm
  have hj : J=0 := (mul_eq_zero.mp (show J*c=0 by linarith only [hJ])).resolve_right h.pos.ne'
  subst J
  let X := 2*R*((k:ℤ)+1)
  have hx : X ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hR) (by omega)
  have hd : c ∣ X*((k:ℤ)*(a-b)*w+(A-B)) := by
    obtain ⟨u,hu⟩ := hdiv
    exact ⟨u,by unfold X; linear_combination hu⟩
  have he : |X*((k:ℤ)*(a-b)*w+(A-B))| < c := by
    rw [abs_mul]
    apply lt_of_le_of_lt _ ht
    unfold weight
    rw [mul_assoc |2*R*((k:ℤ)+1)|]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [h.small,g.small,abs_sub A B]
  have h0 := (mul_eq_zero.mp (div_zero hd he)).resolve_left hx
  linear_combination h0

theorem pair_small {n a b R K : ℤ} (hn : ¬Square n) (ha : 0 < a) (hab : a < b)
    (hR : R ≠ 0) (hK : 0 < K) (k l : ℕ) (hk : 0 < k) (_hl : 0 < l) :
    ∃ T : ℤ, 0<T ∧ ∀ {c z w v A B : ℤ}, T < c →
      Data n a R K c z w A k → Data n b R K c z v B l →
      Match n a b R c w v k l A B → T*|w| < c → T*|v| < c → False := by
  let X := lead a k
  let Y := lead b k
  let D := Y-X
  let S := (k:ℤ)*(b-a)*Y-D*a
  let U := (k:ℤ)*(b-a)*X-D*b
  let T := max (max (max 2 (2*K)) (max (K^4) (K^5)))
    (max (max (weight R a b K k) |n*R^2|) (max (cost n a R D S) (cost n b R D U)))
  refine ⟨T,by unfold T; omega,?_⟩
  intro c z w v A B hc h g hm hw hv
  have hk4 : K^4 < c := by unfold T at hc; omega
  have htw {t : ℤ} (ht : t ≤ T) : t*|w| < c :=
    (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans_lt hw
  have htv {t : ℤ} (ht : t ≤ T) : t*|v| < c :=
    (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans_lt hv
  have ht5 : K^5 ≤ T := by unfold T; omega
  have hkl := le_antisymm (equal_k hK g h hk4 (htw ht5)) (equal_k hK h g hk4 (htv ht5))
  subst l
  have h2 : 2 ≤ T := by unfold T; omega
  have hwv : w=v := by
    obtain ⟨J,hJ,_⟩ := hm
    exact sub_eq_zero.mp (div_zero (c:=c) ⟨J,by linarith only [hJ]⟩
      (by linarith only [abs_sub w v,htw h2,htv h2]))
  subst v
  have he : X*A=Y*B := equal_lead h g (htw (by unfold T; omega))
  have hd := equal_diff hR h g hm (htw (by unfold T; omega))
  have hN : |n*R^2| < c := by unfold T at hc; omega
  have hs : |w| < c := by linarith only [htw h2,h.nonzero]
  have hsu := squeeze_lead ha hab k hk
  have hS : S ≠ 0 := (sub_pos.mpr hsu.1).ne'
  have hU : U ≠ 0 := (sub_neg.mpr hsu.2).ne
  have he1 : D*(A-a*w)=S*w := by
    unfold S D
    linear_combination Y*hd-he
  have he2 : D*(B-b*w)=U*w := by
    unfold U D
    linear_combination X*hd-he
  have h1 := proportional (nonsquare_ne_zero hn) hS h hN hs (htw (by unfold T; omega)) he1
  have h2' := proportional (nonsquare_ne_zero hn) hU g hN hs (htw (by unfold T; omega)) he2
  exact hab.ne (mul_right_cancel₀ (pow_ne_zero 2 hR) (mul_left_cancel₀ h.pos.ne'
    (add_right_cancel (h1.symm.trans h2'))))

end Dn.PairRun
end

/-! Source module Dn.PairJoin -/
section
/-! Fixed pair in a polynomial window. The two reductions use a common
power of n. Their second-order congruences give Match exactly after the
bounded set of possible indices has been selected. -/

namespace Dn.PairRun
open Growing
set_option maxHeartbeats 1300000
variable {n a b R K c z w A v B T d : ℤ} {k l M : ℕ}

private def Form (n a K c z w A : ℤ) (M k : ℕ) : Prop :=
  Data n a (n^(M+2)) K c z w A k ∧ c ∣ w-n^(M+2)*z ∧
    SecondResidue n c z w (2*((k+1:ℤ)*((k:ℤ)*a*w+A))) (M+2)

private lemma forms (hn : ¬Square n) (ha : 0 < a) (M : ℕ) :
    ∃ C : ℤ, 0 < C ∧ ∀ {K s x c z d w e r : ℤ}, C ≤ K → C < c → s^2=a*c+n →
      FixedSeed n a c s d x z w e r M →
      ∃ (k : ℕ) (A : ℤ), k ≤ M+2 ∧ Form n a K c z w A M k := by
  choose f hf using fun k => get_data (M:=M) hn ha k
  obtain ⟨C,hC⟩ := ((Set.finite_Iic (M+2)).image f).bddAbove
  have hh (k : ℕ) (hk : k ≤ M+2) : f k ≤ C := hC ⟨k,hk,rfl⟩
  refine ⟨C,(hf 0).1.trans_le (hh 0 (by omega)),?_⟩
  intro K s x c z d w e r hK hc hs h
  obtain ⟨k,u,hk,hm,hu,hr,_,hw,hu'⟩ := h.shape
  cases k with
  | zero => omega
  | succ k =>
    have hk' : k ≤ M+2 := by omega
    have hc' := hh k hk'
    have hdata := (hf k).2 (hc'.trans hK) (hc'.trans_lt hc) h.pos h.entry h.low hs hu h.sq
      (by omega) hw hu'
    refine ⟨k,a*w+s*u,hk',hdata,h.first,?_⟩
    have he : r=2*((k+1:ℤ)*((k:ℤ)*a*w+(a*w+s*u))) := by
      rw [hr]
      unfold evenTerm
      push_cast
      ring
    rw [← he]
    exact h.second

private lemma form_match (h : Form n a K c z w A M k) (g : Form n b K c z v B M l) :
    Match n a b (n^(M+2)) c w v k l A B := by
  have hd : c ∣ w-v := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub h.2.1 g.2.1
  obtain ⟨J,hJ⟩ := hd
  refine ⟨J,by linarith only [hJ],?_⟩
  obtain ⟨q,hq⟩ := h.2.2
  obtain ⟨p,hp⟩ := g.2.2
  refine ⟨p-q,?_⟩
  apply mul_left_cancel₀ h.1.pos.ne'
  linear_combination hp-hq-n^(M+2)*n*hJ

private lemma positive_index (hK : 0 < K) (hn : |n| < c) (hc : (K^6+1)^3 < c)
    (hz : z^2=c*d+n) (hd : c^11 < d^3)
    (h : Data n a R K c z w A k) : 0 < k := by
  cases k with
  | succ k => omega
  | zero =>
    have hc0 := h.pos
    have hu := h.upper
    rw [pow_one] at hu
    have hm : |z| ≤ K^3*c^2 := by
      linarith only [hu,mul_le_mul_of_nonneg_left (h.mag_upper hK) (mul_pos hK hc0).le]
    have h1 := pow_le_pow_left₀ (abs_nonneg z) hm 2
    rw [sq_abs] at h1
    have hd' : d ≤ (K^6+1)*c^3 := by
      apply le_of_mul_le_mul_left _ hc0
      have hh : c ≤ c^4 := by
        simpa using pow_le_pow_right₀ (show 1 ≤ c from hc0) (show 1 ≤ 4 by decide)
      linarith only [h1,hz,hh,neg_le_abs n,hn]
    have hd0 : 0 ≤ d := by
      by_contra! hneg
      have h' : d^3 < 0 := by
        rw [show (3:ℕ)=2+1 by decide,pow_succ]
        exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hneg.ne) hneg
      exact (pow_pos hc0 11).not_le (hd.trans h').le
    have h2 := pow_le_pow_left₀ hd0 hd' 3
    have hc2 : c ≤ c^2 := by nlinarith only [hc0]
    linarith only [h2,hd,mul_lt_mul_of_pos_right (hc.trans_le hc2) (pow_pos hc0 9)]

def SmallCase (n a b : ℤ) : Prop :=
  ∀ {R K : ℤ}, R ≠ 0 → 0 < K → ∀ k l : ℕ, 0 < k → 0 < l →
    ∃ T : ℤ, 0 < T ∧ ∀ {c z w v A B : ℤ}, T < c → Data n a R K c z w A k →
      Data n b R K c z v B l → Match n a b R c w v k l A B →
      T*|w| < c → T*|v| < c → False

private lemma collect (M : ℕ) {P : ℕ → ℤ → Prop}
    (h : ∀ i, ∃ B, ∀ c, B<c → P i c) :
    ∃ B, ∀ c, B<c → ∀ i, i ≤ M → P i c := by
  choose f hf using h
  obtain ⟨B,hB⟩ := ((Set.finite_Iic M).image f).bddAbove
  exact ⟨B,fun c hc i hu => hf i c ((hB ⟨i,hu,rfl⟩).trans_lt hc)⟩

private lemma exclude (hn : ¬Square n) (ha : 0 < a) (hab : a < b)
    (hsmall : SmallCase n a b) (hK : 0 < K) (M : ℕ) :
    ∃ C : ℤ, ∀ c, C<c → ∀ k, k ≤ M+2 → ∀ l, l ≤ M+2 →
      ∀ {z w A v B d : ℤ}, z^2=c*d+n → c^11 < d^3 →
      Form n a K c z w A M k → Form n b K c z v B M l → False := by
  have hR : n^(M+2) ≠ 0 := pow_ne_zero _ (nonsquare_ne_zero hn)
  apply collect
  intro k
  apply collect
  intro l
  let L := max |n| ((K^6+1)^3)
  by_cases hkl : 0 < k ∧ 0 < l
  case neg =>
    refine ⟨L,?_⟩
    intro c hc z w A v B d hz hd h g
    obtain ⟨h0,h1⟩ := max_lt_iff.mp hc
    exact hkl ⟨positive_index hK h0 h1 hz hd h.1,positive_index hK h0 h1 hz hd g.1⟩
  obtain ⟨T,ht,hT⟩ := hsmall hR hK k l hkl.1 hkl.2
  obtain ⟨U,hU⟩ := pair_large hn ha hab hR hK k l hkl.1 hkl.2 T ht
  refine ⟨max T U,?_⟩
  intro c hc z w A v B d _ _ h g
  obtain ⟨h0,h1⟩ := max_lt_iff.mp hc
  have hm := form_match h g
  by_cases hlg : c ≤ T*|w| ∨ c ≤ T*|v|
  · exact hU h1 h.1 g.1 hm hlg
  push_neg at hlg
  exact hT h0 h.1 g.1 hm hlg.1 hlg.2

private lemma root {q : ℤ} (h : Square q) : ∃ t : ℤ, 0 ≤ t ∧ t^2=q := by
  obtain ⟨u,hu⟩ := h
  exact ⟨|u|,abs_nonneg _,by rw [sq_abs,hu]⟩

theorem pair_finite_of_small {n a b : ℤ} (hn : ¬Square n) (ha : 0 < a) (hab : a < b)
    (M : ℕ) (hsmall : SmallCase n a b) :
    {p ∈ slice n M | p.a=a ∧ p.b=b ∧ p.c^11 < p.d^3}.Finite := by
  obtain ⟨A,hA,hf⟩ := forms hn ha M
  obtain ⟨B,_,hg⟩ := forms hn (ha.trans hab) M
  let K := max A B
  have hK : 0 < K := hA.trans_le (le_max_left _ _)
  obtain ⟨C,hC⟩ := exclude hn ha hab hsmall hK M
  apply finite_if_c_bounded (n:=n) (M:=M) (fun _ hp => hp.1)
  refine ⟨max (max K C) (max (4*|n|) (max ((fixedCost n M)^(M+1)) |n^(2*(M+2)+1)|)),?_⟩
  rintro ⟨a',b',c,d⟩ ⟨⟨hv,hu⟩,ha',hb',hd⟩
  change a'=a at ha'
  change b'=b at hb'
  subst a' b'
  change d ≤ c^M at hu
  change c^11 < d^3 at hd
  change c ≤ _
  by_contra! hbig
  simp only [max_lt_iff] at hbig
  obtain ⟨⟨hc,hc'⟩,hn',hcost,hpow⟩ := hbig
  obtain ⟨s,hs0,hs⟩ := root hv.sac
  obtain ⟨t,ht0,ht⟩ := root hv.sbc
  obtain ⟨x,hx0,hx⟩ := root hv.sad
  obtain ⟨y,hy0,hy⟩ := root hv.sbd
  obtain ⟨z,hz0,hz⟩ := root hv.scd
  have hbc : b<c := hv.bc
  have hcd : c<d := hv.cd
  obtain ⟨w,e,r,hr⟩ := fixed_reduction hn ha (hab.trans hbc) hn' hcd hu hcost hpow
    hs0 hx0 hz0 hs hx hz
  obtain ⟨v,f,r',hr'⟩ := fixed_reduction hn (ha.trans hab) hbc hn' hcd hu hcost hpow
    ht0 hy0 hz0 ht hy hz
  obtain ⟨k,X,hk,hX⟩ := hf (le_max_left A B) ((le_max_left A B).trans_lt hc) hs hr
  obtain ⟨l,Y,hl,hY⟩ := hg (le_max_right A B) ((le_max_right A B).trans_lt hc) ht hr'
  exact hC c hc' k hk l hl hz hd hX hY

/-- For every fixed pair, only finitely many tuples are in the part of
the polynomial window above the eleven-thirds boundary. -/
theorem pair_finite {n a b : ℤ} (hn : ¬Square n) (ha : 0 < a) (hab : a < b) (M : ℕ) :
    {p ∈ slice n M | p.a=a ∧ p.b=b ∧ p.c^11 < p.d^3}.Finite :=
  pair_finite_of_small hn ha hab M (fun {_ _} hR hK k l hk hl =>
    pair_small hn ha hab hR hK k l hk hl)

end Dn.PairRun
end

/-! Source module Dn.GrowingReduction -/
section
/-!
The second and fourth reduced roots are scaled by n and 1, respectively.
They therefore have the same residue modulo c.  The third root contributes
the same residue after one step back up from a zero seed.
-/
namespace Dn.Growing
open Descent.Pell
set_option maxHeartbeats 1500000
variable {n p c s d x z q y t r K T w e B : ℤ}

lemma L_pos (hn : n ≠ 0) : 0 < L n :=
  mul_pos (sq_pos_of_pos (by positivity)) (C_pos hn (n^2) 1 (by decide))

lemma odd_bound (hn : n ≠ 0) (hp : 0 < p) (hc : 0 < c) (_hd : 0 < d)
    (ht : 0 < T) (hu : d^3 ≤ c^11)
    (h2 : c ≤ T*|B|) (h12 : |B| * (p*c)^2 ≤ L n*d) :
    (n^4*p)^3 ≤ n^12*(T*L n)^3*c := by
  have hL := L_pos hn
  have h3 : p^2*c^3 ≤ T*L n*d := by
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (p*c)),
      mul_le_mul_of_nonneg_left h12 ht.le]
  have h4 : p^6 ≤ (T*L n)^3*c^2 := by
    apply le_of_mul_le_mul_right _ (show 0<c^9 by positivity)
    linarith only [pow_le_pow_left₀ (by positivity) h3 3,
      mul_le_mul_of_nonneg_left hu (show 0 ≤ (T*L n)^3 by positivity)]
  have h5 : p^3 ≤ (T*L n)^3*c := by
    by_contra! h
    have h6 : 1 ≤ (T*L n)^3 := by
      have hh : 0 < (T*L n)^3 := by positivity
      omega
    linarith only [h4,mul_lt_mul_of_pos_right h (show 0 < (T*L n)^3*c by positivity),
      mul_lt_mul_of_pos_right h (show 0 < p^3 by positivity),
      mul_le_mul_of_nonneg_right h6 (show 0 ≤ (T*L n)^3*c^2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h5 (show 0 ≤ n^12 by positivity)]

lemma high_bound (hn : n ≠ 0) (hp : 0 < p) (hc : 0 < c)
    (_hK : 0 < K) (hpK : (8*L n)^3*K < p)
    (hu : d^3 ≤ c^11)
    (h4 : c^2 ≤ 8*|B| * |e|) (h12 : |B| * (p*c)^2 ≤ L n*d) :
    K*c < |e|^3 := by
  have hL := L_pos hn
  have h3 : p^2*c^4 ≤ 8*L n*d*|e| := by
    linarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg (p*c)),
      mul_le_mul_of_nonneg_right h12 (abs_nonneg e)]
  by_contra! hm
  have h5 : p ≤ p^6 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ p by omega) (show 1 ≤ 6 by decide)
  linarith only [pow_le_pow_left₀ (by positivity) h3 3,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ (8*L n)^3*|e|^3 by positivity),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ (8*L n)^3*c^11 by positivity),
    mul_lt_mul_of_pos_right (hpK.trans_le h5) (show 0 < c^12 by positivity)]

structure Small (n c w e : ℤ) : Prop where
  pos : 0 < e
  lt : e < c
  low : 2*|w| < c
  sq : w^2=c*e+n^5

lemma mk_small (hc : 4*|n^5| < c) (he : e ≠ 0)
    (hs : w^2=c*e+n^5) (hb : 8*|e| < c) : Small n c w e := by
  have hab := le_abs_self e
  have hc0 : 0 < c := by have := abs_nonneg e; omega
  have he0 : 0 < e := by
    by_contra! h
    have he' : e ≤ -1 := by omega
    linarith only [hs,mul_le_mul_of_nonneg_left he' hc0.le,le_abs_self (n^5),
      hc,sq_nonneg w,abs_nonneg (n^5)]
  have hc2 : 2*c ≤ c^2 := by nlinarith only [show 2 ≤ c by omega]
  refine ⟨he0,by omega,?_,hs⟩
  by_contra! h
  have h1 := pow_le_pow_left₀ hc0.le h 2
  rw [mul_pow,sq_abs] at h1
  linarith only [h1,hs,hc,le_abs_self (n^5),
    mul_lt_mul_of_pos_left (show 8*e < c by omega) hc0,
    hc2]

def Case (n p c s x z w e K : ℤ) : Prop :=
  (e=n^4*p ∧ e^3 ≤ K*c ∧ OddRoot n p c s x z w) ∨
    (∃ u : ℤ, u^2=p*e+n^5) ∧ (w=n*W p c s x z 2 ∨ K*c < e^3)

def cut (n : ℤ) := 8*n^2

lemma reduction (hn : ¬Square n) (hp : 0 < p) (hpc : 100*p < c)
    (hc : 100*|n| < c) (hc' : 4*|n^5| < c) (hpc' : 8*n^4*p < c)
    (hK : 0 < K) (hpK : (8*L n)^3*K < p) (hK' : n^12*(cut n*L n)^3 ≤ K)
    (hs : s^2=p*c+n) (hcd : c < d) (hd : c^3 ≤ d) (hu : d^3 ≤ c^11)
    (hp1 : lim n (cut n) < p)
    (hs0 : 0 ≤ s) (hx0 : 0 ≤ x) (hz0 : 0 ≤ z)
    (hx : x^2=p*d+n) (hz : z^2=c*d+n) :
    ∃ w e, Small n c w e ∧ c ∣ w-n^2*z ∧ Case n p c s x z w e K := by
  have hn0 := nonsquare_ne_zero hn
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have ht : 0 < cut n := by unfold cut; positivity
  let f := E n p c s x z d
  have hne : f 2 ≠ 0 := even_seed_nonzero hn hs hx hz 1
  have h12 := (two_steps hn0 hp (by omega) hs (by omega) hcd hd
    (((le_max_left _ _).trans_lt hp1).trans (show p<c by omega)) hs0 hx0 hz0 hx hz (L:=L n) rfl hne).1
  have hmod : c ∣ n*W p c s x z 2-n^2*z := by
    rw [mod2 hs]; exact ⟨-2*n*(s*x-p*z),by ring⟩
  rcases lt_or_ge (cut n*|f 2|) c with h2|h2
  · have hh := seed_squares hs hx hz 2
    change (U p c s x z 2)^2=p*f 2+n^3 ∧ (W p c s x z 2)^2=c*f 2+n^3 at hh
    refine ⟨n*W p c s x z 2,n^2*f 2,mk_small hc' (mul_ne_zero (pow_ne_zero 2 hn0) hne) ?_ ?_,
      hmod,Or.inr ⟨⟨n*U p c s x z 2,?_⟩,Or.inl rfl⟩⟩
    · linear_combination n^2*hh.2
    · rw [abs_mul,abs_of_nonneg (sq_nonneg _),←mul_assoc]
      exact h2
    · linear_combination n^2*hh.1
  have hu' : d ≤ c^4 := by
    by_contra! hh
    have hh' := pow_lt_pow_left₀ hh (by positivity) (show (3:ℕ) ≠ 0 by decide)
    linarith only [hu,hh',pow_le_pow_right₀ (show 1 ≤ c by omega) (show 11 ≤ 12 by decide)]
  rcases (high_steps hn0 hp hpc hs hc ht hcd hd hu' hp1 hs0 hx0 hz0 hx hz h2).2 with ho|hf
  · obtain ⟨v,hv⟩ := odd_root hn0 hs hx hz ho
    refine ⟨v,n^4*p,mk_small hc' (by positivity) ?_ ?_,?_,
      Or.inl ⟨rfl,(odd_bound hn0 hp hc0 hd0 ht hu h2 h12).trans
        (mul_le_mul_of_nonneg_right hK' hc0.le),hv⟩⟩
    · obtain ⟨α,_,hα,_,rfl,_⟩ := hv
      rw [mul_pow,mul_pow,hα,hs]; ring
    · rw [abs_of_pos (show 0 < n^4*p by positivity),←mul_assoc]; exact hpc'
    · obtain ⟨α,β,_,_,rfl,hv,_⟩ := hv
      obtain ⟨k,hk⟩ := hmod
      rw [hv] at hk
      refine ⟨k-n^2*β,?_⟩
      linear_combination hk
  · have hh := seed_squares hs hx hz 4
    change (U p c s x z 4)^2=p*f 4+n^5 ∧ (W p c s x z 4)^2=c*f 4+n^5 at hh
    have h4 := high_bound hn0 hp hc0 hK hpK hu hf.2 h12
    have hne4 : f 4 ≠ 0 := even_seed_nonzero hn hs hx hz 2
    have h8 : 8 ≤ cut n := by
      unfold cut
      have := sq_pos_of_ne_zero hn0
      omega
    have hsm := mk_small hc' hne4 hh.2
      ((mul_le_mul_of_nonneg_right h8 (abs_nonneg _)).trans_lt hf.1)
    refine ⟨_,_,hsm,mod4 hs,Or.inr ⟨⟨_,hh.1⟩,Or.inr ?_⟩⟩
    rw [←abs_of_pos hsm.pos]
    exact h4

end Dn.Growing
end

/-! Source module Dn.Growing -/
section
/-! Theorem 7 for a growing smallest entry through exponent 11/3. -/
namespace Dn.Growing
set_option maxHeartbeats 1500000
variable {n a b c d p q z r s t x y e w K : ℤ}

lemma twist (hn : ¬Square n) : ¬Square (n^9) := by
  rintro ⟨k,hk⟩
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast nonsquare_ne_zero hn
  have hh : IsSquare (n : ℚ) := by
    refine ⟨(k:ℚ)/n^4,?_⟩
    rw [div_mul_div_comm,eq_div_iff (by positivity),←sq (k:ℚ)]
    exact_mod_cast (show n*(n^4*n^4)=k^2 by rw [hk]; ring)
  obtain ⟨v,hv⟩ := Rat.isSquare_intCast_iff.mp hh
  exact hn ⟨v,by rw [sq,←hv]⟩

lemma distinct (hn : n ≠ 0) (hp : |n^5| < p)
    (hu : ∃ u : ℤ, u^2=p*e+n^5) : e ≠ n^4*p := by
  obtain ⟨u,hu⟩ := hu
  intro he
  rw [he] at hu
  have h0 : (u-n^2*p)*(u+n^2*p)=n^5 := by linear_combination hu
  have hn5 := abs_pos.mpr (pow_ne_zero 5 hn)
  have h1 := Int.le_of_dvd hn5 ((dvd_abs _ _).mpr
    ((abs_dvd _ _).mpr (show u-n^2*p ∣ n^5 from ⟨_,h0.symm⟩)))
  have h2 := Int.le_of_dvd hn5 ((dvd_abs _ _).mpr
    ((abs_dvd _ _).mpr (show u+n^2*p ∣ n^5 from ⟨u-n^2*p,by rw [mul_comm];exact h0.symm⟩)))
  have h3 : p ≤ n^2*p := le_mul_of_one_le_left (by omega)
    (show 1 ≤ n^2 by have := sq_pos_of_ne_zero hn; omega)
  rw [abs_le] at h1 h2
  omega

lemma sorted_gap (hn : ¬Square n) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hc : 2000*|n|^5 < c)
    (hr : Square (a*b+n)) (hs : Square (a*c+n)) (ht : Square (b*c+n))
    (hx : Square (a*d+n)) (hy : Square (b*d+n)) (hz : Square (c*d+n)) :
    c^3 ≤ 3000*|n|^4*d := by
  have hv : Valid n ⟨a,b,c,d⟩ := ⟨ha,hab,hbc,hcd,hr,hs,hx,ht,hy,hz⟩
  exact (le_mul_of_one_le_left (show 0 ≤ c^3 by have : 0<c := (by omega); positivity)
    (show 1 ≤ a^2 by nlinarith only [ha])).trans (cubic_gap hn hv hc)

lemma left_sq {u : ℤ} (hu : u^2=p*q+n) : Square (n^4*p*(n^4*q)+n^9) :=
  ⟨n^4*u,by linear_combination n^8*hu⟩

lemma right_sq (hu : ∃ u : ℤ, u^2=p*e+n^5) : Square (n^4*p*e+n^9) := by
  obtain ⟨u,hu⟩ := hu
  exact ⟨n^2*u,by linear_combination n^4*hu⟩

lemma even_bound (hn : ¬Square n)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (ha' : 2000*|n^9|^5 < a) (ha'' : |n^5| < a)
    (hr : r^2=a*b+n) (hs : s^2=a*c+n) (ht : t^2=b*c+n)
    (he : Small n c w e) (hu : ∃ u : ℤ, u^2=a*e+n^5) (hv : ∃ v : ℤ, v^2=b*e+n^5) :
    e^3 ≤ 3000*|n^9|^4*n^4*c := by
  have hn0 := nonsquare_ne_zero hn
  have hN : 0<n^4 := by positivity
  have hN1 : 1 ≤ n^4 := by omega
  have hna := le_mul_of_one_le_left ha.le hN1
  have hnc := le_mul_of_one_le_left (show 0 ≤ c by omega) hN1
  have h1 := mul_lt_mul_of_pos_left hab hN
  have h2 := mul_lt_mul_of_pos_left hbc hN
  have h3 := distinct hn0 ha'' hu
  have h4 := distinct hn0 (ha''.trans hab) hv
  have h5 := right_sq hu
  have h6 := right_sq hv
  have h7 := right_sq (show ∃ v : ℤ, v^2=c*e+n^5 from ⟨w,he.sq⟩)
  rw [mul_comm (n^4*c) e] at h7
  rw [mul_assoc (3000*|n^9|^4)]
  rcases lt_or_gt_of_ne h4 with h|h
  · have hh := pow_le_pow_left₀ he.pos.le h.le 3
    apply hh.trans
    rcases lt_or_gt_of_ne h3 with h'|h'
    · rw [mul_comm (n^4*a) e] at h5
      rw [mul_comm (n^4*b) e] at h6
      exact sorted_gap (twist hn) he.pos h' h1 h2 (by omega) h5 h6
        (left_sq hr) h7 (left_sq hs) (left_sq ht)
    · rw [mul_comm (n^4*b) e] at h6
      exact sorted_gap (twist hn) (by omega) h' h h2 (by omega) h5 (left_sq hr)
        h6 (left_sq hs) h7 (left_sq ht)
  · exact sorted_gap (twist hn) (by omega) h1 h (he.lt.trans_le hnc) (by omega)
      (left_sq hr) h5 h6 (left_sq hs) (left_sq ht) h7

lemma combine (hn : ¬Square n)
    (ha : 100*|n| < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha' : 2000*|n^9|^5 < a) (ha'' : |n^5| < a)
    (hr : r^2=a*b+n) (hs : s^2=a*c+n) (ht : t^2=b*c+n)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hx : x^2=a*d+n) (hy : y^2=b*d+n) (hz : z^2=c*d+n)
    (he : Small n c w e)
    (hK : 3000*|n^9|^4*n^4 ≤ K)
    (h1 : Case n a c s x z w e K) (h2 : Case n b c t y z w e K) : False := by
  have hn0 := nonsquare_ne_zero hn
  have ha0 : 0<a := by have := abs_nonneg n; omega
  have hr' : r^2=b*a+n := by rw [mul_comm b]; exact hr
  rcases h1 with ⟨hea,hle,ho⟩|⟨hu,hw⟩ <;> rcases h2 with ⟨heb,hle',ho'⟩|⟨hv,hw'⟩
  · exact hab.ne (mul_left_cancel₀ (pow_ne_zero 4 hn0) (hea.symm.trans heb))
  · exact mixed hn0 ha (by omega) (by omega) hbc hs ht hr hs0 ht0 hr0 hy hz ho
      (hw'.resolve_right hle.not_lt)
  · exact mixed hn0 (ha.trans hab) ha0 hbc (by omega) ht hs hr' ht0 hs0 hr0 hx hz ho'
      (hw.resolve_right hle'.not_lt)
  · have hh := (even_bound hn ha0 hab hbc ha' ha'' hr hs ht he hu hv).trans
      (mul_le_mul_of_nonneg_right hK (show 0 ≤ c by omega))
    exact same_two hn ha0 hab hbc hcd hs ht hr hx hy hz
      ((hw.resolve_right hh.not_lt).symm.trans (hw'.resolve_right hh.not_lt))

lemma separation (hn : n ≠ 0) (ha : 100*|n| < a) (hab : a < b) (hbc : b < c)
    (hr : r^2=a*b+n) (hs : s^2=a*c+n) (ht : t^2=b*c+n)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hirr : c ≠ a+b+2*r)
    (hlarge : 9*n^2*(100+8*n^4) < a) :
    100*b < c ∧ 8*n^4*b < c := by
  have hn0 := abs_pos.mpr hn
  have ha0 : 0<a := by omega
  have hb : 0<b := by omega
  let f := n*(a+b+c)+2*a*b*c-2*r*s*t
  have hne : f ≠ 0 := by
    intro he
    have hu := Gap.defect_identity hr hs ht
    change f*_=_ at hu
    rw [he,zero_mul,eq_comm] at hu
    have hv := (mul_eq_zero.mp hu).resolve_left (pow_ne_zero 2 hn)
    have h1 : (a+b-c-2*r)*(a+b-c+2*r)=0 := by linear_combination hv
    have h2 : a < 2*r := by
      by_contra! h
      linarith only [hr,pow_le_pow_left₀ (show 0 ≤ 2*r by omega) h 2,
        mul_le_mul_of_nonneg_left (show a+1 ≤ b by omega) ha0.le,ha,hn0,neg_le_abs n,sq_nonneg a]
    rcases mul_eq_zero.mp h1 with h|h <;> omega
  have h1 : a*b ≤ 9*n^2*c :=
    (le_mul_of_one_le_left (mul_pos ha0 hb).le (Int.one_le_abs hne)).trans
      (defect hn0 ha0 hab hbc (by omega) hr0 hs0 ht0 hr hs ht)
  have h2 : (100+8*n^4)*b < c := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 9*n^2 by positivity)
    linarith only [h1,mul_lt_mul_of_pos_right hlarge hb]
  constructor <;> linarith only [h2,show 0 ≤ n^4*b by positivity,hb]

lemma root {m : ℤ} (h : Square m) : ∃ t : ℤ, 0 ≤ t ∧ t^2=m := by
  obtain ⟨t,ht⟩ := h
  exact ⟨|t|,abs_nonneg _,by rw [sq_abs,ht]⟩

lemma uniq {w' e' : ℤ}
    (h1 : Small n c w e) (h2 : Small n c w' e')
    (hm : c ∣ w-n^2*z) (hm' : c ∣ w'-n^2*z) : w=w' ∧ e=e' := by
  have hc : 0 < c := h1.pos.trans h1.lt
  have hw : w=w' := by
    by_contra h
    have hd := dvd_sub hm hm'
    rw [sub_sub_sub_cancel_right] at hd
    have h3 := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h)) ((dvd_abs _ _).mpr hd)
    linarith only [h3,abs_sub w w',h1.low,h2.low]
  subst w'
  exact ⟨rfl,mul_left_cancel₀ hc.ne' (by linarith only [h1.sq,h2.sq])⟩

/-- Explicit uniform bound for the smallest entry, on nonregular triples
through exponent 11/3. -/
theorem eleven_thirds (hn : ¬Square n) :
    ∃ A : ℤ, ∀ q : Quad, Valid n q → q.d^3 ≤ q.c^11 → ¬Regular n q → q.a ≤ A := by
  let K := max (3000*|n^9|^4*n^4) (n^12*(cut n*L n)^3)
  have hn0 := nonsquare_ne_zero hn
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨max (max (100*|n|) (2000*|n^9|^5)) (max (max (4*|n^5|) (2000*|n|^5))
    (max (max (3000*|n|^4) (9*n^2*(100+8*n^4)))
    (max ((8*L n)^3*K) (lim n (cut n))))),?_⟩
  rintro ⟨a,b,c,d⟩ hv hu hirr
  change d^3 ≤ c^11 at hu
  by_contra! hh
  change _ < a at hh
  simp only [max_lt_iff] at hh
  obtain ⟨⟨ha,hth⟩,⟨h5,hc⟩,⟨hG,hm⟩,hk,hl⟩ := hh
  have ha0 : 0<a := hv.pos
  have hab : a<b := hv.ab
  have hbc : b<c := hv.bc
  have hcd : c<d := hv.cd
  obtain ⟨r,hr0,hr⟩ := root hv.sab
  obtain ⟨s,hs0,hs⟩ := root hv.sac
  obtain ⟨t,ht0,ht⟩ := root hv.sbc
  obtain ⟨x,hx0,hx⟩ := root hv.sad
  obtain ⟨y,hy0,hy⟩ := root hv.sbd
  obtain ⟨z,hz0,hz⟩ := root hv.scd
  change r^2=a*b+n at hr
  change s^2=a*c+n at hs
  change t^2=b*c+n at ht
  change x^2=a*d+n at hx
  change y^2=b*d+n at hy
  change z^2=c*d+n at hz
  have hgap := cubic_gap hn hv (hc.trans (hab.trans hbc))
  change a^2*c^3 ≤ 3000*|n|^4*d at hgap
  have hd : c^3 ≤ d := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha0)
    exact hgap.trans (mul_le_mul_of_nonneg_right
      (hG.le.trans (show a ≤ a^2 by nlinarith only [ha0])) (by omega))
  obtain ⟨hcb,hcb'⟩ := separation hn0 ha hab hbc hr hs ht hr0 hs0 ht0
    (fun h => hirr ⟨r,hr0,hr,h⟩) hm
  obtain ⟨w,e,he,hw,h1⟩ := reduction hn ha0 (by omega) (by omega) (by omega)
    ((mul_le_mul_of_nonneg_left hab.le (show 0 ≤ 8*n^4 by positivity)).trans_lt hcb')
    hK hk (le_max_right _ _) hs hcd hd hu hl hs0 hx0 hz0 hx hz
  obtain ⟨w',e',he',hw',h2⟩ := reduction hn (by omega) hcb (by omega) (by omega)
    hcb' hK (hk.trans hab) (le_max_right _ _) ht hcd hd hu (hl.trans hab) ht0 hy0 hz0 hy hz
  obtain ⟨rfl,rfl⟩ := uniq he he' hw hw'
  exact combine hn ha hab hbc hcd hth (by have := abs_nonneg (n^5); omega)
    hr hs ht hr0 hs0 ht0 hx hy hz he (le_max_left _ _) h1 h2

end Dn.Growing
end

/-! Source module Dn.AnyGrowing -/
section
/-!
Arbitrary polynomial growth, with the two arithmetic exclusions separated.
All reductions use the common denominator n^m, where m = M+1.
For the gap estimate we clear this denominator on all four entries.
-/
namespace Dn.Growing
set_option maxHeartbeats 1500000

def CommonEvenGoal (n : ℤ) : Prop :=
  ∀ {R K L : ℤ}, R ≠ 0 → 0 < K → 0 < L →
    ∃ A : ℤ, ∀ {a b c e w s t u v r k l : ℤ},
      A < a → 0 < a → a < b → b < c → 0 < e → b^3 ≤ K*c → e^3 ≤ K*c →
      w^2=c*e+n*R^2 → s^2=a*c+n → t^2=b*c+n →
      u^2=a*e+n*R^2 → v^2=b*e+n*R^2 → r^2=a*b+n →
      k ≠ 0 → l ≠ 0 → |k| ≤ L → |l| ≤ L →
      c ∣ L*((k^2*a-l^2*b)*w+k*s*u-l*t*v) → False

def MixedAnyGoal (n : ℤ) : Prop :=
  ∀ m : ℕ, ∃ A : ℤ, ∀ {p q c s t d x y z w e i j r : ℤ},
    A < p → A < q → 0 < p → 0 < q → p < c → q < c →
    s^2=p*c+n → t^2=q*c+n → r^2=p*q+n → 0 ≤ s → 0 ≤ t → 0 ≤ r →
    p*q ≤ 9*n^2*c → n*(p+q+c)+2*p*q*c-2*r*s*t ≠ 0 →
    OddReduction n p c s d x z w e i m → EvenReduction n q c t d y z w e j m →
    c ∣ n^m*(i-j) → False

variable {n a b c d p q r s t x y z e w u v R i j : ℤ} {m : ℕ}

private lemma nonsquare_scaled (hn : ¬Square n) (hR : R ≠ 0) : ¬Square (n*R^4) := by
  rintro ⟨k,hk⟩
  have hr0 : (R : ℚ) ≠ 0 := by exact_mod_cast hR
  have hh : IsSquare (n : ℚ) := by
    refine ⟨(k:ℚ)/R^2,?_⟩
    rw [div_mul_div_comm,eq_div_iff (by positivity),←sq (k:ℚ)]
    exact_mod_cast (show n*(R^2*R^2)=k^2 by rw [hk]; ring)
  obtain ⟨v,hv⟩ := Rat.isSquare_intCast_iff.mp hh
  exact hn ⟨v,by rw [sq,←hv]⟩

private lemma original_scaled (R : ℤ) (hu : u^2=p*q+n) :
    Square (R^2*p*(R^2*q)+n*R^4) := ⟨R^2*u,by linear_combination R^4*hu⟩

private lemma seed_scaled (hu : u^2=p*e+n*R^2) :
    Square (R^2*p*e+n*R^4) := ⟨R*u,by linear_combination R^2*hu⟩

def scaledGap (n R : ℤ) := 3000*|n*R^4|^4*R^2

/-- After adjoining the scaled seed, the gap bounds the larger of b and e. -/
theorem pair_gap_bound (hn : ¬Square n) (hR : R ≠ 0)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (he : 0 < e) (hec : e < c)
    (ha' : 2000*|n*R^4|^5 < a) (hea : e ≠ R^2*a) (heb : e ≠ R^2*b)
    (hr : r^2=a*b+n) (hs : s^2=a*c+n) (ht : t^2=b*c+n)
    (hu : u^2=a*e+n*R^2) (hv : v^2=b*e+n*R^2) (hw : w^2=c*e+n*R^2) :
    b^3 ≤ scaledGap n R*c ∧ e^3 ≤ scaledGap n R*c := by
  have hn' := nonsquare_scaled hn hR
  have hN := sq_pos_of_ne_zero hR
  have hN1 : 1 ≤ R^2 := by omega
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hnb := le_mul_of_one_le_left hb.le hN1
  have hnc := le_mul_of_one_le_left hc.le hN1
  have h1 := mul_lt_mul_of_pos_left hab hN
  have h2 := mul_lt_mul_of_pos_left hbc hN
  have h5 := seed_scaled hu
  have h6 := seed_scaled hv
  have h7 := seed_scaled hw
  rw [mul_comm (R^2*c) e] at h7
  have hmax : (max b e)^3 ≤ scaledGap n R*c := by
    rw [scaledGap,mul_assoc (3000*|n*R^4|^4)]
    rcases lt_or_gt_of_ne heb with h|h
    · refine (pow_le_pow_left₀ (hb.le.trans (le_max_left _ _)) (max_le hnb h.le) 3).trans ?_
      rcases lt_or_gt_of_ne hea with h'|h'
      · rw [mul_comm (R^2*a) e] at h5
        rw [mul_comm (R^2*b) e] at h6
        exact sorted_gap hn' he h' h1 h2 (by omega) h5 h6
          (original_scaled R hr) h7 (original_scaled R hs) (original_scaled R ht)
      · rw [mul_comm (R^2*b) e] at h6
        exact sorted_gap hn' (mul_pos hN ha) h' h h2 (by omega) h5 (original_scaled R hr)
          h6 (original_scaled R hs) h7 (original_scaled R ht)
    · rw [max_eq_right (hnb.trans h.le)]
      exact sorted_gap hn' (mul_pos hN ha) h1 h (hec.trans_le hnc) (by omega)
        (original_scaled R hr) h5 h6 (original_scaled R hs) (original_scaled R ht) h7
  exact ⟨(pow_le_pow_left₀ hb.le (le_max_left _ _) 3).trans hmax,
    (pow_le_pow_left₀ he.le (le_max_right _ _) 3).trans hmax⟩

def indexBound (R : ℤ) (m : ℕ) := 2*R^2*((m:ℤ)+1)

private lemma index_le {k : ℕ} (hR : R ≠ 0) (hk : 2*k ≤ m) :
    |(k:ℤ)| ≤ indexBound R m := by
  rw [abs_of_nonneg (Int.natCast_nonneg k)]
  have hh : 1 ≤ 2*R^2 := by have := sq_pos_of_ne_zero hR; omega
  exact le_trans (show (k:ℤ) ≤ m+1 by omega)
    (le_mul_of_one_le_left (by positivity) hh)

private lemma combine_even_mod {k l : ℕ} (m : ℕ)
    (h : c ∣ R*(evenTerm a s w u k-evenTerm b t w v l)) :
    c ∣ indexBound R m*(((k:ℤ)^2*a-(l:ℤ)^2*b)*w+k*s*u-l*t*v) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨R*((m:ℤ)+1)*f,?_⟩
  unfold evenTerm at hf
  unfold indexBound
  linear_combination R*((m:ℤ)+1)*hf

private lemma normalize_power (n : ℤ) (m : ℕ) : n^(2*m+1)=n*(n^m)^2 := by
  rw [pow_succ,←pow_mul,Nat.mul_comm m,mul_comm]

/-- One exclusion threshold works for all pairs of even reductions of
order at most m. The two coordinate signs may be arbitrary. -/
theorem even_any (hn : ¬Square n) (even : CommonEvenGoal n) (m : ℕ) :
    ∃ A : ℤ, ∀ {a b c d s t r x y z w e i j : ℤ},
      A < a → 0 < a → a < b → b < c → 0 < e → e < c →
      s^2=a*c+n → t^2=b*c+n → r^2=a*b+n → w^2=c*e+n^(2*m+1) →
      EvenReduction n a c s d x z w e i m → EvenReduction n b c t d y z w e j m →
      c ∣ n^m*(i-j) → False := by
  have hn0 := nonsquare_ne_zero hn
  have hR := pow_ne_zero m hn0
  have hK : 0 < scaledGap n (n^m) := by unfold scaledGap; positivity
  have hL : 0 < indexBound (n^m) m := by unfold indexBound; positivity
  obtain ⟨B,hB⟩ := even hR hK hL
  refine ⟨max B (max (2000*|n*(n^m)^4|^5) |n^(2*m+1)|),?_⟩
  intro a b c d s t r x y z w e i j hA ha hab hbc he hec hs ht hr hw hi hj hdiv
  simp only [max_lt_iff] at hA
  have hea := hi.distinct hn0 hA.2.2
  have heb := hj.distinct hn0 (hA.2.2.trans hab)
  obtain ⟨k,u,hk,hkm,hu,rfl,_⟩ := hi
  obtain ⟨l,v,hl,hlm,hv,rfl,_⟩ := hj
  rw [normalize_power] at hu hv hw
  obtain ⟨hb3,he3⟩ := pair_gap_bound hn hR ha hab hbc he hec hA.2.1 hea heb hr hs ht hu hv hw
  exact hB hA.1 ha hab hbc he hb3 he3 hw hs ht hu hv hr
    (by omega : (k : ℤ) ≠ 0) (by omega : (l : ℤ) ≠ 0)
    (index_le hR hkm) (index_le hR hlm) (combine_even_mod m hdiv)

/-- For a nonregular triple the defect does not vanish. Its integrality
gives enough separation to descend both pairs with any fixed threshold. -/
theorem nonregular_separation {T : ℤ} (hn : n ≠ 0)
    (ha : 100*|n| < a) (hab : a < b) (hbc : b < c)
    (hr : r^2=a*b+n) (hs : s^2=a*c+n) (ht : t^2=b*c+n)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hirr : c ≠ a+b+2*r) (hlarge : 9*n^2*T < a) :
    n*(a+b+c)+2*a*b*c-2*r*s*t ≠ 0 ∧ a*b ≤ 9*n^2*c ∧ T*b < c := by
  have hn0 := abs_pos.mpr hn
  have ha0 : 0<a := by omega
  have hb : 0<b := by omega
  let f := n*(a+b+c)+2*a*b*c-2*r*s*t
  have hne : f ≠ 0 := by
    intro he
    have hu := Gap.defect_identity hr hs ht
    change f*_=_ at hu
    rw [he,zero_mul,eq_comm] at hu
    have hv := (mul_eq_zero.mp hu).resolve_left (pow_ne_zero 2 hn)
    have h1 : (a+b-c-2*r)*(a+b-c+2*r)=0 := by linear_combination hv
    have h2 : a < 2*r := by
      by_contra! h
      linarith only [hr,pow_le_pow_left₀ (show 0 ≤ 2*r by omega) h 2,
        mul_le_mul_of_nonneg_left (show a+1 ≤ b by omega) ha0.le,ha,hn0,neg_le_abs n,sq_nonneg a]
    rcases mul_eq_zero.mp h1 with h|h <;> omega
  have h1 : a*b ≤ 9*n^2*c :=
    (le_mul_of_one_le_left (mul_pos ha0 hb).le (Int.one_le_abs hne)).trans
      (defect hn0 ha0 hab hbc (by omega) hr0 hs0 ht0 hr hs ht)
  refine ⟨hne,h1,?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 9*n^2 by positivity)
  linarith only [h1,mul_lt_mul_of_pos_right hlarge hb]

/-- The nonregular growing-entry case of Theorem 7, reduced to the two
uniform arithmetic exclusions for a common seed. -/
theorem growing_any (hn : ¬Square n) (M : ℕ)
    (even : CommonEvenGoal n) (mixed : MixedAnyGoal n) :
    ∃ A : ℤ, ∀ p ∈ slice n M, ¬Regular n p → p.a ≤ A := by
  have hn0 := nonsquare_ne_zero hn
  obtain ⟨E,hE⟩ := even_any hn even (M+1)
  obtain ⟨F,hF⟩ := mixed (M+1)
  refine ⟨max (max E F) (max (max (100*|n|) (9*n^2*scaledCut n 8 (M+1)))
    (max (descentThreshold n 8 M) (4*|n^(2*(M+1)+1)|))),?_⟩
  rintro ⟨a,b,c,d⟩ ⟨hv,hu⟩ hirr
  change d ≤ c^M at hu
  by_contra! hh
  change _ < a at hh
  simp only [max_lt_iff] at hh
  obtain ⟨⟨he,hf⟩,⟨ha',hlarge⟩,hdesc,hc'⟩ := hh
  have ha : 0 < a := hv.pos
  have hab : a < b := hv.ab
  have hbc : b < c := hv.bc
  have hcd : c < d := hv.cd
  have hb := ha.trans hab
  have hac := hab.trans hbc
  obtain ⟨r,hr0,hr⟩ := root hv.sab
  obtain ⟨s,hs0,hs⟩ := root hv.sac
  obtain ⟨t,ht0,ht⟩ := root hv.sbc
  obtain ⟨x,hx0,hx⟩ := root hv.sad
  obtain ⟨y,hy0,hy⟩ := root hv.sbd
  obtain ⟨z,hz0,hz⟩ := root hv.scd
  change r^2=a*b+n at hr
  change s^2=a*c+n at hs
  change t^2=b*c+n at ht
  change x^2=a*d+n at hx
  change y^2=b*d+n at hy
  change z^2=c*d+n at hz
  obtain ⟨hne,hbound,hsep⟩ := nonregular_separation hn0 ha' hab hbc hr hs ht hr0 hs0 ht0
    (fun h => hirr ⟨r,hr0,hr,h⟩) hlarge
  obtain ⟨w,e,i,j,h1,h2,hdiv,_⟩ := seed_pair hn (T:=8) (by decide)
    ha hab hbc (by have := abs_nonneg n; omega) hcd hu hdesc (hc'.trans hac) hsep
    hs0 ht0 hx0 hy0 hz0 hs ht hx hy hz
  rcases h1.shape with hi|hi <;> rcases h2.shape with hj|hj
  · have hec : e < c := by have := h1.small; have := h1.pos; omega
    exact hE he ha hab hbc h1.pos hec hs ht hr h1.sq hi hj hdiv
  · have hne' : n*(b+a+c)+2*b*a*c-2*r*t*s ≠ 0 := by
      rwa [show n*(b+a+c)+2*b*a*c-2*r*t*s=n*(a+b+c)+2*a*b*c-2*r*s*t by ring]
    have hdiv' : c ∣ n^(M+1)*(j-i) := by
      rw [←neg_sub i j,mul_neg,dvd_neg]
      exact hdiv
    exact hF (hf.trans hab) hf hb ha hbc hac ht hs (by rw [mul_comm b]; exact hr : r^2=b*a+n)
      ht0 hs0 hr0 (by rw [mul_comm b]; exact hbound) hne' hj hi hdiv'
  · exact hF hf (hf.trans hab) ha hb hac hbc hs ht hr hs0 ht0 hr0 hbound hne hi hj hdiv
  · exact hi.distinct hn0 hab.ne hj

end Dn.Growing
end

/-! Source module Dn.ShiftedSeed -/
section
/-! Section 6, the shifted small seed.

The common denominator is R. Choose the sign of U such that
|U+J*s| ≥ |s|. For V = U-J*s the two integral errors
D = V²-ae and E = sV-aw satisfy
  D + 2 J E = n (R²-J²),
  D s² + a n (e-a R²) = E (sV+aw).
The first identity bounds E in terms of D. The second excludes nonzero D
since |sV+aw| is small compared with s². It then excludes nonzero E since
e is small compared with |w|.
-/
namespace Dn.Growing
namespace Shifted
set_option maxHeartbeats 1000000
variable {a n R L w W e f c s U J V D E H A B K : ℤ}

private theorem choose_sign (U x : ℤ) :
    ∃ u : ℤ, u^2=U^2 ∧ |x| ≤ |u+x| := by
  by_cases h : |x| ≤ |U+x|
  · exact ⟨U,rfl,h⟩
  refine ⟨-U,by ring,?_⟩
  by_contra! h'
  have hu := abs_add_le (U+x) (-U+x)
  rw [show U+x+(-U+x)=2*x by ring,abs_mul,abs_of_pos (show (0:ℤ)<2 by decide)] at hu
  omega

private theorem scale (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (hc1 : 2*|n| < c) (hc2 : 2*|n*R^2| < c) (ht : 8*K^2*e < c)
    (hw : w^2=c*e+n*R^2) (hs : s^2=a*c+n) :
    K*e < |w| ∧ 2*K*|w| < c ∧ c ≤ 2*s^2 := by
  have hc' : c ≤ c*e := le_mul_of_one_le_right hc.le (by omega)
  have hl : c*e ≤ 2*w^2 := by linarith only [hw,hc2,hc',neg_le_abs (n*R^2)]
  have hu : w^2 ≤ 2*c*e := by linarith only [hw,hc2,hc',le_abs_self (n*R^2),hc]
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hh
    linarith only [hh,hl,mul_lt_mul_of_pos_right ht he,sq_nonneg (K*e)]
  · by_contra! h
    have hh := pow_le_pow_left₀ hc.le h 2
    rw [mul_pow,sq_abs] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hu (sq_nonneg K),mul_lt_mul_of_pos_left ht hc]
  · linarith only [hs,hc1,neg_le_abs n,mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hc.le]

private theorem residual (ha : 0 < a) (he : 0 < e) (hk : 0 < K)
    (hK : K = (H+1)*A+B+H) (hH : 0 ≤ H) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : K*e < |w|) (hc : 2*K*|w| < c) (hs : c ≤ 2*s^2)
    (hJ : J ≠ 0) (h0 : |D+2*J*E| ≤ H)
    (h1 : |s*V+a*w| ≤ A*|w|) (h2 : |a*n*(e-a*R^2)| ≤ B*e)
    (h3 : E=s*V-a*w)
    (h4 : D*s^2 + a*n*(e-a*R^2) = E*(s*V+a*w)) :
    D=0 ∧ E=0 := by
  have hw' : e < |w| := (le_mul_of_one_le_left he.le (by omega : 1 ≤ K)).trans_lt hw
  have hE : |E| ≤ H+|D| := by
    have h5 : |E| ≤ |2*J*E| := by
      rw [abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs (by omega))
    have h6 := abs_sub (D+2*J*E) D
    rw [add_sub_cancel_left] at h6
    omega
  have hD : D=0 := by
    by_contra hd
    have hd1 := Int.one_le_abs hd
    have h5 : |E| ≤ (H+1)*|D| := by
      linarith only [hE,le_mul_of_one_le_right hH hd1]
    have h6 : |D| * s^2 ≤ (H+1)*|D| * (A*|w|) + B*e := by
      rw [←abs_of_nonneg (sq_nonneg s),←abs_mul,eq_sub_of_add_eq h4]
      refine le_trans (abs_sub _ _) (add_le_add ?_ h2)
      rw [abs_mul]
      exact mul_le_mul h5 h1 (abs_nonneg _) (by positivity)
    have h7 : B*e ≤ |D| * (B*|w|) :=
      (mul_le_mul_of_nonneg_left hw'.le hB).trans (le_mul_of_one_le_left (by positivity) hd1)
    have h8 : s^2 ≤ K*|w| := by
      apply le_of_mul_le_mul_left _ (abs_pos.mpr hd)
      rw [hK]
      linarith only [h6,h7,show 0 ≤ |D| *H*|w| by positivity]
    linarith only [h8,hc,hs]
  refine ⟨hD,?_⟩
  rw [hD,abs_zero,add_zero] at hE
  rw [hD,zero_mul,zero_add] at h4
  by_contra h
  have h5 : |s*V+a*w| ≤ B*e := by
    rw [h4,abs_mul] at h2
    exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs h)).trans h2
  have h6 : |w| ≤ |2*a*w| := by
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs (by omega))
  have h7 := abs_sub (s*V+a*w) E
  rw [show s*V+a*w-E=2*a*w by linarith only [h3]] at h7
  rw [hK] at hw
  linarith only [hw,h5,h6,h7,hE,le_mul_of_one_le_right hH (show 1 ≤ e by omega),
    show 0 ≤ (H+1)*A*e by positivity]

end Shifted

/-- The nonzero shift of an asymptotically small root determines the seed
and the magnitude of the shift, with all denominators cleared. -/
theorem shifted {a n R L : ℤ} (ha : 0<a) (hn : n ≠ 0) (hR : R ≠ 0) (hL : 0<L) :
    ∃ T : ℤ, ∀ {w W e f c s U J : ℤ},
      T < c → 0 < c → 0 < e → T*e < c →
      w^2=c*e+n*R^2 → W=w+J*c → W^2=c*f+n*R^2 → U^2=a*f+n*R^2 →
      s^2=a*c+n → J ≠ 0 → |J| ≤ L → e=R^2*a ∧ J^2=R^2 := by
  let H := |n| *(R^2+L^2)
  let A := a*(2+2*L)+H
  let B := a*|n| *(1+a*R^2)
  let K := (H+1)*A+B+H
  have hn0 := abs_pos.mpr hn
  have hH : 0 < H := by unfold H; positivity
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨max (max (2*|n|) (2*|n*R^2|)) (8*K^2),?_⟩
  intro w W e f c s U J ht hc he hte hw hW hW' hU hs hj hj'
  have ht' := (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le).trans_lt hte
  simp only [max_lt_iff] at ht
  obtain ⟨hw1,hw2,hs1⟩ := Shifted.scale ha hc he ht.1.1 ht.1.2 ht' hw hs
  have hew : e ≤ |w| :=
    (le_mul_of_one_le_left he.le (show 1 ≤ K by omega)).trans hw1.le
  have hf : f=e+2*J*w+J^2*c := by
    apply mul_left_cancel₀ hc.ne'
    rw [hW] at hW'
    linear_combination hw-hW'
  obtain ⟨u,hu,hu'⟩ := Shifted.choose_sign U (J*s)
  let V := u-J*s
  let D := V^2-a*e
  let E := s*V-a*w
  have h0 : D+2*J*E = n*(R^2-J^2) := by
    unfold D E V
    linear_combination hu+hU+a*hf-J^2*hs
  have h1 : |n*(R^2-J^2)| ≤ H := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ hn0.le
    refine le_trans (abs_sub _ _) ?_
    have h := pow_le_pow_left₀ (abs_nonneg J) hj' 2
    rw [sq_abs] at h
    rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
    exact add_le_add_left h _
  have h2 : |s*V+a*w| ≤ A*|w| := by
    have hu1 : |s| ≤ |u+J*s| := by
      rw [abs_mul] at hu'
      exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hj)).trans hu'
    have h3 : V*(u+J*s) = a*e+2*J*a*w+n*(R^2-J^2) := by
      unfold V
      linear_combination hu+hU+a*hf-J^2*hs
    have h4 : |s*V| ≤ |a*e+2*J*a*w|+H := by
      calc
        |s*V| = |V| * |s| := by rw [abs_mul,mul_comm]
        _ ≤ |V| * |u+J*s| := mul_le_mul_of_nonneg_left hu1 (abs_nonneg _)
        _ ≤ _ := by
          rw [←abs_mul,h3]
          exact (abs_add_le _ _).trans (add_le_add_left h1 _)
    have h5 := abs_add_le (a*e) (2*J*a*w)
    simp only [abs_mul,abs_of_pos ha,abs_of_pos he,abs_of_pos (show (0:ℤ)<2 by decide)] at h5
    apply le_trans (abs_add_le _ _)
    rw [abs_mul a w,abs_of_pos ha]
    unfold A
    linarith only [h4,h5,mul_le_mul_of_nonneg_left hew ha.le,
      mul_le_mul_of_nonneg_right hj' (show 0 ≤ a*|w| by positivity),
      le_mul_of_one_le_right hH.le (show 1 ≤ |w| by omega)]
  have h3 : |a*n*(e-a*R^2)| ≤ B*e := by
    rw [abs_mul,abs_mul,abs_of_pos ha]
    unfold B
    rw [mul_assoc (a*|n|)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (abs_sub _ _)
    rw [abs_of_pos he,abs_of_nonneg (show 0 ≤ a*R^2 by positivity)]
    linarith only [le_mul_of_one_le_right (show 0 ≤ a*R^2 by positivity) (show 1 ≤ e by omega)]
  have h4 : D*s^2+a*n*(e-a*R^2)=E*(s*V+a*w) := by
    unfold D E
    linear_combination -a*e*hs+a^2*hw
  obtain ⟨hD,hE⟩ := Shifted.residual ha he hK rfl hH.le hA.le hB.le hw1 hw2 hs1 hj
    (by rw [h0]; exact h1) h2 h3 (show E=s*V-a*w from rfl) h4
  rw [hD,hE,zero_mul,zero_add,zero_mul] at h4
  rw [hD,hE,mul_zero,zero_add] at h0
  have he' := (mul_eq_zero.mp h4).resolve_left (mul_ne_zero ha.ne' hn)
  have hj'' := (mul_eq_zero.mp h0.symm).resolve_left hn
  exact ⟨by linarith only [he'],by linarith only [hj'']⟩

end Dn.Growing
end

/-! Source module Dn.CommonEvenBounds -/
section
/-!
Two even indices, uniform arithmetic estimates. We use N = n R² to allow
a denominator R² for the seed, and m = max b e. All estimates are integral.
The first residual is O(w/a) uniformly. When e is bounded, a second
residual is also O(w/a). Constants depend only on n,N,K and the seed bound.
-/
namespace Dn.Growing.Common
set_option maxHeartbeats 1300000
variable {n N K a c e w m p u : ℤ}

structure Scale (n N K a c e w m : ℤ) : Prop where
  hp : 0 < K
  ap : 0 < a
  ac : a < c
  am : a ≤ m
  an : |n| < a
  aN : 2*|N| < a
  ep : 0 < e
  em : e ≤ m
  mc : m^3 ≤ K*c
  wp : 0 < w
  ws : w^2=c*e+N

def D (n N : ℤ) := |n|+|n*N|+|N|+N^2
def F (n N K : ℤ) := 8*D n N*K + N^2
def H (n N K E : ℤ) := 8*D n N*K*E + F n N K ^ 2 + 2*|N| *F n N K

def G (N e w p u : ℤ) := 2*e*u-w*(2*e*p+N)
def Y (N e w p u : ℤ) := 4*e*p*G N e w p u + w*N^2

theorem Dnn (n N : ℤ) : 0 ≤ D n N := by unfold D; positivity
theorem Fnn (hK : 0 < K) (n N : ℤ) : 0 ≤ F n N K := by
  have := Dnn n N
  unfold F
  positivity
theorem Hnn (hK : 0 < K) (n N : ℤ) {E : ℤ} (hE : 0 ≤ E) : 0 ≤ H n N K E := by
  have := Dnn n N
  have := Fnn hK n N
  unfold H
  positivity

namespace Scale
variable (s : Scale n N K a c e w m)
include s

theorem cp : 0 < c := s.ap.trans s.ac
theorem mp : 0 < m := s.ap.trans_le s.am
theorem ae : 1 ≤ a := s.ap
theorem ee : 1 ≤ e := s.ep
theorem ce : c ≤ c*e := le_mul_of_one_le_right s.cp.le s.ee
theorem wl : c*e ≤ 2*w^2 := by linarith only [s.ws,s.ce,s.ac,s.aN,neg_le_abs N,abs_nonneg N]
theorem wu : w^2 ≤ 2*c*e := by linarith only [s.ws,s.ce,s.ac,s.aN,le_abs_self N,abs_nonneg N]

theorem residual (hp : a ≤ p) (hm : p ≤ m) : |n*p*e+n*N-p^2*N| ≤ (|n|+|n*N|+|N|)*m^2 := by
  have hp0 := s.ap.trans_le hp
  have hm0 := s.mp
  have he := s.ep
  have he' : p*e ≤ m^2 := by
    rw [sq]
    exact mul_le_mul hm s.em he.le hm0.le
  have h : 1 ≤ m^2 := one_le_pow₀ (by omega)
  apply (abs_sub _ _).trans
  apply (add_le_add_right (abs_add_le _ _) _).trans
  rw [abs_mul _ e,abs_mul n p,abs_mul (p^2) N,abs_of_pos hp0,abs_of_pos he,abs_of_nonneg (sq_nonneg p)]
  linarith only [mul_le_mul_of_nonneg_left he' (abs_nonneg n),
    mul_le_mul_of_nonneg_left h (abs_nonneg (n*N)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0.le hm 2) (abs_nonneg N)]

theorem residual_bound (hp : a ≤ p) (hm : p ≤ m) :
    a * |4*e*(e*(n*p*e+n*N-p^2*N)-p*N^2)| ≤ 8*D n N*K*e*w^2 := by
  have hD := Dnn n N
  have he := s.ep
  have hK := s.hp
  have ha := s.ap
  have hh : |e*(n*p*e+n*N-p^2*N)-p*N^2| ≤ e*D n N*m^2 := by
    have mp := s.mp
    have pp := s.ap.trans_le hp
    have hp' : p ≤ e*m^2 := by
      exact hm.trans ((show m ≤ m^2 by nlinarith only [mp]).trans
        (le_mul_of_one_le_left (sq_nonneg m) s.ee))
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos he,abs_of_pos pp,abs_of_nonneg (sq_nonneg N)]
    unfold D
    linarith only [mul_le_mul_of_nonneg_left (s.residual hp hm) he.le,
      mul_le_mul_of_nonneg_right hp' (sq_nonneg N)]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*e by positivity)]
  have ha' : a*m^2 ≤ K*c := by
    refine le_trans ?_ s.mc
    rw [pow_succ' m 2]; exact mul_le_mul_of_nonneg_right s.am (sq_nonneg m)
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*a*e by positivity),
    mul_le_mul_of_nonneg_left ha' (show 0 ≤ 4*D n N*e^2 by positivity),
    mul_le_mul_of_nonneg_left s.wl (show 0 ≤ 4*D n N*K*e by positivity)]

theorem identity (hu : u^2=(p*c+n)*(p*e+N)) :
    G N e w p u * (2*e*u+w*(2*e*p+N)) =
      4*e*(e*(n*p*e+n*N-p^2*N)-p*N^2) - w^2*N^2 := by
  unfold G
  linear_combination 4*e^2*hu - 4*e^2*p^2*s.ws - 4*e*p*N*s.ws

theorem G_bound (hp : a ≤ p) (hm : p ≤ m)
    (hu0 : 0 ≤ u) (hu : u^2=(p*c+n)*(p*e+N)) :
    a * |G N e w p u| ≤ F n N K * w := by
  have hp0 := s.ap.trans_le hp
  have he := s.ep
  have hw := s.wp
  have ha := s.ap
  have hK := s.hp
  have hD := Dnn n N
  have heap : a ≤ e*p := hp.trans (le_mul_of_one_le_left hp0.le s.ee)
  have he' : e ≤ e*p := le_mul_of_one_le_right he.le (by omega)
  have h1 : w*(e*p) ≤ 2*e*u+w*(2*e*p+N) := by
    have hh : e*p ≤ 2*e*p+N := by linarith only [heap,s.aN,abs_nonneg N,neg_le_abs N]
    exact (mul_le_mul_of_nonneg_left hh hw.le).trans (le_add_of_nonneg_left (by positivity))
  apply le_of_mul_le_mul_right _ (mul_pos hw (mul_pos he hp0))
  calc
    _ ≤ a * |G N e w p u * (2*e*u+w*(2*e*p+N))| := by
      rw [abs_mul,←mul_assoc a |G N e w p u|]
      exact mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) (by positivity)
    _ ≤ a * (|4*e*(e*(n*p*e+n*N-p^2*N)-p*N^2)| + |w^2*N^2|) := by
      rw [s.identity hu]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) ha.le
    _ ≤ _ := by
      rw [abs_of_nonneg (show 0 ≤ w^2*N^2 by positivity),F]
      linarith only [s.residual_bound hp hm,
        mul_le_mul_of_nonneg_left he' (show 0 ≤ 8*D n N*K*w^2 by positivity),
        mul_le_mul_of_nonneg_left heap (show 0 ≤ w^2*N^2 by positivity)]

theorem root_bound (hp : a ≤ p) (hm : p ≤ m)
    (hu0 : 0 ≤ u) (hu : u^2=(p*c+n)*(p*e+N)) :
    |u| ≤ 3*m*w := by
  have hp0 := s.ap.trans_le hp
  have he := s.ep
  have hw := s.wp
  have hc := s.cp
  have hm0 := s.mp
  have hp1 : 1 ≤ p := by omega
  have hpc : c ≤ p*c := le_mul_of_one_le_left hc.le hp1
  have hpe : p ≤ p*e := le_mul_of_one_le_right hp0.le s.ee
  have h1 : p*c+n ≤ 2*p*c := by linarith only [hpc,s.an,s.ac,le_abs_self n]
  have h2 : p*e+N ≤ 2*p*e := by linarith only [hpe,s.aN,hp,le_abs_self N,abs_nonneg N]
  have h3 : 0 ≤ p*e+N := by linarith only [hpe,s.aN,hp,neg_le_abs N,abs_nonneg N]
  rw [abs_of_nonneg hu0]
  by_contra! h
  linarith only [pow_lt_pow_left₀ h (by positivity) (show (2:ℕ) ≠ 0 by decide),
    hu,mul_le_mul h1 h2 h3 (by positivity),
    mul_le_mul_of_nonneg_left s.wl (sq_nonneg p),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp0.le hm 2) (sq_nonneg w),
    sq_nonneg (m*w)]

theorem Y_bound {E : ℤ} (he' : e ≤ E) (hp : a ≤ p) (hm : p ≤ m)
    (hu0 : 0 ≤ u) (hu : u^2=(p*c+n)*(p*e+N)) :
    a * |Y N e w p u| ≤ H n N K E * w := by
  have hw := s.wp
  have ha := s.ap
  have he := s.ep
  have hK := s.hp
  have hD := Dnn n N
  have hF := Fnn hK n N
  let g := G N e w p u
  have h1 : a*|g| ≤ F n N K*w := s.G_bound hp hm hu0 hu
  have h2 : |g| ≤ F n N K*w :=
    (le_mul_of_one_le_left (abs_nonneg _) s.ae).trans h1
  have h3 : a*|g| *|g| ≤ F n N K*w*(F n N K*w) :=
    mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hi : w*Y N e w p u = 4*e*(e*(n*p*e+n*N-p^2*N)-p*N^2) - g*g - 2*N*w*g := by
    have h := s.identity hu
    unfold Y g
    unfold G at h ⊢
    linear_combination h
  apply le_of_mul_le_mul_left _ hw
  rw [mul_left_comm w a,←abs_of_pos hw,←abs_mul,abs_of_pos hw,hi]
  apply le_trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add_right (abs_sub _ _) _)) ha.le)
  rw [abs_mul g,abs_mul _ g,abs_mul _ w,abs_mul 2 N,abs_of_pos hw,abs_of_pos (by decide : (0:ℤ)<2)]
  unfold H
  linarith only [h3,s.residual_bound hp hm,
    mul_le_mul_of_nonneg_left he' (show 0 ≤ 8*D n N*K*w^2 by positivity),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*|N| *w by positivity)]

end Scale
end Dn.Growing.Common
end

/-! Source module Dn.CommonEvenMod -/
section
/-!
The common congruence and its exact leading relation. The key uniform
bound is a J² ≤ C e, with J the integral quotient in the congruence.
It removes the need to pass to separate bounded and unbounded seeds.
-/
namespace Dn.Growing.Common
set_option maxHeartbeats 1300000
variable {n N R K L a b c e w m k l u v J : ℤ}

structure Pair (n N K L a b c e w m k l u v J : ℤ) : Prop where
  sc : Scale n N K a c e w m
  lp : 0 < L
  ab : a < b
  bm : b ≤ m
  kn : k ≠ 0
  ln : l ≠ 0
  kb : |k| ≤ L
  lb : |l| ≤ L
  up : 0 ≤ u
  vp : 0 ≤ v
  us : u^2=(a*c+n)*(a*e+N)
  vs : v^2=(b*c+n)*(b*e+N)
  je : L*((k^2*a-l^2*b)*w+k*u-l*v)=c*J

def S (L : ℤ) := L*(2*L^2+6*L)
def V (n N K L : ℤ) := 2*L^2*F n N K + 2*S L*K*|N|
def W (N K L : ℤ) := (4*|N| + 4*L^4*N^2)*(2*S L^2*K)
def lead (N a b e k l : ℤ) := 2*e*(k*(k+1)*a-l*(l+1)*b)+(k-l)*N

theorem no_square (hn : ¬Square n) {x y : ℤ} (hy : y ≠ 0) (h : x^2=n*y^2) : False := by
  have hy' : (y:ℚ) ≠ 0 := by exact_mod_cast hy
  have he : IsSquare (n:ℚ) := by
    refine ⟨(x:ℚ)/y,?_⟩
    rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hy' hy'),←sq,←sq]
    exact_mod_cast h.symm
  obtain ⟨v,hv⟩ := Rat.isSquare_intCast_iff.mp he
  exact hn ⟨v,by rw [sq,←hv]⟩

namespace Pair
variable (h : Pair n N K L a b c e w m k l u v J)
include h

theorem quotient : |J| * c ≤ S L * m * w := by
  have ha := h.sc.ap
  have hb := ha.trans h.ab
  have hc := h.sc.cp
  have hw := h.sc.wp
  have hm := h.sc.mp
  have hL := h.lp
  have h1 {p t : ℤ} (hp : 0 < p) (hp' : p ≤ m) (ht : |t| ≤ L) :
      |t^2*p| ≤ L^2*m := by
    rw [abs_mul,abs_of_pos hp,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht 2) hp' hp.le (sq_nonneg _)
  have hu := h.sc.root_bound le_rfl h.sc.am h.up h.us
  have hv := h.sc.root_bound h.ab.le h.bm h.vp h.vs
  have hk : |k*u| ≤ L*(3*m*w) := by
    rw [abs_mul]; exact mul_le_mul h.kb hu (abs_nonneg _) hL.le
  have hl : |l*v| ≤ L*(3*m*w) := by
    rw [abs_mul]; exact mul_le_mul h.lb hv (abs_nonneg _) hL.le
  have ht : |(k^2*a-l^2*b)*w| ≤ (L^2*m + L^2*m)*w := by
    rw [abs_mul,abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add (h1 ha h.sc.am h.kb) (h1 hb h.bm h.lb))) hw.le
  calc
    _ = |c*J| := by rw [abs_mul,abs_of_pos hc,mul_comm]
    _ ≤ L*((L^2*m + L^2*m)*w + L*(3*m*w) + L*(3*m*w)) := by
      rw [←h.je,abs_mul,abs_of_pos hL]
      apply mul_le_mul_of_nonneg_left _ hL.le
      exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht hk)) hl)
    _ = _ := by unfold S; ring

theorem quotient_one : a * |J| ≤ S L*K*w := by
  have ha := h.sc.ap
  have hm := h.sc.mp
  have hL := h.lp
  have hw := h.sc.wp
  have hS : 0 < S L := by unfold S; positivity
  have ham : a*m ≤ K*c := by
    refine le_trans ?_ h.sc.mc
    exact (mul_le_mul_of_nonneg_right h.sc.am hm.le).trans (by
      rw [←sq]; exact pow_le_pow_right₀ (by omega) (by decide))
  apply le_of_mul_le_mul_right _ h.sc.cp
  linarith only [mul_le_mul_of_nonneg_left h.quotient ha.le,
    mul_le_mul_of_nonneg_left ham (show 0 ≤ S L*w by positivity)]

theorem quotient_two : a * J^2 ≤ 2*S L^2*K*e := by
  have ha := h.sc.ap
  have hc := h.sc.cp
  have he := h.sc.ep
  have ham : a*m^2 ≤ K*c := by
    refine le_trans ?_ h.sc.mc
    rw [pow_succ' m 2]
    exact mul_le_mul_of_nonneg_right h.sc.am (sq_nonneg m)
  have hh := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hc.le) h.quotient 2
  rw [mul_pow,sq_abs] at hh
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hc)
  linarith only [mul_le_mul_of_nonneg_left hh ha.le,
    mul_le_mul_of_nonneg_left h.sc.wu (show 0 ≤ a * S L^2*m^2 by positivity),
    mul_le_mul_of_nonneg_left ham (show 0 ≤ 2*S L^2*c*e by positivity)]

theorem leading_identity :
    (2*J*w-L*lead N a b e k l)*w = L*(k*G N e w a u-l*G N e w b v) + 2*J*N := by
  unfold G lead
  linear_combination 2*J*h.sc.ws - 2*e*h.je

theorem leading (ha : V n N K L < a) : 2*J*w = L*lead N a b e k l := by
  have ha' := h.sc.ap
  have hL := h.lp
  have hw := h.sc.wp
  have h1 := h.sc.G_bound le_rfl h.sc.am h.up h.us
  have h2 := h.sc.G_bound h.ab.le h.bm h.vp h.vs
  have h3 : a * |k*G N e w a u-l*G N e w b v| ≤ 2*L*(F n N K*w) := by
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) ha'.le).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul h.kb h1 (show 0 ≤ a*|G N e w a u| by positivity) hL.le,
      mul_le_mul h.lb h2 (show 0 ≤ a*|G N e w b v| by positivity) hL.le]
  have h4 : a * |(2*J*w-L*lead N a b e k l)*w| ≤ V n N K L*w := by
    rw [h.leading_identity]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha'.le).trans ?_
    rw [abs_mul L,abs_of_pos hL,abs_mul _ N,abs_mul 2 J,abs_of_pos (by decide : (0:ℤ)<2)]
    unfold V
    linarith only [mul_le_mul_of_nonneg_left h3 hL.le,
      mul_le_mul_of_nonneg_left h.quotient_one (abs_nonneg N)]
  by_contra hh
  have h5 := le_mul_of_one_le_right ha'.le (Int.one_le_abs (sub_ne_zero.mpr hh))
  rw [abs_mul,abs_of_pos hw,←mul_assoc] at h4
  exact (ha.trans_le h5).not_le (le_of_mul_le_mul_right h4 hw)

theorem J_zero (hn : ¬Square n) (hR : R ≠ 0) (hN : N=n*R^2)
    (h₁ : V n N K L < a) (h₂ : W N K L < a) : J = 0 := by
  have hn0 := nonsquare_ne_zero hn
  have hN0 : N ≠ 0 := hN.symm ▸ mul_ne_zero hn0 (pow_ne_zero _ hR)
  have hL := h.lp
  have ha := h.sc.ap
  have he := h.sc.ep
  have hK := h.sc.hp
  have hkl : |k-l| ≤ 2*L := (abs_sub _ _).trans (by linarith only [h.kb,h.lb])
  let Z := 4*J^2*N - (L*(k-l)*N)^2
  let X := k*(k+1)*a-l*(l+1)*b
  have hd : e ∣ Z := by
    refine ⟨2*L*X*(2*J*w + L*(k-l)*N) - 4*J^2*c,?_⟩
    unfold Z X
    have hh := h.leading h₁
    unfold lead at hh
    linear_combination (2*J*w+L*(k-l)*N)*hh - 4*J^2*h.sc.ws
  by_contra hj
  have hz : Z ≠ 0 := by
    intro hz
    have hq : (2*J)^2=N*(L*(k-l))^2 := by
      apply mul_right_cancel₀ hN0
      unfold Z at hz
      linarith only [hz]
    have hne : R*(L*(k-l)) ≠ 0 := by
      intro heq
      have hh := (mul_eq_zero.mp heq).resolve_left hR
      rw [hh] at hq
      exact hj (by simpa using hq)
    exact no_square hn hne (x:=2*J) (by rw [hq,hN]; ring)
  have hd' := Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr hd)
  have hZ : |Z| ≤ (4*|N| + 4*L^4*N^2)*J^2 := by
    unfold Z
    refine (abs_sub _ _).trans ?_
    rw [abs_mul _ N,abs_of_nonneg (show 0 ≤ 4*J^2 by positivity),
      abs_of_nonneg (sq_nonneg (L*(k-l)*N))]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hkl 2
    rw [sq_abs] at hsq
    have hj1 : 1 ≤ J^2 := by have := sq_pos_of_ne_zero hj; omega
    linarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ L^2*N^2 by positivity),
      mul_le_mul_of_nonneg_left hj1 (show 0 ≤ 4*L^4*N^2 by positivity)]
  unfold W at h₂
  linarith only [mul_le_mul_of_nonneg_left (hd'.trans hZ) ha.le,
    mul_le_mul_of_nonneg_left h.quotient_two (show 0 ≤ 4*|N| + 4*L^4*N^2 by positivity),
    mul_lt_mul_of_pos_right h₂ he]

end Pair
end Dn.Growing.Common
end

/-! Source module Dn.CommonEvenRigid -/
section
/-!
Rigidity of the signed indices. If they differ, the seed is bounded by the
exact leading relation. The next residual estimate forces the second
index equation, and hence equality of the indices. The common shift would
give a rational square root of n.
-/
namespace Dn.Growing.Common
set_option maxHeartbeats 1300000
variable {n N R K L a b c e w m k l u v J r : ℤ}

def seedMax (N L : ℤ) := 2*L*|N|
def Z (n N K L : ℤ) :=
  L*(L+1)*(2*L*H n N K (seedMax N L)) + L*seedMax N L

namespace Pair
variable (h : Pair n N K L a b c e w m k l u v J)
include h

theorem leading_bound (h₀ : lead N a b e k l = 0) :
    |2*e*(k*(k+1)*a-l*(l+1)*b)| ≤ seedMax N L := by
  have he : 2*e*(k*(k+1)*a-l*(l+1)*b) = -((k-l)*N) := by
    unfold lead at h₀
    linarith only [h₀]
  rw [he,abs_neg,abs_mul,seedMax]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith only [h.kb,h.lb]))
    (abs_nonneg _)

theorem weighted (h₀ : lead N a b e k l = 0) (hj : J=0) :
    k*G N e w a u = l*G N e w b v := by
  have hi := h.leading_identity
  rw [h₀,hj] at hi
  apply mul_left_cancel₀ h.lp.ne'
  linarith only [hi]

theorem next_bound (hN : N ≠ 0) (h₀ : lead N a b e k l = 0)
    (hj : J=0) (he : e ≤ seedMax N L) :
    a * |k*b-l*a| ≤ 2*L*H n N K (seedMax N L)*b := by
  let B := H n N K (seedMax N L)
  have he' := h.sc.ep.le.trans he
  have hB : 0 ≤ B := Hnn h.sc.hp n N he'
  have ha := h.sc.ap
  have hb := ha.trans h.ab
  have hw := h.sc.wp
  have hL := h.lp
  have hN' : 1 ≤ N^2 := by have := sq_pos_of_ne_zero hN; omega
  have h₁ : a*|Y N e w a u| ≤ B*w := h.sc.Y_bound he le_rfl h.sc.am h.up h.us
  have h₂ : a*|Y N e w b v| ≤ B*w := h.sc.Y_bound he h.ab.le h.bm h.vp h.vs
  have hk : |k*b| ≤ L*b := by
    rw [abs_mul,abs_of_pos hb]
    exact mul_le_mul_of_nonneg_right h.kb hb.le
  have hl : |l*a| ≤ L*b := by
    rw [abs_mul,abs_of_pos ha]
    exact mul_le_mul h.lb h.ab.le ha.le hL.le
  have heq : (k*b-l*a)*w*N^2 = k*b*Y N e w a u - l*a*Y N e w b v := by
    unfold Y
    linear_combination -4*e*a*b*h.weighted h₀ hj
  have hmul := mul_le_mul hk h₁ (show 0 ≤ a*|Y N e w a u| by positivity)
    (show 0 ≤ L*b by positivity)
  have hmul' := mul_le_mul hl h₂ (show 0 ≤ a*|Y N e w b v| by positivity)
    (show 0 ≤ L*b by positivity)
  change _ ≤ 2*L*B*b
  apply le_of_mul_le_mul_right _ hw
  calc
    _ ≤ a*|(k*b-l*a)*w*N^2| := by
      rw [abs_mul,abs_mul,abs_of_pos hw,abs_of_nonneg (sq_nonneg N),mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hN') ha.le
    _ ≤ _ := by
      rw [heq]
      refine (mul_le_mul_of_nonneg_left (abs_sub _ _) ha.le).trans ?_
      rw [abs_mul (k*b),abs_mul (l*a)]
      linarith only [hmul,hmul']

theorem same_index (hN : N ≠ 0) (h₀ : lead N a b e k l = 0)
    (hj : J=0) (ha' : Z n N K L < a) : k=l := by
  by_contra hne
  have he := h.sc.ep
  have ha := h.sc.ap
  have hb := ha.trans h.ab
  have hL := h.lp
  let X := k*(k+1)*a-l*(l+1)*b
  have hh : |2*e*X| ≤ seedMax N L := h.leading_bound h₀
  have hx : X ≠ 0 := by
    intro hx
    have hi : 2*e*X+(k-l)*N=0 := h₀
    rw [hx,mul_zero,zero_add] at hi
    exact (mul_ne_zero (sub_ne_zero.mpr hne) hN) hi
  rw [abs_mul,abs_of_pos (show (0:ℤ)<2*e by positivity)] at hh
  have he' : e ≤ seedMax N L :=
    (show e ≤ 2*e by omega).trans
      ((le_mul_of_one_le_right (by positivity) (Int.one_le_abs hx)).trans hh)
  have hx' : |X| ≤ seedMax N L := (le_mul_of_one_le_left (abs_nonneg _) (by omega)).trans hh
  have hk : |k*(k+1)| ≤ L*(L+1) := by
    rw [abs_mul]
    exact mul_le_mul h.kb ((abs_add_le k 1).trans
      (by rw [abs_one]; linarith only [h.kb])) (abs_nonneg _) hL.le
  have hm := h.next_bound hN h₀ hj he'
  let z := k^2*(k+1)-l^2*(l+1)
  have hz : z ≠ 0 := fun h' => hne (Descent.index_rigidity h.kn h.ln (sub_eq_zero.mp h'))
  have hid : z*b = k*(k+1)*(k*b-l*a) + l*X := by unfold z X; ring
  have hbound : a*|z*b| ≤ Z n N K L * b := by
    rw [hid]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha.le).trans ?_
    rw [abs_mul (k*(k+1)),abs_mul l]
    have h₁ := mul_le_mul hk hm (show 0 ≤ a*|k*b-l*a| by positivity)
      (show 0 ≤ L*(L+1) by positivity)
    have h₂ := mul_le_mul h.lb hx' (abs_nonneg _) hL.le
    unfold Z
    linarith only [h₁,mul_le_mul h.ab.le h₂ (show 0 ≤ |l| *|X| by positivity) hb.le]
  rw [abs_mul,abs_of_pos hb,←mul_assoc] at hbound
  exact (ha'.trans_le (le_mul_of_one_le_right ha.le (Int.one_le_abs hz))).not_le
    (le_of_mul_le_mul_right hbound hb)

theorem no_equal (hn : ¬Square n) (hR : R ≠ 0) (hN : N=n*R^2)
    (hr : r^2=a*b+n) (h₀ : lead N a b e k l = 0) (hj : J=0) (hkl : k=l) : False := by
  have hm : 2*e*k*(k+1)*(a-b)=0 := by
    unfold lead at h₀
    rw [←hkl] at h₀
    linear_combination h₀
  have hk : k = -1 := by
    have he := h.sc.ep
    have h₁ := (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr h.ab.ne)
    have h₂ := (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero (by positivity) h.kn)
    omega
  have hd : u-a*w = v-b*w := by
    have he := h.je
    rw [←hkl,hk,hj,mul_zero] at he
    have h' := (mul_eq_zero.mp he).resolve_left h.lp.ne'
    linarith only [h']
  let q := u-a*w
  have h₁ : (q+a*w)^2=(a*c+n)*(a*e+N) := by
    unfold q
    rw [sub_add_cancel,h.us]
  have h₂ : (q+b*w)^2=(b*c+n)*(b*e+N) := by
    unfold q
    rw [hd,sub_add_cancel,h.vs]
  have hq : q^2 = N*r^2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.ab.ne')
    linear_combination b*h₁-a*h₂+(b-a)*a*b*h.sc.ws-(b-a)*N*hr
  have hr0 : r ≠ 0 := by
    have ha := h.sc.ap
    have hb := ha.trans h.ab
    have h1 : a ≤ a*b := le_mul_of_one_le_right ha.le (by omega)
    intro h0
    rw [h0] at hr
    linarith only [hr,h1,h.sc.an,neg_le_abs n]
  exact no_square hn (mul_ne_zero hR hr0) (x:=q) (by rw [hq,hN]; ring)

end Pair
end Dn.Growing.Common
end

/-! Source module Dn.CommonEven -/
section
/-!
The common even obstruction from §5. Arbitrary signs of w,s,t,u,v are
absorbed in the signed indices k,l. No asymptotic or prime-factor
conditions are imposed on the seed.
-/
namespace Dn.Growing
set_option maxHeartbeats 1300000
open Common

private theorem abs_index (x : ℤ) : ∃ t : ℤ, t^2=1 ∧ x=t*|x| := by
  rcases le_or_gt 0 x with h|h
  · exact ⟨1,by decide,by rw [abs_of_nonneg h,one_mul]⟩
  · exact ⟨-1,by decide,by rw [abs_of_neg h]; ring⟩

private theorem sign_abs {x : ℤ} (h : x^2 = 1) : |x| = 1 := by
  have h' : |x|^2=1 := by rw [sq_abs,h]
  nlinarith only [h',abs_nonneg x]

/-- With bounded nonzero signed indices, a common even seed and the
first congruence force a uniform bound for the smallest entry a. -/
theorem common_even {n R K L : ℤ} (hn : ¬Square n) (hR : R ≠ 0) (hK : 0 < K) (hL : 0 < L) :
    ∃ A : ℤ, ∀ {a b c e w s t u v r k l : ℤ},
    A < a → 0 < a → a < b → b < c → 0 < e → b^3 ≤ K*c → e^3 ≤ K*c →
    w^2=c*e+n*R^2 → s^2=a*c+n → t^2=b*c+n → u^2=a*e+n*R^2 →
    v^2=b*e+n*R^2 → r^2=a*b+n → k≠0 → l≠0 → |k| ≤ L → |l| ≤ L →
    c ∣ L*((k^2*a-l^2*b)*w+k*s*u-l*t*v) → False := by
  let N := n*R^2
  have hN : N ≠ 0 := mul_ne_zero (nonsquare_ne_zero hn) (pow_ne_zero _ hR)
  refine ⟨max (max |n| (2*|N|)) (max (Common.V n N K L)
    (max (Common.W N K L) (Common.Z n N K L))),?_⟩
  intro a b c e w s t u v r k l hA ha hab hbc he hb' he' hw hs ht hu hv hr hk hl hk' hl' hd
  simp only [max_lt_iff] at hA
  obtain ⟨⟨han,haN⟩,h₁,h₂,h₃⟩ := hA
  obtain ⟨J,hJ⟩ := hd
  let m := max b e
  have hc := (ha.trans hab).trans hbc
  have hce : c ≤ c*e := le_mul_of_one_le_right hc.le (by omega)
  change w^2=c*e+N at hw
  change u^2=a*e+N at hu
  change v^2=b*e+N at hv
  have hw0 : w ≠ 0 := by
    intro hz
    rw [hz] at hw
    linarith only [hw,hce,hbc,hab,haN,abs_nonneg N,neg_le_abs N]
  have hmc : m^3 ≤ K*c := by
    unfold m
    rcases le_total b e with h|h
    · rw [max_eq_right h]; exact he'
    · rw [max_eq_left h]; exact hb'
  have hsc : Common.Scale n N K a c e |w| m :=
    ⟨hK,ha,hab.trans hbc,hab.le.trans (le_max_left _ _),han,haN,he,le_max_right _ _,
      hmc,abs_pos.mpr hw0,by rw [sq_abs,hw]⟩
  obtain ⟨γ,hγ,hwγ⟩ := abs_index w
  obtain ⟨α,hα,hα'⟩ := abs_index (s*u)
  obtain ⟨β,hβ,hβ'⟩ := abs_index (t*v)
  have heq : L*(((γ*α*k)^2*a-(γ*β*l)^2*b)*|w| + γ*α*k*|s*u| - γ*β*l*|t*v|) = c*(γ*J) := by
    rw [mul_pow,mul_pow,mul_pow,mul_pow,hγ,hα,hβ]
    have h' := congrArg (fun q : ℤ => γ*q) hJ
    dsimp at h'
    rw [mul_assoc k s u,mul_assoc l t v,hwγ,hα',hβ'] at h'
    linear_combination h'-L*(k^2*a-l^2*b)*|w| *hγ
  have hk'' : |γ*α*k| = |k| := by
    rw [abs_mul,abs_mul,sign_abs hγ,sign_abs hα,one_mul,one_mul]
  have hl'' : |γ*β*l| = |l| := by
    rw [abs_mul,abs_mul,sign_abs hγ,sign_abs hβ,one_mul,one_mul]
  have hp : Pair n N K L a b c e |w| m (γ*α*k) (γ*β*l) |s*u| |t*v| (γ*J) :=
    ⟨hsc,hL,hab,le_max_left _ _,abs_pos.mp (by rw [hk'']; exact abs_pos.mpr hk),
      abs_pos.mp (by rw [hl'']; exact abs_pos.mpr hl),hk''.trans_le hk',hl''.trans_le hl',
      abs_nonneg _,abs_nonneg _,by rw [sq_abs,mul_pow,hs,hu],by rw [sq_abs,mul_pow,ht,hv],heq⟩
  have hj := hp.J_zero hn hR rfl h₁ h₂
  have h0 := hp.leading h₁
  rw [hj,mul_zero,zero_mul] at h0
  have hm := (mul_eq_zero.mp h0.symm).resolve_left hL.ne'
  exact hp.no_equal hn hR rfl hr hm hj (hp.same_index hN hm hj h₃)

end Dn.Growing
end

/-! Source module Dn.CommonFixedBounds -/
section
/-!
The common even obstruction with a fixed first entry. The scale now uses b.
The uniform estimate for the first radical product has an extra parameter
i ≤ min(b,e), so the entire range of large seeds is covered.
-/
namespace Dn.Growing.Common
set_option maxHeartbeats 1300000
variable {n N R K L a b c e w m k l u v J : ℤ}

structure FixedPair (n N K L a b c e w m k l u v J : ℤ) : Prop where
  sc : Scale n N K b c e w m
  lp : 0 < L
  ap : 0 < a
  ab : a < b
  kn : k ≠ 0
  ln : l ≠ 0
  kb : |k| ≤ L
  lb : |l| ≤ L
  up : 0 ≤ u
  vp : 0 ≤ v
  us : u^2=(a*c+n)*(a*e+N)
  vs : v^2=(b*c+n)*(b*e+N)
  je : L*((k^2*a-l^2*b)*w+k*u-l*v)=c*J

namespace FixedPair
variable (h : FixedPair n N K L a b c e w m k l u v J)
include h

theorem am : a ≤ m := h.ab.le.trans h.sc.am

theorem root_est {p : ℤ} (hap : a ≤ p) (hN : |N| ≤ p) : |u| ≤ 3*p*w := by
  have ha := h.ap
  have hp := ha.trans_le hap
  have hc := h.sc.cp
  have he := h.sc.ep
  have hw := h.sc.wp
  have hc' : c ≤ a*c := le_mul_of_one_le_left hc.le (by omega)
  have h₁ : 0 < a*c+n := by linarith only [h.sc.an,h.sc.ac,hc',neg_le_abs n]
  have h₂ : 0 ≤ a*e+N := by
    apply nonneg_of_mul_nonneg_right _ h₁
    rw [←h.us]
    exact sq_nonneg u
  have h₃ : a*c+n ≤ 2*p*c := by
    linarith only [hc',h.sc.an,h.sc.ac,le_abs_self n,mul_le_mul_of_nonneg_right hap hc.le]
  have h₄ : a*e+N ≤ 2*p*e := by
    linarith only [hN,le_abs_self N,mul_le_mul_of_nonneg_right hap he.le,
      le_mul_of_one_le_right hp.le h.sc.ee]
  rw [abs_of_nonneg h.up]
  by_contra! h'
  linarith only [pow_lt_pow_left₀ h' (by positivity) (show (2:ℕ) ≠ 0 by decide),
    h.us,mul_le_mul h₃ h₄ h₂ (by positivity),
    mul_le_mul_of_nonneg_left h.sc.wl (sq_nonneg p),sq_nonneg (p*w)]

theorem residual_fixed : b * |4*e*(e*(n*a*e+n*N-a^2*N)-a*N^2)| ≤ 8*D n N*K*e*w^2 := by
  have hD := Dnn n N
  have he := h.sc.ep
  have hK := h.sc.hp
  have ha := h.ap
  have hb := h.sc.ap
  have hm := h.sc.mp
  have h₁ : |n*a*e+n*N-a^2*N| ≤ (|n|+|n*N|+|N|)*m^2 := by
    have h₀ : a*e ≤ m^2 := by rw [sq]; exact mul_le_mul h.am h.sc.em he.le hm.le
    have h₂ : 1 ≤ m^2 := one_le_pow₀ (by omega)
    apply (abs_sub _ _).trans
    apply (add_le_add_right (abs_add_le _ _) _).trans
    rw [abs_mul _ e,abs_mul n a,abs_mul (a^2) N,abs_of_pos ha,abs_of_pos he,abs_of_nonneg (sq_nonneg a)]
    linarith only [mul_le_mul_of_nonneg_left h₀ (abs_nonneg n),
      mul_le_mul_of_nonneg_left h₂ (abs_nonneg (n*N)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h.am 2) (abs_nonneg N)]
  have hh : |e*(n*a*e+n*N-a^2*N)-a*N^2| ≤ e*D n N*m^2 := by
    have ha' : a ≤ e*m^2 :=
      h.am.trans ((show m ≤ m^2 by nlinarith only [hm]).trans
        (le_mul_of_one_le_left (sq_nonneg m) h.sc.ee))
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos he,abs_of_pos ha,abs_of_nonneg (sq_nonneg N)]
    unfold D
    linarith only [mul_le_mul_of_nonneg_left h₁ he.le, mul_le_mul_of_nonneg_right ha' (sq_nonneg N)]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*e by positivity)]
  have hb' : b*m^2 ≤ K*c := by
    refine le_trans ?_ h.sc.mc
    rw [pow_succ' m 2]
    exact mul_le_mul_of_nonneg_right h.sc.am (sq_nonneg m)
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*b*e by positivity),
    mul_le_mul_of_nonneg_left hb' (show 0 ≤ 4*D n N*e^2 by positivity),
    mul_le_mul_of_nonneg_left h.sc.wl (show 0 ≤ 4*D n N*K*e by positivity)]

theorem G_fixed {i : ℤ} (hi : 0 < i) (hNi : |N| ≤ i) (hib : i ≤ b) (hie : i ≤ e) :
    i * |G N e w a u| ≤ F n N K * w := by
  have ha := h.ap
  have he := h.sc.ep
  have hw := h.sc.wp
  have hK := h.sc.hp
  have hD := Dnn n N
  have hu := h.up
  have he' : e ≤ e*a := le_mul_of_one_le_right he.le (by omega)
  have h1 : w*(e*a) ≤ 2*e*u+w*(2*e*a+N) := by
    have hh : e*a ≤ 2*e*a+N := by linarith only [he',hNi,hie,neg_le_abs N]
    exact (mul_le_mul_of_nonneg_left hh hw.le).trans (le_add_of_nonneg_left (by positivity))
  apply le_of_mul_le_mul_right _ (mul_pos hw (mul_pos he ha))
  calc
    _ ≤ i * |G N e w a u * (2*e*u+w*(2*e*a+N))| := by
      rw [abs_mul,←mul_assoc i |G N e w a u|]
      exact mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) (by positivity)
    _ ≤ i * (|4*e*(e*(n*a*e+n*N-a^2*N)-a*N^2)| + |w^2*N^2|) := by
      rw [h.sc.identity h.us]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) hi.le
    _ ≤ _ := by
      rw [abs_of_nonneg (show 0 ≤ w^2*N^2 by positivity),F]
      linarith only [h.residual_fixed,
        mul_le_mul_of_nonneg_right hib (abs_nonneg (4*e*(e*(n*a*e+n*N-a^2*N)-a*N^2))),
        mul_le_mul_of_nonneg_left he' (show 0 ≤ 8*D n N*K*w^2 by positivity),
        mul_le_mul_of_nonneg_left (hie.trans he') (show 0 ≤ w^2*N^2 by positivity)]

theorem quotient : |J| * c ≤ S L * m * w := by
  have ha := h.ap
  have hb := h.sc.ap
  have hc := h.sc.cp
  have hw := h.sc.wp
  have hm := h.sc.mp
  have hL := h.lp
  have h1 {p t : ℤ} (hp : 0 < p) (hp' : p ≤ m) (ht : |t| ≤ L) :
      |t^2*p| ≤ L^2*m := by
    rw [abs_mul,abs_of_pos hp,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht 2) hp' hp.le (sq_nonneg _)
  have hu := h.root_est h.am (by have := h.sc.aN; have := h.sc.am; omega)
  have hv := h.sc.root_bound le_rfl h.sc.am h.vp h.vs
  have hk : |k*u| ≤ L*(3*m*w) := by
    rw [abs_mul]; exact mul_le_mul h.kb hu (abs_nonneg _) hL.le
  have hl : |l*v| ≤ L*(3*m*w) := by
    rw [abs_mul]; exact mul_le_mul h.lb hv (abs_nonneg _) hL.le
  have ht : |(k^2*a-l^2*b)*w| ≤ (L^2*m + L^2*m)*w := by
    rw [abs_mul,abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add (h1 ha h.am h.kb) (h1 hb h.sc.am h.lb))) hw.le
  calc
    _ = |c*J| := by rw [abs_mul,abs_of_pos hc,mul_comm]
    _ ≤ L*((L^2*m + L^2*m)*w + L*(3*m*w) + L*(3*m*w)) := by
      rw [←h.je,abs_mul,abs_of_pos hL]
      apply mul_le_mul_of_nonneg_left _ hL.le
      exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht hk)) hl)
    _ = _ := by unfold S; ring

theorem quotient_one : b * |J| ≤ S L*K*w := by
  have ha := h.sc.ap
  have hm := h.sc.mp
  have hL := h.lp
  have hw := h.sc.wp
  have hS : 0 < S L := by unfold S; positivity
  have ham : b*m ≤ K*c := by
    refine le_trans ?_ h.sc.mc
    exact (mul_le_mul_of_nonneg_right h.sc.am hm.le).trans (by
      rw [←sq]; exact pow_le_pow_right₀ (by omega) (by decide))
  apply le_of_mul_le_mul_right _ h.sc.cp
  linarith only [mul_le_mul_of_nonneg_left h.quotient ha.le,
    mul_le_mul_of_nonneg_left ham (show 0 ≤ S L*w by positivity)]

theorem quotient_two : b * J^2 ≤ 2*S L^2*K*e := by
  have ha := h.sc.ap
  have hc := h.sc.cp
  have he := h.sc.ep
  have ham : b*m^2 ≤ K*c := by
    refine le_trans ?_ h.sc.mc
    rw [pow_succ' m 2]
    exact mul_le_mul_of_nonneg_right h.sc.am (sq_nonneg m)
  have hh := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hc.le) h.quotient 2
  rw [mul_pow,sq_abs] at hh
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hc)
  linarith only [mul_le_mul_of_nonneg_left hh ha.le,
    mul_le_mul_of_nonneg_left h.sc.wu (show 0 ≤ b * S L^2*m^2 by positivity),
    mul_le_mul_of_nonneg_left ham (show 0 ≤ 2*S L^2*c*e by positivity)]

theorem leading_identity :
    (2*J*w-L*lead N a b e k l)*w = L*(k*G N e w a u-l*G N e w b v) + 2*J*N := by
  unfold G lead
  linear_combination 2*J*h.sc.ws - 2*e*h.je

end FixedPair
end Dn.Growing.Common
end

/-! Source module Dn.CommonFixedLarge -/
section
/-!
Large seeds for the fixed-first-entry argument. We take an integral
threshold i for the leading relation. The residual comparison is uniform
for e and b above i.
-/
namespace Dn.Growing.Common
set_option maxHeartbeats 1300000
variable {n N R K L a b c e w m k l u v J r : ℤ}

def seedThreshold (n N K L : ℤ) := max (max |N| (V n N K L)) (seedMax N L) + 1

namespace FixedPair
variable (h : FixedPair n N K L a b c e w m k l u v J)
include h

theorem leading (hb : seedThreshold n N K L ≤ b) (he : seedThreshold n N K L ≤ e) :
    2*J*w = L*lead N a b e k l := by
  let i := seedThreshold n N K L
  have ha : V n N K L < i := by unfold i seedThreshold; omega
  have hNi : |N| ≤ i := by unfold i seedThreshold; omega
  have hi : 0 < i := by unfold i seedThreshold; have := abs_nonneg N; omega
  have hL := h.lp
  have hw := h.sc.wp
  have h1 := h.G_fixed hi hNi hb he
  have h2 := (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans
    (h.sc.G_bound le_rfl h.sc.am h.vp h.vs)
  have h3 : i * |k*G N e w a u-l*G N e w b v| ≤ 2*L*(F n N K*w) := by
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hi.le).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul h.kb h1 (show 0 ≤ i*|G N e w a u| by positivity) hL.le,
      mul_le_mul h.lb h2 (show 0 ≤ i*|G N e w b v| by positivity) hL.le]
  have h4 : i * |(2*J*w-L*lead N a b e k l)*w| ≤ V n N K L*w := by
    rw [h.leading_identity]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hi.le).trans ?_
    rw [abs_mul L,abs_of_pos hL,abs_mul _ N,abs_mul 2 J,abs_of_pos (by decide : (0:ℤ)<2)]
    unfold V
    have hh : i*|J| ≤ S L*K*w :=
      (mul_le_mul_of_nonneg_right hb (abs_nonneg J)).trans h.quotient_one
    linarith only [mul_le_mul_of_nonneg_left h3 hL.le,
      mul_le_mul_of_nonneg_left hh (abs_nonneg N)]
  by_contra hh
  have h5 := le_mul_of_one_le_right hi.le (Int.one_le_abs (sub_ne_zero.mpr hh))
  rw [abs_mul,abs_of_pos hw,←mul_assoc] at h4
  exact (ha.trans_le h5).not_le (le_of_mul_le_mul_right h4 hw)

theorem J_zero (hn : ¬Square n) (hR : R ≠ 0) (hN : N=n*R^2)
    (h₁ : seedThreshold n N K L ≤ b) (h₁e : seedThreshold n N K L ≤ e)
    (h₂ : W N K L < b) : J = 0 := by
  have hn0 := nonsquare_ne_zero hn
  have hN0 : N ≠ 0 := hN.symm ▸ mul_ne_zero hn0 (pow_ne_zero _ hR)
  have hL := h.lp
  have ha := h.sc.ap
  have he := h.sc.ep
  have hK := h.sc.hp
  have hkl : |k-l| ≤ 2*L := (abs_sub _ _).trans (by linarith only [h.kb,h.lb])
  let Z := 4*J^2*N - (L*(k-l)*N)^2
  let X := k*(k+1)*a-l*(l+1)*b
  have hd : e ∣ Z := by
    refine ⟨2*L*X*(2*J*w + L*(k-l)*N) - 4*J^2*c,?_⟩
    unfold Z X
    have hh := h.leading h₁ h₁e
    unfold lead at hh
    linear_combination (2*J*w+L*(k-l)*N)*hh - 4*J^2*h.sc.ws
  by_contra hj
  have hz : Z ≠ 0 := by
    intro hz
    have hq : (2*J)^2=N*(L*(k-l))^2 := by
      apply mul_right_cancel₀ hN0
      unfold Z at hz
      linarith only [hz]
    have hne : R*(L*(k-l)) ≠ 0 := by
      intro heq
      have hh := (mul_eq_zero.mp heq).resolve_left hR
      rw [hh] at hq
      exact hj (by simpa using hq)
    exact no_square hn hne (x:=2*J) (by rw [hq,hN]; ring)
  have hd' := Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr hd)
  have hZ : |Z| ≤ (4*|N| + 4*L^4*N^2)*J^2 := by
    unfold Z
    refine (abs_sub _ _).trans ?_
    rw [abs_mul _ N,abs_of_nonneg (show 0 ≤ 4*J^2 by positivity),
      abs_of_nonneg (sq_nonneg (L*(k-l)*N))]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hkl 2
    rw [sq_abs] at hsq
    have hj1 : 1 ≤ J^2 := by have := sq_pos_of_ne_zero hj; omega
    linarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ L^2*N^2 by positivity),
      mul_le_mul_of_nonneg_left hj1 (show 0 ≤ 4*L^4*N^2 by positivity)]
  unfold W at h₂
  linarith only [mul_le_mul_of_nonneg_left (hd'.trans hZ) ha.le,
    mul_le_mul_of_nonneg_left h.quotient_two (show 0 ≤ 4*|N| + 4*L^4*N^2 by positivity),
    mul_lt_mul_of_pos_right h₂ he]

theorem no_equal (hn : ¬Square n) (hR : R ≠ 0) (hN : N=n*R^2)
    (hr : r^2=a*b+n) (h₀ : lead N a b e k l = 0) (hj : J=0) (hkl : k=l) : False := by
  have hm : 2*e*k*(k+1)*(a-b)=0 := by
    unfold lead at h₀
    rw [←hkl] at h₀
    linear_combination h₀
  have hk : k = -1 := by
    have he := h.sc.ep
    have h₁ := (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr h.ab.ne)
    have h₂ := (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero (by positivity) h.kn)
    omega
  have hd : u-a*w = v-b*w := by
    have he := h.je
    rw [←hkl,hk,hj,mul_zero] at he
    have h' := (mul_eq_zero.mp he).resolve_left h.lp.ne'
    linarith only [h']
  let q := u-a*w
  have h₁ : (q+a*w)^2=(a*c+n)*(a*e+N) := by
    unfold q
    rw [sub_add_cancel,h.us]
  have h₂ : (q+b*w)^2=(b*c+n)*(b*e+N) := by
    unfold q
    rw [hd,sub_add_cancel,h.vs]
  have hq : q^2 = N*r^2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.ab.ne')
    linear_combination b*h₁-a*h₂+(b-a)*a*b*h.sc.ws-(b-a)*N*hr
  have hr0 : r ≠ 0 := by
    have ha := h.ap
    have hb := h.sc.ap
    have h1 : b ≤ a*b := le_mul_of_one_le_left hb.le (by omega)
    intro h0
    rw [h0] at hr
    linarith only [hr,h1,h.sc.an,neg_le_abs n]
  exact no_square hn (mul_ne_zero hR hr0) (x:=q) (by rw [hq,hN]; ring)

theorem large (hn : ¬Square n) (hR : R ≠ 0) (hN : N=n*R^2)
    (hr : r^2=a*b+n) (hb : seedThreshold n N K L ≤ b) (he : seedThreshold n N K L ≤ e)
    (h₂ : W N K L < b) : False := by
  have hj := h.J_zero hn hR hN hb he h₂
  have h₀ := h.leading hb he
  rw [hj,mul_zero,zero_mul] at h₀
  have hL := h.lp
  have h₁ := (mul_eq_zero.mp h₀.symm).resolve_left hL.ne'
  apply h.no_equal hn hR hN hr h₁ hj
  have hn0 := nonsquare_ne_zero hn
  have hN0 : N ≠ 0 := hN.symm ▸ mul_ne_zero hn0 (pow_ne_zero _ hR)
  by_contra hne
  let X := k*(k+1)*a-l*(l+1)*b
  have heq : 2*e*X = -((k-l)*N) := by unfold X; unfold lead at h₁; linarith only [h₁]
  have hx : X ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at heq
    exact (mul_ne_zero (sub_ne_zero.mpr hne) hN0) (by linarith only [heq])
  have he0 := h.sc.ep
  have hh : 2*e ≤ seedMax N L := by
    have h₂' := le_mul_of_one_le_right (show 0 ≤ 2*e by positivity) (Int.one_le_abs hx)
    rw [←abs_of_pos (show (0:ℤ)<2*e by positivity),←abs_mul,heq,abs_neg,abs_mul (k-l) N,
      abs_of_pos (show (0:ℤ)<2*e by positivity)] at h₂'
    exact h₂'.trans (mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (by linarith only [h.kb,h.lb])) (abs_nonneg _))
  unfold seedThreshold at he
  omega

end FixedPair
end Dn.Growing.Common
end

/-! Source module Dn.CommonFixedSmall -/
section
/-!
Bounded seed with fixed first entry. The second signed index must be −1.
After eliminating its radical the squared leading difference is
N² + 4 e² a² (k⁴ − k²), a positive integer even when the first radical
vanishes. The error estimates then bound b directly.
-/
namespace Dn.Growing.Common
set_option maxHeartbeats 1500000
variable {n N R K L a b c e w m k l u v J E : ℤ}

def fixedB (n N K L a : ℤ) := L^2*a + L*(3*(a+|N|)) + L*(|N|+F n N K)
def fixedP (N L a E : ℤ) := 2*E*L^2*a + |N|
def fixedC (n N K L a E : ℤ) :=
  F n N K*(2*fixedP N L a E + F n N K) + L^2*(8*D n N*K*E)

namespace FixedPair
variable (h : FixedPair n N K L a b c e w m k l u v J)
include h

theorem small_J (he : e ≤ E) (hb : 2*S L^2*K*E < b) : J = 0 := by
  by_contra hj
  have hp := h.sc.ap
  have hK := h.sc.hp
  have hj1 : 1 ≤ J^2 := by have := sq_pos_of_ne_zero hj; omega
  exact hb.not_le (((le_mul_of_one_le_right hp.le hj1).trans h.quotient_two).trans
    (mul_le_mul_of_nonneg_left he (by positivity)))

theorem Gv : |G N e w b v| ≤ F n N K*w :=
  (le_mul_of_one_le_left (abs_nonneg _) h.sc.ae).trans
    (h.sc.G_bound le_rfl h.sc.am h.vp h.vs)

theorem shift : |v-b*w| ≤ (|N|+F n N K)*w := by
  have hw := h.sc.wp
  have he := h.sc.ep
  calc
    _ ≤ |2*e*(v-b*w)| := by
      rw [abs_mul,abs_of_pos (show (0:ℤ)<2*e by positivity)]
      exact le_mul_of_one_le_left (abs_nonneg _) (by omega)
    _ = |N*w+G N e w b v| := by unfold G; congr 1; ring
    _ ≤ _ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos hw,add_mul]
      exact add_le_add le_rfl h.Gv

theorem last_index (hj : J = 0) (hb : fixedB n N K L a < b) : l = -1 := by
  have he := h.je
  rw [hj,mul_zero] at he
  have hz := (mul_eq_zero.mp he).resolve_left h.lp.ne'
  have heq : l*(l+1)*b*w = k^2*a*w+k*u-l*(v-b*w) := by linarith only [hz]
  have hL := h.lp
  have ha := h.ap
  have hb' := h.sc.ap
  have hw := h.sc.wp
  have hu := h.root_est (le_add_of_nonneg_right (abs_nonneg N)) (le_add_of_nonneg_left ha.le)
  have he' : |l*(l+1)*b*w| ≤ fixedB n N K L a * w := by
    rw [heq]
    refine (abs_sub _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
    rw [abs_mul _ w,abs_of_pos hw,abs_mul _ a,abs_of_pos ha,abs_pow,abs_mul k u,abs_mul l]
    unfold fixedB
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg k) h.kb 2)
      (show 0 ≤ a*w by positivity),mul_le_mul h.kb hu (abs_nonneg _) hL.le,
      mul_le_mul h.lb h.shift (abs_nonneg _) hL.le]
  by_contra hl
  have h1 := Int.one_le_abs (mul_ne_zero h.ln (show l+1 ≠ 0 by omega))
  rw [abs_mul _ w,abs_of_pos hw,abs_mul _ b,abs_of_pos hb'] at he'
  exact hb.not_le ((le_mul_of_one_le_left hb'.le h1).trans (le_of_mul_le_mul_right he' hw))

theorem small (hN : N ≠ 0) (he : e ≤ E) (hj : J=0) (hl : l = -1)
    (hc : fixedC n N K L a E < b) : False := by
  have hK := h.sc.hp
  have hw := h.sc.wp
  have hb := h.sc.ap
  have ha := h.ap
  have hL := h.lp
  have he0 := h.sc.ep
  have hE := he0.trans_le he
  have hD := Dnn n N
  have hF := Fnn hK n N
  have hP : 0 ≤ fixedP N L a E := by unfold fixedP; positivity
  have hk : k^2 ≤ L^2 := by simpa using pow_le_pow_left₀ (abs_nonneg k) h.kb 2
  let g := G N e w b v
  let P := (2*e*k^2*a+N)*w
  let q := 2*e*k*u
  let T := 4*e*(e*(n*a*e+n*N-a^2*N)-a*N^2)
  have h₀ : P+q = -g := by
    have hh := h.je
    rw [hj,mul_zero,hl] at hh
    have hh' := (mul_eq_zero.mp hh).resolve_left hL.ne'
    unfold P q g G
    linear_combination 2*e*hh'
  have h₁ : P^2-q^2 = -g*(2*P+g) := by
    rw [sq_sub_sq,h₀,show P-q=2*P+g by linarith only [h₀]]
  have h₂ : (N^2+4*e^2*a^2*(k^4-k^2))*w^2 = -g*(2*P+g) + k^2*T := by
    rw [←h₁]
    unfold P q T
    linear_combination 4*e^2*k^2*h.us - 4*e*k^2*a*(e*a+N)*h.sc.ws
  have h₃ : |P| ≤ fixedP N L a E * w := by
    unfold P fixedP
    rw [abs_mul,abs_of_pos hw]
    apply mul_le_mul_of_nonneg_right _ hw.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ 2*e*k^2*a by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul he hk (sq_nonneg _) hE.le) ha.le]
  have h₄ : |2*P+g| ≤ (2*fixedP N L a E+F n N K)*w := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
    have hh : |g| ≤ F n N K*w := h.Gv
    linarith only [h₃,hh]
  have h₅ : 1 ≤ N^2+4*e^2*a^2*(k^4-k^2) := by
    have hh : 1 ≤ N^2 := by have := sq_pos_of_ne_zero hN; omega
    have hi : 0 ≤ k^4-k^2 := by
      have hk1 : 1 ≤ k^2 := by have := sq_pos_of_ne_zero h.kn; omega
      nlinarith only [hk1,sq_nonneg (k^2-1)]
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  have h₆ : b*|g| ≤ F n N K*w := h.sc.G_bound le_rfl h.sc.am h.vp h.vs
  have h₇ : b*|T| ≤ 8*D n N*K*E*w^2 := by
    exact h.residual_fixed.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by positivity)) (sq_nonneg _))
  apply (mul_lt_mul_of_pos_right hc (sq_pos_of_pos hw)).not_le
  calc
    _ ≤ b*((N^2+4*e^2*a^2*(k^4-k^2))*w^2) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) h₅) hb.le
    _ ≤ b*(|-g*(2*P+g)|+|k^2*T|) := by
      rw [h₂]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_add_le _ _)) hb.le
    _ ≤ _ := by
      rw [abs_mul (-g),abs_neg,abs_mul (k^2),abs_of_nonneg (sq_nonneg k)]
      unfold fixedC
      linarith only [mul_le_mul h₆ h₄ (abs_nonneg _) (by positivity),
        mul_le_mul hk h₇ (show 0 ≤ b*|T| by positivity) (sq_nonneg _)]

end FixedPair
end Dn.Growing.Common
end

/-! Source module Dn.CommonFixed -/
section
/-!
The common even obstruction from §6, for every fixed positive first
entry. The proof does not exclude the central seed a R² and permits u=0.
-/
namespace Dn.Growing
set_option maxHeartbeats 1300000
open Common

private theorem fixed_sign (x : ℤ) : ∃ t : ℤ, t^2=1 ∧ x=t*|x| := by
  rcases le_or_gt 0 x with h|h
  · exact ⟨1,by decide,by rw [abs_of_nonneg h,one_mul]⟩
  · exact ⟨-1,by decide,by rw [abs_of_neg h]; ring⟩

private theorem fixed_abs {x : ℤ} (h : x^2 = 1) : |x| = 1 := by
  have h' : |x|^2=1 := by rw [sq_abs,h]
  nlinarith only [h',abs_nonneg x]

/-- With the first entry fixed, the common even congruence bounds b. -/
theorem common_fixed {n R K L : ℤ} (hn : ¬Square n) (hR : R ≠ 0) (hK : 0 < K) (hL : 0 < L)
    {a : ℤ} (ha : 0 < a) :
    ∃ A : ℤ, ∀ {b c e w s t u v r k l : ℤ},
    A < b → a < b → b < c → 0 < e → b^3 ≤ K*c → e^3 ≤ K*c →
    w^2=c*e+n*R^2 → s^2=a*c+n → t^2=b*c+n → u^2=a*e+n*R^2 →
    v^2=b*e+n*R^2 → r^2=a*b+n → k≠0 → l≠0 → |k| ≤ L → |l| ≤ L →
    c ∣ L*((k^2*a-l^2*b)*w+k*s*u-l*t*v) → False := by
  let N := n*R^2
  have hN : N ≠ 0 := mul_ne_zero (nonsquare_ne_zero hn) (pow_ne_zero _ hR)
  let E := seedThreshold n N K L
  refine ⟨max (max |n| (2*|N|)) (max (max E (Common.W N K L))
    (max (2*Common.S L^2*K*E) (max (fixedB n N K L a) (fixedC n N K L a E)))),?_⟩
  intro b c e w s t u v r k l hA hab hbc he hb' he' hw hs ht hu hv hr hk hl hk' hl' hd
  simp only [max_lt_iff] at hA
  obtain ⟨⟨han,haN⟩,⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := hA
  obtain ⟨J,hJ⟩ := hd
  let m := max b e
  have hc := (ha.trans hab).trans hbc
  have hce : c ≤ c*e := le_mul_of_one_le_right hc.le (by omega)
  change w^2=c*e+N at hw
  change u^2=a*e+N at hu
  change v^2=b*e+N at hv
  have hw0 : w ≠ 0 := by
    intro hz
    rw [hz] at hw
    linarith only [hw,hce,hbc,hab,haN,abs_nonneg N,neg_le_abs N]
  have hmc : m^3 ≤ K*c := by
    unfold m
    rcases le_total b e with h|h
    · rw [max_eq_right h]; exact he'
    · rw [max_eq_left h]; exact hb'
  have hsc : Common.Scale n N K b c e |w| m :=
    ⟨hK,ha.trans hab,hbc,le_max_left _ _,han,haN,he,le_max_right _ _,
      hmc,abs_pos.mpr hw0,by rw [sq_abs,hw]⟩
  obtain ⟨γ,hγ,hwγ⟩ := fixed_sign w
  obtain ⟨α,hα,hα'⟩ := fixed_sign (s*u)
  obtain ⟨β,hβ,hβ'⟩ := fixed_sign (t*v)
  have heq : L*(((γ*α*k)^2*a-(γ*β*l)^2*b)*|w| + γ*α*k*|s*u| - γ*β*l*|t*v|) = c*(γ*J) := by
    rw [mul_pow,mul_pow,mul_pow,mul_pow,hγ,hα,hβ]
    have h' := congrArg (fun q : ℤ => γ*q) hJ
    dsimp at h'
    rw [mul_assoc k s u,mul_assoc l t v,hwγ,hα',hβ'] at h'
    linear_combination h'-L*(k^2*a-l^2*b)*|w| *hγ
  have hk'' : |γ*α*k| = |k| := by
    rw [abs_mul,abs_mul,fixed_abs hγ,fixed_abs hα,one_mul,one_mul]
  have hl'' : |γ*β*l| = |l| := by
    rw [abs_mul,abs_mul,fixed_abs hγ,fixed_abs hβ,one_mul,one_mul]
  have hp : FixedPair n N K L a b c e |w| m (γ*α*k) (γ*β*l) |s*u| |t*v| (γ*J) :=
    ⟨hsc,hL,ha,hab,abs_pos.mp (by rw [hk'']; exact abs_pos.mpr hk),
      abs_pos.mp (by rw [hl'']; exact abs_pos.mpr hl),hk''.trans_le hk',hl''.trans_le hl',
      abs_nonneg _,abs_nonneg _,by rw [sq_abs,mul_pow,hs,hu],by rw [sq_abs,mul_pow,ht,hv],heq⟩
  rcases le_total E e with h|h
  · exact hp.large hn hR rfl hr h₁.le h h₂
  · have hj := hp.small_J h h₃
    exact hp.small hN h hj (hp.last_index hj h₄) h₅

end Dn.Growing
end

/-! Source module Dn.MiddleEven -/
section
/-!
For a fixed first entry, an even reduction of the growing middle entry
forces the central seed. The two alternatives for the translation are
kept separate. The zero translation uses the common congruence, and a
nonzero translation uses the small shifted seed identities.
-/


namespace Dn.Growing
set_option maxHeartbeats 1500000
variable {n a b c d p q r s t x y z e w u v R i j : ℤ} {m : ℕ}

/-- For a fixed first entry, the cubic gap needs only a threshold
on the third smallest scaled entry, which is always at least b. -/
theorem pair_gap_fixed (hn : ¬Square n) (hR : R ≠ 0)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (he : 0 < e) (hec : e < c)
    (hb' : 2000*|n*R^4|^5 < b) (hea : e ≠ R^2*a) (heb : e ≠ R^2*b)
    (hr : r^2=a*b+n) (hs : s^2=a*c+n) (ht : t^2=b*c+n)
    (hu : u^2=a*e+n*R^2) (hv : v^2=b*e+n*R^2) (hw : w^2=c*e+n*R^2) :
    b^3 ≤ scaledGap n R*c ∧ e^3 ≤ scaledGap n R*c := by
  have hn' := Dn.Growing.nonsquare_scaled hn hR
  have hN := sq_pos_of_ne_zero hR
  have hN1 : 1 ≤ R^2 := by omega
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hnb := le_mul_of_one_le_left hb.le hN1
  have hnc := le_mul_of_one_le_left hc.le hN1
  have h1 := mul_lt_mul_of_pos_left hab hN
  have h2 := mul_lt_mul_of_pos_left hbc hN
  have h5 := Dn.Growing.seed_scaled hu
  have h6 := Dn.Growing.seed_scaled hv
  have h7 := Dn.Growing.seed_scaled hw
  rw [mul_comm (R^2*c) e] at h7
  have hmax : (max b e)^3 ≤ scaledGap n R*c := by
    rw [scaledGap,mul_assoc (3000*|n*R^4|^4)]
    rcases lt_or_gt_of_ne heb with h|h
    · refine (pow_le_pow_left₀ (hb.le.trans (le_max_left _ _)) (max_le hnb h.le) 3).trans ?_
      rcases lt_or_gt_of_ne hea with h'|h'
      · rw [mul_comm (R^2*a) e] at h5
        rw [mul_comm (R^2*b) e] at h6
        exact sorted_gap hn' he h' h1 h2 (by omega) h5 h6
          (Dn.Growing.original_scaled R hr) h7 (Dn.Growing.original_scaled R hs) (Dn.Growing.original_scaled R ht)
      · rw [mul_comm (R^2*b) e] at h6
        exact sorted_gap hn' (mul_pos hN ha) h' h h2 (by omega) h5 (Dn.Growing.original_scaled R hr)
          h6 (Dn.Growing.original_scaled R hs) h7 (Dn.Growing.original_scaled R ht)
    · rw [max_eq_right (hnb.trans h.le)]
      exact sorted_gap hn' (mul_pos hN ha) h1 h (hec.trans_le hnc) (by omega)
        (Dn.Growing.original_scaled R hr) h5 h6 (Dn.Growing.original_scaled R hs) (Dn.Growing.original_scaled R ht) h7
  exact ⟨(pow_le_pow_left₀ hb.le (le_max_left _ _) 3).trans hmax,
    (pow_le_pow_left₀ he.le (le_max_right _ _) 3).trans hmax⟩

theorem common_central (hn : ¬Square n) (ha : 0 < a) (m : ℕ) :
    ∃ A : ℤ, ∀ {b c d s t r x y z w e i j : ℤ},
      A < b → a < b → b < c → 0 < e → e < c →
      s^2=a*c+n → t^2=b*c+n → r^2=a*b+n → w^2=c*e+n^(2*m+1) →
      EvenReduction n a c s d x z w e i m → EvenReduction n b c t d y z w e j m →
      c ∣ n^m*(i-j) → e=(n^m)^2*a := by
  have hn0 := nonsquare_ne_zero hn
  have hR := pow_ne_zero m hn0
  have hK : 0 < scaledGap n (n^m) := by unfold scaledGap; positivity
  have hL : 0 < indexBound (n^m) m := by unfold indexBound; positivity
  obtain ⟨B,hB⟩ := common_fixed hn hR hK hL ha
  refine ⟨max B (max (2000*|n*(n^m)^4|^5) |n^(2*m+1)|),?_⟩
  intro b c d s t r x y z w e i j hA hab hbc he hec hs ht hr hw hi hj hdiv
  simp only [max_lt_iff] at hA
  by_contra hea
  have heb := hj.distinct hn0 hA.2.2
  obtain ⟨k,u,hk,hkm,hu,rfl,_⟩ := hi
  obtain ⟨l,v,hl,hlm,hv,rfl,_⟩ := hj
  rw [Dn.Growing.normalize_power] at hu hv hw
  obtain ⟨hb3,he3⟩ := pair_gap_fixed hn hR ha hab hbc he hec hA.2.1 hea heb hr hs ht hu hv hw
  exact hB hA.1 hab hbc he hb3 he3 hw hs ht hu hv hr
    (by omega : (k : ℤ) ≠ 0) (by omega : (l : ℤ) ≠ 0)
    (Dn.Growing.index_le hR hkm) (Dn.Growing.index_le hR hlm) (Dn.Growing.combine_even_mod m hdiv)

theorem middle_even {n a : ℤ} (hn : ¬Square n) (ha : 0 < a) (M : ℕ) :
    ∃ T B : ℤ, 8 ≤ T ∧ ∀ {b c d s t r x y z w f i w' e j J : ℤ},
      B < b → a < b → b < c → c < d → 0 ≤ s → 0 ≤ t → 0 ≤ r →
      s^2=a*c+n → t^2=b*c+n → r^2=a*b+n → c ≠ a+b+2*r →
      FixedSeed n a c s d x z w f i M →
      ReducedSeed n b c t d y z T w' e j (M+2) →
      EvenReduction n b c t d y z w' e j (M+2) →
      |J| ≤ translateBound n M → w=w'+J*c → c ∣ n^(M+2)*(n*J+i-j) →
      e=(n^(M+2))^2*a ∧ (J=0 ∨ J^2=(n^(M+2))^2) := by
  have hn0 := nonsquare_ne_zero hn
  have hR := pow_ne_zero (M+2) hn0
  have hL : 0 < max 1 (translateBound n M) := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨A,hA⟩ := common_central hn ha (M+2)
  obtain ⟨T,hT⟩ := shifted ha hn0 hR hL
  refine ⟨max 8 T,max A T,le_max_left _ _,?_⟩
  intro b c d s t r x y z w f i w' e j J hb hab hbc _ _ _ _ hs ht hr _ hf he hj hJ hw hd
  have hc := (ha.trans hab).trans hbc
  have hst := he.small
  have hep := he.pos
  have hsq := he.sq
  have hfsq := hf.sq
  have hi := hf.shape
  by_cases hj0 : J=0
  · rw [hj0,zero_mul,add_zero] at hw
    rw [hj0,mul_zero,zero_add] at hd
    subst w
    have hfe : f=e := mul_left_cancel₀ hc.ne' (by linarith only [hsq,hfsq])
    subst f
    have hec : e < c :=
      (le_mul_of_one_le_left hep.le (show 1 ≤ max 8 T by omega)).trans_lt hst
    exact ⟨hA ((le_max_left _ _).trans_lt hb) hab hbc hep hec hs ht hr hsq hi hj hd,
      Or.inl hj0⟩
  · obtain ⟨k,u,_,_,hu,_⟩ := hi
    rw [Dn.Growing.normalize_power] at hu hsq hfsq
    have htc : T < c := (le_max_right _ _).trans_lt (hb.trans hbc)
    have hte : T*e < c :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hep.le).trans_lt hst
    have hh := hT htc hc hep hte hsq hw hfsq hu hs hj0 (hJ.trans (le_max_right _ _))
    exact ⟨hh.1,Or.inr hh.2⟩

end Dn.Growing
end

/-! Source module Dn.Comparable -/
section
/-! Section 6, the two middle entries.
Writing h = r s - a t gives a linear expression for 2 a h t.
An affine relation between b and c would give a fixed rational residue
for t modulo c. Since t² is congruent to n modulo c, this is impossible
for large c. No passage to a limiting ratio is needed. -/
namespace Dn.Growing
set_option maxHeartbeats 1000000
variable {n a b c r s t h : ℤ}

lemma middle_identity (hr : r^2=a*b+n) (hs : s^2=a*c+n)
    (ht : t^2=b*c+n) (hh : r*s-a*t=h) :
    2*a*h*t=n*(a*(b+c-a)+n)-h^2 := by
  linear_combination (r*s+a*t+h)*(-hh) + s^2*hr + (a*b+n)*hs - a^2*ht

theorem middle_ne_zero (hn : n ≠ 0) (ha : 0 < a) (hab : a < b)
    (hc : |n| < c) (hr : r^2=a*b+n) (hs : s^2=a*c+n)
    (ht : t^2=b*c+n) (hh : r*s-a*t=h) : h ≠ 0 := by
  intro h0
  have he := middle_identity hr hs ht hh
  rw [h0,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ (0:ℕ)),sub_zero,eq_comm] at he
  have ht' := (mul_eq_zero.mp he).resolve_left hn
  have hc0 : 0 < c := (abs_nonneg n).trans_lt hc
  have h1 := le_mul_of_one_le_left (show 0 ≤ b+c-a by omega) (show 1 ≤ a by omega)
  linarith only [ht',h1,hab,hc,neg_le_abs n]

/-- A direct lower bound for the absolute value of the middle defect. -/
theorem middle_abs_ge (ha : 0 < a)
    (hb : 2*n^2+a^2*|n|+|n| < b) (_hbc : b < c)
    (hr : r^2=a*b+n) (hs : s^2=a*c+n)
    (ht : t^2=b*c+n) (hh : r*s-a*t=h) : |n| ≤ |h| := by
  by_contra! hsmall
  have hb0 : 0 < b := by linarith only [hb,show 0 ≤ 2*n^2+a^2*|n|+|n| by positivity]
  have hid : n*(r^2+s^2)=2*h*r*s-h^2+n^2+a^2*n := by
    linear_combination n*hr+n*hs-middle_identity hr hs ht hh-2*h*hh
  have h1 : |n| *(r^2+s^2) ≤ 2*|h| *|r| *|s|+h^2+n^2+a^2*|n| := by
    rw [←abs_of_nonneg (show 0 ≤ r^2+s^2 by positivity),←abs_mul,hid]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · refine le_trans (abs_sub _ _) ?_
        rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℤ)<2 by decide),abs_of_nonneg (sq_nonneg h)]
      · exact le_of_eq (abs_of_nonneg (sq_nonneg n))
    · rw [abs_mul,abs_of_nonneg (sq_nonneg a)]
  have h2 : 2*|r| *|s| ≤ r^2+s^2 := by
    linarith only [sq_nonneg (|r|-|s|),sq_abs r,sq_abs s]
  have h3 := pow_le_pow_left₀ (abs_nonneg h) hsmall.le 2
  rw [sq_abs,sq_abs] at h3
  have h4 : 0 ≤ r^2+s^2 := by positivity
  linarith only [h1,h3,hr,hb,neg_le_abs n,sq_nonneg s,
    mul_le_mul_of_nonneg_left h2 (abs_nonneg h),
    mul_le_mul_of_nonneg_right (show |h|+1 ≤ |n| by omega) h4,
    le_mul_of_one_le_left hb0.le (show 1 ≤ a by omega)]

/-- Equality in the preceding lower bound is excluded away from regular
triples, provided the square roots are nonnegative. -/
theorem middle_abs_gt (hn : n ≠ 0) (ha : 0 < a)
    (hb : 2*n^2+a^2*|n|+|n| < b) (hbc : b < c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hr : r^2=a*b+n) (hs : s^2=a*c+n)
    (ht : t^2=b*c+n) (hirr : c ≠ a+b+2*r) (hh : r*s-a*t=h) : |n| < |h| := by
  have hn1 := Int.one_le_abs hn
  have hb0 : 0 < b := by linarith only [hb,show 0 ≤ 2*n^2+a^2*|n|+|n| by positivity]
  have hle := middle_abs_ge ha hb hbc hr hs ht hh
  by_contra! hrev
  have hsq := congrArg (fun u : ℤ => u^2) (le_antisymm hrev hle)
  dsimp at hsq
  rw [sq_abs,sq_abs] at hsq
  have hid : n*(r^2+s^2)=2*h*r*s-h^2+n^2+a^2*n := by
    linear_combination n*hr+n*hs-middle_identity hr hs ht hh-2*h*hh
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h'|h'
  · rw [h'] at hid
    have he : (s-r)^2=a^2 := by
      apply mul_left_cancel₀ hn
      linear_combination hid
    have hrs : r < s := by
      by_contra! hsr
      linarith only [pow_le_pow_left₀ hs0 hsr 2,hr,hs,mul_lt_mul_of_pos_left hbc ha]
    have hsr : s-r=a := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h <;> omega
    apply hirr
    apply mul_left_cancel₀ ha.ne'
    linear_combination hr-hs+(s+r+a)*hsr
  · rw [h'] at hid
    have he : (s+r)^2=a^2 := by
      apply mul_left_cancel₀ hn
      linear_combination hid
    linarith only [he,hr,hb,neg_le_abs n,sq_nonneg s,mul_nonneg hs0 hr0,
      sq_nonneg n,le_mul_of_one_le_right (sq_nonneg a) hn1,
      le_mul_of_one_le_left hb0.le (show 1 ≤ a by omega)]

/-- A fixed rational affine relation between b and c cannot persist at
a fixed middle defect h. -/
theorem irrational_linear {n a : ℤ} (hn : ¬Square n) (ha : 0 < a)
    {h X Y Z : ℤ} (hX : X ≠ 0) :
    ∃ B : ℤ, ∀ {b c r s t : ℤ}, B < b → a < b → b < c → 0 ≤ r → 0 ≤ s → 0 ≤ t →
      r^2=a*b+n → s^2=a*c+n → t^2=b*c+n → c ≠ a+b+2*r → r*s-a*t=h →
      X*b+Y*c+Z=0 → False := by
  let D := 2*a*h*X
  let v := X*(n*(n-a^2)-h^2)-n*a*Z
  let q := n*a*(X-Y)
  refine ⟨max |n| |D^2*n-v^2|,?_⟩
  intro b c r s t hb hab hbc _hr0 _hs0 _ht0 hr hs ht _hirr hh hlin
  have hc := hb.trans hbc
  have hh0 := middle_ne_zero (nonsquare_ne_zero hn) ha hab ((le_max_left _ _).trans_lt hc)
    hr hs ht hh
  have hD : D ≠ 0 := by unfold D; positivity
  have he : D*t=v+c*q := by
    unfold D v q
    linear_combination X*middle_identity hr hs ht hh+n*a*hlin
  exact Descent.polynomial_obstruction hn hD
    (by rw [mul_comm c]; exact ht : t^2=c*b+n) he ((le_max_right _ _).trans_lt hc)

/-- For comparable middle entries the possible values of h form a fixed
finite set. -/
theorem middle_abs_le {K : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hc : 2*|n| < c) (hK : c ≤ K*b)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r^2=a*b+n) (hs : s^2=a*c+n) (ht : t^2=b*c+n)
    (hh : r*s-a*t=h) : |h| ≤ 6*|n| *K := by
  have hb : 0 < b := ha.trans hab
  have hc0 : 0 < c := hb.trans hbc
  have h1 : b ≤ 2*t := by
    by_contra! h
    linarith only [pow_le_pow_left₀ (show 0 ≤ 2*t by omega) h.le 2,
      ht,neg_le_abs n,hc,mul_le_mul_of_nonneg_left hbc.le hb.le,
      le_mul_of_one_le_left hc0.le (show 1 ≤ b by omega),mul_pos hb hc0]
  have h2 : |a*(b+c-a)+n| ≤ 3*a*c := by
    rw [abs_le]
    constructor <;> linarith only [hc,le_abs_self n,neg_le_abs n,hc0,
      mul_le_mul_of_nonneg_left (show b+c-a ≤ 2*c by omega) ha.le,
      le_mul_of_one_le_left hc0.le (show 1 ≤ a by omega),
      mul_nonneg ha.le (show 0 ≤ b+c-a by omega)]
  have hid : h*(r*s+a*t)=n*(a*(b+c-a)+n) := by
    rw [←hh,mul_comm (_ - _),←sq_sub_sq,mul_pow,mul_pow,hr,hs,ht]
    ring
  have h3 : |h| *(a*t) ≤ |n| *(3*a*c) := by
    calc
      _ ≤ |h| *|r*s+a*t| :=
        mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_left (mul_nonneg hr0 hs0)).trans (le_abs_self _)) (abs_nonneg _)
      _ = |n| *|a*(b+c-a)+n| := by rw [←abs_mul,hid,abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (abs_nonneg n)
  apply le_of_mul_le_mul_right _ (mul_pos ha hb)
  linarith only [h3,mul_le_mul_of_nonneg_left h1 (show 0 ≤ |h| *a by positivity),
    mul_le_mul_of_nonneg_left hK (show 0 ≤ |n| *a by positivity)]

end Dn.Growing
end

/-! Source module Dn.GrowingFour -/
section
/-! Uniform fourth-step reduction, including a bounded smaller entry. -/
namespace Dn.Growing
open Descent.Pell
set_option maxHeartbeats 2200000
variable {n p c s d x z q y t r K T w e B : ℤ}

def H (n : ℤ) := 100*(1+|n^3|)

lemma upper (hn : n ≠ 0) (hp : 0 < p) (hpc : p<c)
    (hs : s^2=p*c+n) (hc : 4*|n| < c)
    (hcd : c < d) (hx : x^2=p*d+n) (hz : z^2=c*d+n)
    (hB : B=E n p c s x z d 2) (he : B ≠ 0) :
    d ≤ H n*p^2*c^2*|B| := by
  let u := U p c s x z 2
  let w := W p c s x z 2
  have hh := seed_squares hs hx hz 2
  change u^2=p*E n p c s x z d 2+n^3 ∧ w^2=c*E n p c s x z d 2+n^3 at hh
  rw [←hB] at hh
  have hc0 : 0 < c := by omega
  have hp0 : 1 ≤ p := by omega
  have hpc1 : c ≤ p*c := le_mul_of_one_le_left hc0.le hp0
  have hpc2 : |n+2*p*c| ≤ 3*(p*c) := by
    rw [abs_le]
    constructor <;> linarith only [hpc1,le_abs_self n,neg_le_abs n,hc,abs_nonneg n]
  have h1 {a v : ℤ} (ha : 0<a) (hh : v^2=a*B+n^3) :
      v^2 ≤ (1+|n^3|)*a*|B| := by
    have hu : 1 ≤ a*|B| := by have := mul_pos ha (abs_pos.mpr he); omega
    linarith only [hh,le_abs_self (n^3),mul_le_mul_of_nonneg_left hu (abs_nonneg (n^3)),
      mul_le_mul_of_nonneg_left (le_abs_self B) ha.le]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hpc2 2
  rw [sq_abs] at h2
  have h3 : s^2 ≤ 2*(p*c) := by linarith only [hs,hpc1,le_abs_self n,hc,abs_nonneg n]
  have h4 : (n^2*z)^2 ≤ 40*(1+|n^3|)*p^2*c^3*|B| := by
    change (n^2*z)^2 ≤ _
    have hr : n^2*z = (n+2*p*c)*w+2*c*s*u := recover hs
    rw [hr]
    linarith only [sq_nonneg ((n+2*p*c)*w-2*c*s*u),
      mul_le_mul h2 (h1 hc0 hh.2) (sq_nonneg w) (sq_nonneg _),
      mul_le_mul_of_nonneg_left (mul_le_mul h3 (h1 hp hh.1) (sq_nonneg u)
        (show 0 ≤ 2*(p*c) by positivity)) (sq_nonneg c),
      show 0 ≤ (1+|n^3|)*p^2*c^3*|B| by positivity]
  have h5 : 1 ≤ (n^2)^2 := by have := sq_pos_of_ne_zero (pow_ne_zero 2 hn); omega
  have h6 : c*d ≤ 2*z^2 := by
    linarith only [hz,mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) hc0.le,
      neg_le_abs n,hc,abs_nonneg n]
  apply le_of_mul_le_mul_left _ hc0
  unfold H
  rw [mul_pow] at h4
  linarith only [h6,h4,mul_le_mul_of_nonneg_right h5 (sq_nonneg z),show 0 ≤ (1+|n^3|)*p^2*c^3*|B| by positivity]

lemma reverse_four (hs : s^2=p*c+n) :
    n^2*W p c s x z 2=(n+2*p*c)*W p c s x z 4+2*c*s*U p c s x z 4 :=
  recover hs

def D (n : ℤ) := (8*L n)^3
def O (n : ℤ) := (cut n*L n)^3

lemma fourth_bound (hn : n ≠ 0) (hp : 0 < p) (hc : 0 < c) (hu : d^3 ≤ c^11)
    (h4 : c^2 ≤ 8*|B| * |e|) (h12 : |B| * (p*c)^2 ≤ L n*d) :
    p^6*c ≤ D n*|e|^3 := by
  have hL := L_pos hn
  have h3 : p^2*c^4 ≤ 8*L n*d*|e| := by
    linarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg (p*c)),
      mul_le_mul_of_nonneg_right h12 (abs_nonneg e)]
  apply le_of_mul_le_mul_right _ (show 0<c^11 by positivity)
  unfold D
  linarith only [pow_le_pow_left₀ (by positivity) h3 3,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ (8*L n)^3*|e|^3 by positivity)]

def Low (n p c s x z d w e : ℤ) : Prop :=
  w=n*W p c s x z 2 ∧ d ≤ H n*p^2*c^2*e

def High (n p c s x z w e : ℤ) : Prop :=
  w=W p c s x z 4 ∧ p^6*c ≤ D n*e^3 ∧ (U p c s x z 4)^2=p*e+n^5

def Reduced (n p c s x z d w e P : ℤ) : Prop :=
  (e=n^4*p ∧ p^3 ≤ O n*c ∧ P < p ∧ OddRoot n p c s x z w) ∨
    (∃ u : ℤ, u^2=p*e+n^5) ∧ (Low n p c s x z d w e ∨ High n p c s x z w e)

def HugeFactor (n P : ℤ) := H n*P^2*(cut n*C n (n^4) 1+10*n^2+10)

lemma odd_size (hn : n ≠ 0) (hp : 0 < p) (hpc : p<c)
    (hs : s^2=p*c+n) (hc : 4*|n| < c)
    (hx : x^2=p*d+n) (hz : z^2=c*d+n)
    (ho : OddRoot n p c s x z w) :
    |E n p c s x z d 2| ≤ 10*n^2*c := by
  obtain ⟨α,β,hα,hβ,_,hw,_⟩ := ho
  have hc0 : 0<c := by omega
  have h1 := (seed_squares hs hx hz 2).2
  change (W p c s x z 2)^2=c*E n p c s x z d 2+n^3 at h1
  rw [hw,mul_pow] at h1
  have h2 : (α*s+β*c)^2 ≤ 6*c^2 := by
    have hu : (α*s+β*c)^2 ≤ 2*(α*s)^2+2*(β*c)^2 := by
      linarith only [sq_nonneg (α*s-β*c)]
    rw [mul_pow,mul_pow,hα,hβ] at hu
    linarith only [hu,hs,mul_le_mul_of_nonneg_right hpc.le hc0.le,hc,
      le_abs_self n,show c ≤ c^2 by nlinarith only [hc0],abs_nonneg n]
  apply le_of_mul_le_mul_left _ hc0
  rw [←abs_of_pos hc0,←abs_mul,abs_of_pos hc0,abs_le]
  have hne := abs_pos.mpr hn
  have ha : |n| ≤ c^2 := by nlinarith only [hc,hne]
  constructor <;> linarith only [h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg n),
    mul_le_mul_of_nonneg_left (le_abs_self n) (sq_nonneg n),
    mul_le_mul_of_nonneg_left (neg_le_abs n) (sq_nonneg n),
    mul_le_mul_of_nonneg_left ha (sq_nonneg n),show 0 ≤ n^2*c^2 by positivity,
    show 0 ≤ n^2*(α*s+β*c)^2 by positivity]

variable {P : ℤ}

lemma reduce_all (hn : ¬Square n) (hp : 0 < p) (hpc : p < c)
    (hc : 100*|n| < c) (hc' : 4*|n^5| < c)
    (hc1 : C n (n^2) 1 < c)
    (hP : 0 < P) (hP1 : cut n*C n (n^4) 1*J n (cut n) ≤ P)
    (hc2 : (2*J n (cut n)*L n)^3 < c) (hc3 : 100^3*O n < c)
    (hc4 : (8*n^4)^3*O n < c)
    (hs : s^2=p*c+n) (hcd : c < d) (hd : c^3 ≤ d) (hu : d^3 ≤ c^11)
    (hd' : HugeFactor n P*c^3 < d)
    (hs0 : 0 ≤ s) (hx0 : 0 ≤ x) (hz0 : 0 ≤ z)
    (hx : x^2=p*d+n) (hz : z^2=c*d+n) :
    ∃ w e, Small n c w e ∧ c ∣ w-n^2*z ∧ Reduced n p c s x z d w e P := by
  have hn0 := nonsquare_ne_zero hn
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have ht : 0 < cut n := by unfold cut; positivity
  let f := E n p c s x z d
  have hne : f 2 ≠ 0 := even_seed_nonzero hn hs hx hz 1
  obtain ⟨h12,h21⟩ := two_steps hn0 hp hpc hs (by omega) hcd hd hc1 hs0 hx0 hz0 hx hz
    (L:=L n) rfl hne
  have hupp : d ≤ H n*p^2*c^2*|f 2| := upper hn0 hp hpc hs (by omega) hcd hx hz rfl hne
  have hH : 0 < H n := by unfold H; positivity
  have hmod : c ∣ n*W p c s x z 2-n^2*z := by
    rw [mod2 hs]; exact ⟨-2*n*(s*x-p*z),by ring⟩
  rcases lt_or_ge (cut n*|f 2|) c with h2|h2
  · have hh := seed_squares hs hx hz 2
    change (U p c s x z 2)^2=p*f 2+n^3 ∧ (W p c s x z 2)^2=c*f 2+n^3 at hh
    have hsm := mk_small (w:=n*W p c s x z 2) hc' (mul_ne_zero (pow_ne_zero 2 hn0) hne)
      (by linear_combination n^2*hh.2)
      (by rw [abs_mul,abs_of_nonneg (sq_nonneg _),←mul_assoc]; exact h2)
    refine ⟨_,_,hsm,hmod,Or.inr ⟨⟨n*U p c s x z 2,by linear_combination n^2*hh.1⟩,
      Or.inl ⟨rfl,hupp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩⟩⟩
    have h1 : |f 2| ≤ |n^2*f 2| := by
      rw [abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs (pow_ne_zero 2 hn0))
    rwa [abs_of_pos hsm.pos] at h1
  have hodd : p^3 ≤ O n*c := by
    have hh := odd_bound hn0 hp hc0 hd0 ht hu h2 h12
    apply le_of_mul_le_mul_left _ (show 0<n^12 by positivity)
    unfold O
    linarith only [hh]
  have comp {v : ℤ} (hv : 0<v) (hbig : v^3*O n < c) : v*p < c := by
    by_contra! h
    linarith only [pow_le_pow_left₀ hc0.le h 3,
      mul_le_mul_of_nonneg_left hodd (show 0 ≤ v^3 by positivity),
      mul_lt_mul_of_pos_right hbig hc0,show c^2 ≤ c^3 by nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (sq_nonneg c)]]
  have hp100 := comp (v:=100) (by decide) hc3
  have k4 := C_pos hn0 (n^4) 1 (by decide)
  have hnear (hm : p ≤ P) :
      (cut n*C n (n^4) 1+10*n^2+10)*c < |f 2| := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ H n*P^2*c^2 by positivity)
    unfold HugeFactor at hd'
    linarith only [hd',hupp,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hm 2)
      (show 0 ≤ H n*c^2*|f 2| by positivity)]
  by_cases ho : f 3 = 0
  · obtain ⟨v,hv⟩ := odd_root hn0 hs hx hz ho
    have hgt : P < p := by
      by_contra! h
      have hh : |f 2| ≤ 10*n^2*c := odd_size hn0 hp hpc hs (by omega) hx hz hv
      linarith only [hnear h,hh,show 0 ≤ cut n*C n (n^4) 1*c by positivity,hc0]
    refine ⟨v,n^4*p,mk_small hc' (by positivity) ?_ ?_,?_,
      Or.inl ⟨rfl,hodd,hgt,hv⟩⟩
    · obtain ⟨α,_,hα,_,rfl,_⟩ := hv
      rw [mul_pow,mul_pow,hα,hs]; ring
    · rw [abs_of_pos (show 0 < n^4*p by positivity),←mul_assoc]
      exact comp (by positivity) hc4
    · obtain ⟨α,β,_,_,rfl,hv,_⟩ := hv
      obtain ⟨k,hk⟩ := hmod
      rw [hv] at hk
      refine ⟨k-n^2*β,?_⟩
      linear_combination hk
  have k1 : 0 < 9*n^2 := by positivity
  have k2 := C_pos hn0 (n^2) 1 (by decide)
  have k3 := C_pos hn0 (n^3) (cut n) ht
  have kJ : 0 < J n (cut n) := mul_pos (mul_pos k1 k2) k3
  have kL := L_pos hn0
  have h23 : |f 3| * (p*c) ≤ J n (cut n) * |f 2| := by
    have hh := adjacent_bound hn0 hp hpc hs (show |n| < c by omega) ht le_rfl h2
      (adjacent hs hx hz 1).1
    rw [sq_abs] at hh
    exact move (mul_pos k1 k2) hne h21 hh
  change |f 2| * (p*c)^2 ≤ L n*d at h12
  have h3 : 2*|f 3| ≤ c := by
    have h3' : |f 3| * c^3 ≤ J n (cut n)*L n*d := by
      have hpow : 1 ≤ p^3 := by have : 0 < p^3 := (by positivity); omega
      linarith only [mul_le_mul_of_nonneg_right h23 (sq_nonneg (p*c)),
        mul_le_mul_of_nonneg_left h12 kJ.le,
        mul_le_mul_of_nonneg_right hpow (show 0 ≤ |f 3| * c^3 by positivity)]
    by_contra! h
    have hlt : c^4 < 2*J n (cut n)*L n*d := by
      linarith only [h3',mul_lt_mul_of_pos_right h (show 0 < c^3 by positivity)]
    linarith only [pow_lt_pow_left₀ hlt (by positivity) (show (3:ℕ) ≠ 0 by decide),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ (2*J n (cut n)*L n)^3 by positivity),
      mul_lt_mul_of_pos_right hc2 (show 0<c^11 by positivity)]
  have hadj := (adjacent hs hx hz 2).1
  change n^2*f 2*f 4=(n*f 3-n^4*(p+c))^2-4*(n^4)^2*s^2 at hadj
  have hN : |n| ≤ |n^4| := by
    rw [abs_pow]
    simpa using pow_le_pow_right₀ (Int.one_le_abs hn0) (show 1 ≤ 4 by decide)
  have h4 := adjacent_bound hn0 hp hpc hs (show |n| < c by omega) (T:=1) (by decide)
    (show |f 3| ≤ c by omega) (by simp) hadj
  have hbig : cut n*C n (n^4) 1*c < |f 2| := by
    rcases le_or_gt p P with hm|hm
    · linarith only [hnear hm,show 0 ≤ n^2*c by positivity,hc0]
    have hp2 : p*c ≤ J n (cut n)*|f 2| :=
      (le_mul_of_one_le_left (mul_pos hp hc0).le (Int.one_le_abs ho)).trans h23
    apply lt_of_mul_lt_mul_left _ kJ.le
    linarith only [mul_lt_mul_of_pos_right (hP1.trans_lt hm) hc0,hp2]
  have hsmall : cut n*|f 4| < c := by
    apply lt_of_mul_lt_mul_left _ (abs_nonneg (f 2))
    linarith only [mul_le_mul_of_nonneg_left h4 ht.le,mul_lt_mul_of_pos_right hbig hc0]
  have hh := seed_squares hs hx hz 4
  change (U p c s x z 4)^2=p*f 4+n^5 ∧ (W p c s x z 4)^2=c*f 4+n^5 at hh
  have hne4 : f 4 ≠ 0 := even_seed_nonzero hn hs hx hz 2
  have h8 : 8 ≤ cut n := by unfold cut; have := sq_pos_of_ne_zero hn0; omega
  have hsm := mk_small hc' hne4 hh.2
    ((mul_le_mul_of_nonneg_right h8 (abs_nonneg _)).trans_lt hsmall)
  have hbd := fourth_bound hn0 hp hc0 hu (adjacent_lower hn0 hN hp hp100 hs hc h3 hadj) h12
  rw [abs_of_pos hsm.pos] at hbd
  exact ⟨_,_,hsm,mod4 hs,Or.inr ⟨⟨_,hh.1⟩,Or.inr ⟨rfl,hbd,hh.1⟩⟩⟩

end Dn.Growing
end

/-! Source module Dn.CentralComparable -/
section

/-! Excluding a fixed relation X b + Y c + Z + W s = 0 for comparable
middle entries. A nonzero coefficient W would force |h| = |n| by the
leading two coefficients of a polynomial in s. -/
namespace Dn.Growing.Central
set_option maxHeartbeats 2400000
variable {n a b c r s t h X Y Z W : ℤ}

private theorem quartic (u v w y z : ℤ) (ha : 0 < a) (n : ℤ) :
    ∃ B : ℤ, ∀ {b c s : ℤ}, B < b → b < c → s^2=a*c+n →
      u*c^2+v*c*s+w*c+y*s+z=0 → u=0 ∧ v=0 := by
  let D := a*w-2*n*u
  let E := a^2*y-a*n*v
  let F := u*n^2-a*w*n+a^2*z
  let H := |u|+|a*v|+|D|+|E|+|F|
  refine ⟨H^2+|n|,?_⟩
  intro b c s hb hbc hs he
  have hh : H < |s| := by
    by_contra! h
    have hu := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hu
    have hc : 0<c := by linarith only [hb,hbc,sq_nonneg H,abs_nonneg n]
    linarith only [hu,hb,hbc,neg_le_abs n,hs,
      le_mul_of_one_le_left hc.le (show 1 ≤ a by omega)]
  have he' : u*s^4+(a*v)*s^3+D*s^2+E*s+F=0 := by
    unfold F D E
    linear_combination a^2*he + (u*(s^2-n+a*c)+a*v*s+a*w)*hs
  have hf : F = 0 := by
    apply Dn.Cubic.zero_of_dvd (x:=s) ⟨-u*s^3-a*v*s^2-D*s-E,by linarith only [he']⟩
    unfold H at hh
    linarith only [hh,abs_nonneg u,abs_nonneg (a*v),abs_nonneg D,abs_nonneg E]
  have hs0 : s ≠ 0 := abs_pos.mp (lt_of_le_of_lt (by unfold H; positivity) hh)
  have he'' : u*s^3+(a*v)*s^2+D*s+E=0 := by
    apply mul_right_cancel₀ hs0
    linarith only [he',hf]
  obtain ⟨hu,hv⟩ := Dn.Cubic.poly3 u (a*v) D E s
    (by unfold H at hh; linarith only [hh,abs_nonneg F]) he''
  exact ⟨hu,(mul_eq_zero.mp hv).resolve_left ha.ne'⟩

theorem affine_forbidden (hn : ¬Square n) (ha : 0 < a) (h X Y Z W : ℤ) :
    ∃ B : ℤ, ∀ {b c r s t : ℤ}, B < b → a < b → b < c → 0 ≤ r → 0 ≤ s → 0 ≤ t →
      r^2=a*b+n → s^2=a*c+n → t^2=b*c+n → c ≠ a+b+2*r → r*s-a*t=h →
      X ≠ 0 → X*b+Y*c+Z+W*s=0 → False := by
  by_cases hX : X = 0
  · exact ⟨0,fun _ _ _ _ _ _ _ _ _ _ _ h' _ => h' hX⟩
  by_cases hW : W = 0
  · obtain ⟨B,hB⟩ := irrational_linear hn ha (h:=h) (Y:=Y) (Z:=Z) hX
    refine ⟨B,?_⟩
    intro b c r s t hb hab hbc hr0 hs0 ht0 hr hs ht hi hh _ he
    exact hB hb hab hbc hr0 hs0 ht0 hr hs ht hi hh (by simpa only [hW,zero_mul,add_zero] using he)
  let P := n*a*(X-Y)
  let Q := -n*a*W
  let V := X*(n*(n-a^2)-h^2)-n*a*Z
  let M := (2*a*h)^2*X
  let u := P^2+M*Y
  let v := 2*P*Q+M*W
  let w := 2*P*V+a*Q^2+M*Z
  let y := 2*Q*V
  let z := Q^2*n+V^2-M*X*n
  obtain ⟨B,hB⟩ := quartic u v w y z ha n
  refine ⟨max B (2*n^2+a^2*|n|+|n|),?_⟩
  intro b c r s t hb hab hbc hr0 hs0 ht0 hr hs ht hi hh _ he
  have hn0 := nonsquare_ne_zero hn
  have hh0 := middle_abs_gt hn0 ha ((le_max_right _ _).trans_lt hb) hbc hr0 hs0 hr hs ht hi hh
  have h1 : P*c+Q*s+V=2*a*h*X*t := by
    unfold P Q V
    linear_combination -X*middle_identity hr hs ht hh-n*a*he
  have h2 : u*c^2+v*c*s+w*c+y*s+z=0 := by
    unfold u v w y z M
    linear_combination (P*c+Q*s+V+2*a*h*X*t)*h1 + (2*a*h*X)^2*ht +
      (2*a*h)^2*X*c*he - Q^2*hs
  obtain ⟨hu,hv⟩ := hB ((le_max_left _ _).trans_lt hb) hbc hs h2
  unfold u P M at hu
  unfold v P Q M at hv
  have h3 : 2*h^2*X-n^2*(X-Y)=0 := by
    apply mul_left_cancel₀ (show 2*a^2*W ≠ 0 by positivity)
    linear_combination hv
  have h4 : 4*a^2*h^2*X^2*(n^2-h^2)=0 := by
    linear_combination n^2*hu -
      a^2*(2*h^2*X-n^2*(X-Y))*h3
  have h5 := pow_lt_pow_left₀ hh0 (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  rw [sq_abs,sq_abs] at h5
  have h6 : h ≠ 0 := abs_pos.mp ((abs_nonneg n).trans_lt hh0)
  exact (mul_ne_zero (show 4*a^2*h^2*X^2 ≠ 0 by positivity) (sub_ne_zero.mpr h5.ne)) h4

open Filter

lemma eventually_abs {P : ℤ → ℤ → Prop} (K : ℤ)
    (h : ∀ i : ℤ, ∀ᶠ b : ℤ in atTop, P i b) :
    ∀ᶠ b : ℤ in atTop, ∀ i : ℤ, |i| ≤ K → P i b := by
  simp only [abs_le]
  exact (eventually_all_finite (Set.finite_Icc (-K) K)).mpr (fun i _ => h i)

lemma uniform_forbidden (hn : ¬Square n) (ha : 0 < a) (K : ℤ) :
    ∃ B : ℤ, ∀ b : ℤ, B < b →
      ∀ h : ℤ, |h| ≤ K → ∀ X : ℤ, |X| ≤ K → ∀ Y : ℤ, |Y| ≤ K →
      ∀ Z : ℤ, |Z| ≤ K → ∀ W : ℤ, |W| ≤ K →
      ∀ {c r s t : ℤ}, a < b → b < c → 0 ≤ r → 0 ≤ s → 0 ≤ t →
        r^2=a*b+n → s^2=a*c+n → t^2=b*c+n → c ≠ a+b+2*r → r*s-a*t=h →
        X ≠ 0 → X*b+Y*c+Z+W*s=0 → False := by
  suffices hh : ∀ᶠ b : ℤ in atTop,
      ∀ h : ℤ, |h| ≤ K → ∀ X : ℤ, |X| ≤ K → ∀ Y : ℤ, |Y| ≤ K →
      ∀ Z : ℤ, |Z| ≤ K → ∀ W : ℤ, |W| ≤ K →
      ∀ {c r s t : ℤ}, a < b → b < c → 0 ≤ r → 0 ≤ s → 0 ≤ t →
        r^2=a*b+n → s^2=a*c+n → t^2=b*c+n → c ≠ a+b+2*r → r*s-a*t=h →
        X ≠ 0 → X*b+Y*c+Z+W*s=0 → False by
    obtain ⟨B,hB⟩ := eventually_atTop.mp hh
    exact ⟨B,fun b hb => hB b hb.le⟩
  apply eventually_abs K; intro h
  apply eventually_abs K; intro X
  apply eventually_abs K; intro Y
  apply eventually_abs K; intro Z
  apply eventually_abs K; intro W
  obtain ⟨B,hB⟩ := affine_forbidden hn ha h X Y Z W
  filter_upwards [eventually_gt_atTop B] with b hb
  intro c r s t
  exact hB hb

def cBound (n a K : ℤ) := 2*K^2*(a+|n|)+2*K*9*n^2+2*K

/-- If the secondary quotient is nonzero, b and c are comparable, so
the quotient and the defect are bounded. This gives a forbidden relation.
Once the quotient vanishes, multiplying the equality by b bounds b²/c. -/
theorem secondary (hn : ¬Square n) (ha : 0<a) {K : ℤ} (hk : 0<K) :
    ∃ B : ℤ, ∀ {b c r s t E I X Y Z W : ℤ},
    B < b → a < b → b < c → 0 ≤ r → 0 ≤ s → 0 ≤ t →
    r^2=a*b+n → s^2=a*c+n → t^2=b*c+n → c ≠ a+b+2*r →
    |E| *b ≤ 9*n^2*c → |X| ≤ K → |Y| ≤ K → |Z| ≤ K → |W| ≤ K → X ≠ 0 →
    I*c=X*b+Y*E+Z+W*s → I=0 ∧ b^2 ≤ cBound n a K * c := by
  let L := K+1+6*|n| *(4*K)+K*(9*n^2*(4*K))
  obtain ⟨B,hB⟩ := uniform_forbidden hn ha L
  refine ⟨max B (max (4*K+2*|n|) (max (4*K*9*n^2) (16*K^2*(a+|n|)))),?_⟩
  intro b c r s t E I X Y Z W hb hab hbc hr0 hs0 ht0 hr hs ht hi hE hX hY hZ hW hx he
  simp only [max_lt_iff] at hb
  have hb0 := ha.trans hab
  have hc := hb0.trans hbc
  have hsc : s^2 ≤ (a+|n|)*c := by
    linarith only [hs,le_abs_self n,le_mul_of_one_le_right (abs_nonneg n) (show 1 ≤ c by omega)]
  have he' : |I| *c ≤ |X| *b+K*|E|+K+K*s := by
    rw [←abs_of_pos hc,←abs_mul,he]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (abs_add_le _ _) (add_le_add ?_ hZ)
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul,abs_of_pos hb0]
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hY (abs_nonneg _)
    · rw [abs_mul,abs_of_nonneg hs0]
      exact mul_le_mul_of_nonneg_right hW hs0
  have hI : I=0 := by
    by_contra hI
    have hs' : 4*K*s < c := by
      by_contra! h
      linarith only [pow_le_pow_left₀ hc.le h 2,
        mul_le_mul_of_nonneg_left hsc (sq_nonneg K),
        mul_lt_mul_of_pos_right (hb.2.2.2.trans hbc) hc]
    have he'' : 4*K*|E| < c := by
      apply lt_of_mul_lt_mul_right _ hb0.le
      linarith only [mul_le_mul_of_nonneg_left hE hk.le,mul_lt_mul_of_pos_right hb.2.2.1 hc]
    have hK : 4*K < c := by have := abs_nonneg n; omega
    have h1 : c ≤ 4*K*b := by
      linarith only [he',hs',he'',hK,le_mul_of_one_le_left hc.le (Int.one_le_abs hI),
        mul_le_mul_of_nonneg_right hX hb0.le]
    have h2 : |I| ≤ K+1 := by
      apply le_of_mul_le_mul_right _ hc
      linarith only [he',hs',he'',hK,mul_le_mul_of_nonneg_right hX hb0.le,
        mul_le_mul_of_nonneg_left hbc.le hk.le,hc]
    have h3 : |E| ≤ 9*n^2*(4*K) := by
      apply le_of_mul_le_mul_right _ hb0
      linarith only [hE,mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
    have hh := middle_abs_le ha hab hbc (by omega) h1 hr0 hs0 ht0 hr hs ht rfl
    have hL : K+1 ≤ L := by
      unfold L
      linarith only [show 0 ≤ 6*|n| *(4*K) by positivity,show 0 ≤ K*(9*n^2*(4*K)) by positivity]
    have hh' : |r*s-a*t| ≤ L := by
      unfold L
      linarith only [hh,hk,show 0 ≤ K*(9*n^2*(4*K)) by positivity]
    have hz' : |Y*E+Z| ≤ L := by
      apply le_trans (abs_add_le _ _)
      rw [abs_mul]
      unfold L
      linarith only [mul_le_mul hY h3 (abs_nonneg _) hk.le,hZ,
        show 0 ≤ 6*|n| *(4*K) by positivity]
    exact hB b hb.1 _ hh' X (by omega) (-I) (by rw [abs_neg];omega)
      _ hz' W (by omega) hab hbc hr0 hs0 ht0 hr hs ht hi rfl hx (by linarith only [he])
  refine ⟨hI,?_⟩
  have hb1 : b ≤ K*|E|+K+K*s := by
    have h0 : X*b = -(Y*E+Z+W*s) := by rw [hI] at he; linarith only [he]
    have h1 := le_mul_of_one_le_left hb0.le (Int.one_le_abs hx)
    rw [←abs_of_pos hb0,←abs_mul,h0,abs_neg,abs_of_pos hb0] at h1
    apply h1.trans
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (abs_add_le _ _) (add_le_add ?_ hZ)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hY (abs_nonneg _)
    · rw [abs_mul,abs_of_nonneg hs0]
      exact mul_le_mul_of_nonneg_right hW hs0
  unfold cBound
  linarith only [mul_le_mul_of_nonneg_right hb1 hb0.le,
    mul_le_mul_of_nonneg_left hE hk.le,
    mul_le_mul_of_nonneg_left hsc (sq_nonneg K),
    mul_le_mul_of_nonneg_left hbc.le hk.le,sq_nonneg (b-K*s),sq_nonneg (K*s)]

end Dn.Growing.Central
end

/-! Source module Dn.CentralResidue -/
section

/-! Integer form of the central congruence in Section 6. The denominator
factor L is twice the square of the common root denominator R. -/
namespace Dn.Growing.Central
set_option maxHeartbeats 2000000
variable {n a b c d r s t x y z w w' e f i j J R u v ε δ : ℤ} {m : ℕ}

private lemma translate (hc : 0 < c)
    (hs : s^2=a*c+n) (hf : w^2=c*f+n*R^2)
    (hw : w=ε*R*s+J*c) (hε : ε^2=1)
    (hu : u^2=a*f+n*R^2) (hj : J=0 ∨ J^2=R^2) :
    ∃ U V : ℤ, u=U+V*s ∧ |U| ≤ R^2*(a^2+|n|) ∧ |V| ≤ |R| ∧
      ((J=0 ∧ V=0 ∧ U^2=R^2*(a^2+n)) ∨
       (J^2=R^2 ∧ ∃ η : ℤ, η^2=1 ∧ U=η*ε*R*a ∧ V=η*J)) := by
  have he : f=R^2*a+2*ε*R*s*J+J^2*c := by
    apply mul_left_cancel₀ hc.ne'
    rw [hw] at hf
    linear_combination -hf+R^2*s^2*hε+R^2*hs
  rcases hj with hj|hj
  · have h1 : u^2=R^2*(a^2+n) := by
      rw [hj] at he
      linear_combination hu+a*he
    refine ⟨u,0,by ring,?_,by rw [abs_zero]; exact abs_nonneg _,Or.inl ⟨hj,rfl,h1⟩⟩
    have hh : |u| ≤ u^2 := by
      by_cases h : u=0
      · simp [h]
      nlinarith only [Int.one_le_abs h,sq_abs u]
    linarith only [h1,hh,mul_le_mul_of_nonneg_left (le_abs_self n) (sq_nonneg R)]
  · have h1 : u^2=(ε*R*a+J*s)^2 := by
      linear_combination hu+a*he-R^2*a^2*hε-J^2*hs-n*hj
    obtain ⟨η,hη,hu'⟩ := signs h1
    have hv : |η*J|=|R| := by
      have hh : (η*J)^2=R^2 := by rw [mul_pow,hη,hj,one_mul]
      nlinarith only [hh,sq_abs (η*J),sq_abs R,abs_nonneg (η*J),abs_nonneg R]
    refine ⟨η*ε*R*a,η*J,by linear_combination hu',?_,hv.le,Or.inr ⟨hj,η,hη,rfl,rfl⟩⟩
    have h2 : (η*ε*R*a)^2=R^2*a^2 := by rw [mul_pow,mul_pow,mul_pow,hη,hε]; ring
    have h3 : |η*ε*R*a| ≤ (η*ε*R*a)^2 := by
      by_cases hh : η*ε*R*a=0
      · simp [hh]
      nlinarith only [Int.one_le_abs hh,sq_abs (η*ε*R*a)]
    linarith only [h2,h3,show 0 ≤ R^2*|n| by positivity]

def boundA (n a R m : ℤ) := 2*R^2*m^2*a+2*|R| *m*(R^2*(a^2+|n|))
def boundB (n R m : ℤ) := |R| *|n| *|R|+2*|R| *m*|R| *|n|

def Form (n a R J A B : ℤ) (m : ℕ) : Prop :=
  ∃ k ε U V : ℤ, 0 < k ∧ 2*k ≤ m ∧ ε^2=1 ∧
    A=2*R^2*k^2*a+2*ε*R*k*U ∧ B=ε*R*n*J+2*ε*R*k*V*n ∧
    ((J=0 ∧ V=0 ∧ U^2=R^2*(a^2+n)) ∨
      (J^2=R^2 ∧ ∃ η : ℤ, η^2=1 ∧ U=η*ε*R*a ∧ V=η*J))

structure Relation (n a b c r s t d y z J A B l Q : ℤ) (m : ℕ) : Prop where
  shape : Form n a (n^m) J A B m
  absA : |A| ≤ boundA n a (n^m) m
  absB : |B| ≤ boundB n (n^m) m
  ne : l ≠ 0
  small : |l| ≤ m
  one : |l|=1 → E n b c t y z d 2=n^2*a
  eq : Q*c=(A-2*(n^m)^2*l^2*b)*s-2*(n^m)^2*l*t*r+B

theorem residue (hn : n ≠ 0) (ha : 0<a) (hc : 0<c)
    (hr : r^2=a*b+n) (hs : s^2=a*c+n)
    (hf : w^2=c*f+n^(2*m+1)) (he : w'^2=c*e+n^(2*m+1))
    (hi : EvenReduction n a c s d x z w f i m)
    (hj : EvenReduction n b c t d y z w' e j m)
    (hw : w=w'+J*c) (hmod : c ∣ n^m*(n*J+i-j))
    (heq : e=(n^m)^2*a) (hJ : J=0 ∨ J^2=(n^m)^2) :
    ∃ A B l Q : ℤ, Relation n a b c r s t d y z J A B l Q m := by
  obtain ⟨k,u,hk,hkm,hu,rfl,_⟩ := hi
  obtain ⟨l,v,hl,hlm,hv,rfl,hel,_⟩ := hj
  rw [Dn.Growing.normalize_power] at he hf hu hv
  let R := n^m
  have hw' : w'^2=(R*s)^2 := by
    rw [he,heq,mul_pow,hs]; unfold R; ring
  have hv' : v^2=(R*r)^2 := by
    rw [hv,heq,mul_pow,hr]; unfold R; ring
  obtain ⟨ε,hε,hew⟩ := signs hw'
  obtain ⟨δ,hδ,hdv⟩ := signs hv'
  rw [←mul_assoc] at hew hdv
  rw [hew] at hw
  obtain ⟨U,V,hu',hU,hV,hform⟩ := translate hc hs hf hw hε hu hJ
  obtain ⟨q,hq⟩ := hmod
  let A := 2*R^2*(k:ℤ)^2*a+2*ε*R*k*U
  let B := ε*R*n*J+2*ε*R*k*V*n
  let j := ε*δ*(l:ℤ)
  let Q := ε*q-2*ε*R*((k:ℤ)^2*a*J+k*V*a)
  have heps : |ε|=1 := by nlinarith only [hε,sq_abs ε,abs_nonneg ε]
  have hdel : |δ|=1 := by nlinarith only [hδ,sq_abs δ,abs_nonneg δ]
  have hj' : |j|=(l:ℤ) := by
    unfold j
    rw [abs_mul,abs_mul,heps,hdel,abs_of_nonneg (Int.natCast_nonneg l)]; ring
  have hk' : (k:ℤ) ≤ m := by omega
  have hJ' : |J| ≤ |R| := by
    rcases hJ with h|h
    · rw [h,abs_zero]; exact abs_nonneg _
    · change J^2=R^2 at h
      nlinarith only [h,sq_abs J,sq_abs R,abs_nonneg J,abs_nonneg R]
  refine ⟨A,B,j,Q,⟨⟨k,ε,U,V,by omega,by omega,hε,rfl,rfl,hform⟩,?_,?_,
    abs_pos.mp (by omega),by omega,?_,?_⟩⟩
  · apply le_trans (abs_add_le _ _)
    change _ ≤ boundA n a R m
    unfold boundA
    rw [abs_of_nonneg (show 0 ≤ 2*R^2*(k:ℤ)^2*a by positivity),abs_mul _ U,
      abs_mul _ (k:ℤ),abs_mul _ R,abs_mul _ ε,heps,abs_of_nonneg (Int.natCast_nonneg k)]
    norm_num
    gcongr
  · apply le_trans (abs_add_le _ _)
    change _ ≤ boundB n R m
    unfold boundB
    simp only [abs_mul,heps,abs_of_nonneg (Int.natCast_nonneg k)]
    norm_num
    gcongr
  · intro h
    have hl1 : l=1 := by omega
    subst l
    apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero (m-1) hn))
    rw [←hel,heq,show n^m=n^(m-1)*n by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
    ring
  · unfold evenTerm at hq
    rw [hw,hu',hew,hdv] at hq
    change R*_=_ at hq
    change _=(A-2*R^2*j^2*b)*s-2*R^2*j*t*r+B
    have hj2 : j^2=(l:ℤ)^2 := by unfold j; rw [mul_pow,mul_pow,hε,hδ];ring
    rw [hj2]
    unfold Q A B j
    linear_combination -ε*hq+2*ε*R*(k:ℤ)*V*hs+
      2*R^2*((k:ℤ)^2*a-(l:ℤ)^2*b)*s*hε

end Dn.Growing.Central
end

/-! Source module Dn.CentralBound -/
section
/-! The exact affine consequence of the central congruence. -/
namespace Dn.Growing.Central
set_option maxHeartbeats 2200000
variable {n a b c r s t d y z J A B l Q R k m' K L : ℤ} {m : ℕ}

def lin (a L l : ℤ) := -2*L*l*(l+1)*a
def con (n a A L l : ℤ) := 2*A*a-L*l*n
def coef (n L l : ℤ) := -n*L*l*(2*l+1)
def res (n a A L l : ℤ) := 2*n*A-L*l*a*n

def cap (n a R m : ℤ) :=
  let L := 2*R^2
  let X := boundA n a R m
  let Y := boundB n R m
  1+2*L*m*(m+1)*a+(2*X*a+L*m*|n|)+
    |n| *L*m*(2*m+1)+L*m+(2*|n| *X+L*m*a*|n|)+2*Y

lemma cap_pos (ha : 0 < a) (n R : ℤ) (m : ℕ) : 0 < cap n a R m := by
  unfold cap boundA boundB
  dsimp
  positivity

private lemma add_caps {a b c d e f g h i j k l : ℤ}
    (h1 : |a| ≤ g) (h2 : |b| ≤ h) (h3 : |c| ≤ i)
    (h4 : |d| ≤ j) (h5 : |e| ≤ k) (h6 : |f| ≤ l) :
    let M := 1+g+h+i+j+k+l
    |a| ≤ M ∧ |b| ≤ M ∧ |c| ≤ M ∧ |d| ≤ M ∧ |e| ≤ M ∧ |f| ≤ M := by
  dsimp
  have := abs_nonneg a
  have := abs_nonneg b
  have := abs_nonneg c
  have := abs_nonneg d
  have := abs_nonneg e
  have := abs_nonneg f
  omega

lemma coeffs (ha : 0 < a) (h : Relation n a b c r s t d y z J A B l Q m) :
    let L := 2*(n^m)^2
    let K := cap n a (n^m) m
    |lin a L l| ≤ K ∧ |con n a A L l| ≤ K ∧
    |coef n L l| ≤ K ∧ |L*l| ≤ K ∧ |res n a A L l| ≤ K ∧ |2*B| ≤ K := by
  let R := n^m
  let L := 2*R^2
  let X := boundA n a R m
  let Y := boundB n R m
  have hl := h.small
  have hl1 : |l+1| ≤ (m:ℤ)+1 := by linarith only [hl,abs_add_le l 1,abs_one (α:=ℤ)]
  have hl2 : |2*l+1| ≤ 2*(m:ℤ)+1 := by
    have hu := abs_add_le (2*l) 1
    rw [abs_mul,abs_of_pos (show (0:ℤ)<2 by decide),abs_one] at hu
    omega
  have hx : |A| ≤ X := h.absA
  have hy : |B| ≤ Y := h.absB
  have hx0 : 0 ≤ X := (abs_nonneg _).trans hx
  have hy0 : 0 ≤ Y := (abs_nonneg _).trans hy
  have hl0 : 0 ≤ L := by unfold L; positivity
  have h1 : |lin a L l| ≤ 2*L*m*((m:ℤ)+1)*a := by
    unfold lin
    simp only [abs_mul,abs_neg,abs_of_nonneg hl0,abs_of_pos ha,abs_of_pos (show (0:ℤ)<2 by decide)]
    gcongr
  have h2 : |con n a A L l| ≤ 2*X*a+L*m*|n| := by
    refine le_trans (abs_sub _ _) ?_
    simp only [abs_mul,abs_of_nonneg hl0,abs_of_pos ha,abs_of_pos (show (0:ℤ)<2 by decide)]
    gcongr
  have h3 : |coef n L l| ≤ |n| *L*m*(2*(m:ℤ)+1) := by
    unfold coef
    simp only [abs_mul,abs_neg,abs_of_nonneg hl0]
    gcongr
  have h4 : |L*l| ≤ L*m := by rw [abs_mul,abs_of_nonneg hl0];gcongr
  have h5 : |res n a A L l| ≤ 2*|n| *X+L*m*a*|n| := by
    refine le_trans (abs_sub _ _) ?_
    simp only [abs_mul,abs_of_nonneg hl0,abs_of_pos ha,abs_of_pos (show (0:ℤ)<2 by decide)]
    gcongr
  have h6 : |2*B| ≤ 2*Y := by rw [abs_mul,abs_of_pos (show (0:ℤ)<2 by decide)];gcongr
  exact add_caps h1 h2 h3 h4 h5 h6

lemma from_residue (hn : ¬Square n) (ha : 0 < a) (m : ℕ) :
    let L := 2*(n^m)^2
    let K := cap n a (n^m) m
    ∃ B₀ : ℤ, ∀ {b c r s t d y z J A B l Q : ℤ}, B₀ < b → a < b → b < c →
      0 ≤ s → 0 ≤ t → 0 ≤ r → s^2=a*c+n → t^2=b*c+n → r^2=a*b+n →
      c ≠ a+b+2*r → Relation n a b c r s t d y z J A B l Q m →
      2*Q*s=lin a L l*b+con n a A L l ∧ b^2 ≤ cBound n a K * c := by
  let L := 2*(n^m)^2
  let K := cap n a (n^m) m
  have hn0 := nonsquare_ne_zero hn
  have hn1 := abs_pos.mpr hn0
  have hk : 0 < K := cap_pos ha n _ _
  obtain ⟨B₀,hB⟩ := secondary hn ha hk
  refine ⟨max B₀ (4*|n|),?_⟩
  intro b c r s t d y z J A B l Q hb hab hbc hs0 ht0 hr0 hs ht hr hi h
  have hb0 := ha.trans hab
  let E := n*(a+b+c)+2*a*b*c-2*r*s*t
  have hE : |E| * b ≤ 9*n^2*c := by
    refine le_trans ?_ (defect hn1 ha hab hbc (by omega) hr0 hs0 ht0 hr hs ht)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb0.le (by omega)) (abs_nonneg _)
  let I := 2*Q*s-(lin a L l*b+con n a A L l)
  have he : I*c=coef n L l*b+(L*l)*E+res n a A L l+2*B*s := by
    have hq : Q*c=(A-L*l^2*b)*s-L*l*t*r+B := h.eq
    unfold I E lin con coef res
    linear_combination 2*s*hq+2*(A-L*l^2*b)*hs
  obtain ⟨_,_,hx,hy,hz,hw⟩ := coeffs ha h
  have hl := h.ne
  have hx0 : coef n L l ≠ 0 := by
    unfold coef L
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn0) (by positivity)) hl) (show 2*l+1 ≠ 0 by omega)
  obtain ⟨hI,hb2⟩ := hB ((le_max_left _ _).trans_lt hb) hab hbc hr0 hs0 ht0 hr hs ht hi hE
    hx hy hz hw hx0 he
  exact ⟨sub_eq_zero.mp hI,hb2⟩

lemma one_bound (hn : n ≠ 0) (ha : 0<a) (hb : 0 < b) (hbc : b<c)
    (ht : t^2=b*c+n) (hc : 4*|n| < c)
    (hcd : c < d) (hy : y^2=b*d+n) (hz : z^2=c*d+n)
    (h : Relation n a b c r s t d y z J A B l Q m)
    (hk : b^2 ≤ K*c) (hl : |l|=1) :
    d ≤ (H n*K*(n^2*a))*c^3 := by
  have h1 := upper hn hb hbc ht hc hcd hy hz (h.one hl).symm (by positivity)
  have hH : 0 < H n := by unfold H; positivity
  rw [abs_of_pos (show 0 < n^2*a by positivity)] at h1
  linarith only [h1,mul_le_mul_of_nonneg_right hk (show 0 ≤ H n*c^2*(n^2*a) by positivity)]

lemma linear_bound (ha : 0<a) (hb : 0<b) (hbc : b<c) (hc : 4*|n| < c)
    (hs : s^2=a*c+n) {U V D : ℤ} (he : D*s=U*b+V)
    (hk : 0<K) (hu : |U| ≤ K) (hv : |V| ≤ K)
    (hbl : b^2 ≤ L*c) :
    |D| ≤ 8*K^2*L := by
  have hc0 := hb.trans hbc
  have hs' : c ≤ 2*s^2 := by
    linarith only [hs,hc,neg_le_abs n,abs_nonneg n,le_mul_of_one_le_left hc0.le (show 1 ≤ a by omega)]
  have h1 : |D*s| ≤ 2*K*b := by
    rw [he]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul,abs_of_pos hb]
    linarith only [hv,mul_le_mul_of_nonneg_right hu hb.le,le_mul_of_one_le_right hk.le (show 1 ≤ b by omega)]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs,mul_pow] at h2
  have h3 : |D| ≤ D^2 := by
    by_cases h : D=0
    · simp [h]
    nlinarith only [Int.one_le_abs h,sq_abs D]
  apply le_of_mul_le_mul_right _ hc0
  linarith only [mul_le_mul_of_nonneg_right h3 hc0.le,mul_le_mul_of_nonneg_left hs' (sq_nonneg D),
    h2,mul_le_mul_of_nonneg_left hbl (sq_nonneg K)]

end Dn.Growing.Central
end

/-! Source module Dn.Central -/
section
/-! The separated central alternative in Section 6. -/
namespace Dn.Growing
open Central
set_option maxHeartbeats 1300000

private lemma exclude_one {n a b c r s t d y z J A B l Q K : ℤ} {m : ℕ}
    (hn : n ≠ 0) (ha : 0<a) (hb : 0 < b) (hbc : b<c)
    (ht : t^2=b*c+n) (hc : 4*|n| < c)
    (hcd : c < d) (hy : y^2=b*d+n) (hz : z^2=c*d+n)
    (h : Relation n a b c r s t d y z J A B l Q m)
    (hk : b^2 ≤ K*c) (hu : c^11 < d^3)
    (hlarge : (H n*K*(n^2*a))^3 < c) : 1 < |l| := by
  by_contra! hle
  have hh := one_bound hn ha hb hbc ht hc hcd hy hz h hk
    (le_antisymm hle (Int.one_le_abs h.ne))
  have hc0 := hb.trans hbc
  have hd0 := hc0.trans hcd
  have hp : c^10 ≤ c^11 := pow_le_pow_right₀ (by omega) (by decide)
  linarith only [hu,hp,pow_le_pow_left₀ hd0.le hh 3,
    mul_lt_mul_of_pos_right hlarge (show 0<c^9 by positivity)]

/-- The arithmetic content of the central case, retaining the signed
index and the actual scaled coefficient. -/
theorem central_strong {n a : ℤ} (hn : ¬Square n) (ha : 0 < a) (M : ℕ) :
    ∃ T B H₀ : ℤ, 8 ≤ T ∧ ∀ {b c d s t r x y z w f i w' e j J : ℤ},
      B < b → a < b → b < c → c < d → 0 ≤ s → 0 ≤ t → 0 ≤ r →
      s^2=a*c+n → t^2=b*c+n → r^2=a*b+n → c ≠ a+b+2*r →
      FixedSeed n a c s d x z w f i M →
      ReducedSeed n b c t d y z T w' e j (M+2) →
      EvenReduction n b c t d y z w' e j (M+2) →
      |J| ≤ translateBound n M → w=w'+J*c → c ∣ n^(M+2)*(n*J+i-j) →
      x^2=a*d+n → y^2=b*d+n → z^2=c*d+n → c^11 < d^3 →
      let L := 2*(n^(M+2))^2
      ∃ A B' l Q : ℤ, Relation n a b c r s t d y z J A B' l Q (M+2) ∧
        1 < |l| ∧ 2*Q ≠ 0 ∧ lin a L l ≠ 0 ∧
        |2*Q| ≤ H₀ ∧ |lin a L l| ≤ H₀ ∧ |con n a A L l| ≤ H₀ ∧
        2*Q*s=lin a L l*b+con n a A L l := by
  obtain ⟨T,B,hT,hB⟩ := middle_even hn ha M
  obtain ⟨B',hB'⟩ := from_residue hn ha (M+2)
  let K := cap n a (n^(M+2)) (M+2)
  let G := cBound n a K
  let L := 2*(n^(M+2))^2
  have hk : 0 < K := cap_pos ha n _ _
  have hn0 := nonsquare_ne_zero hn
  have hl : 0<L := by unfold L; positivity
  refine ⟨T,max (max B B') (max (max K (4*|n|)) ((H n*G*(n^2*a))^3)),
    max K (8*K^2*G),hT,?_⟩
  intro b c d s t r x y z w f i w' e j J hbig hab hbc hcd hs0 ht0 hr0 hs ht hr hi
    hf he hj hJ hw hm _hx hy hz hu
  simp only [max_lt_iff] at hbig
  obtain ⟨heq,hJ'⟩ := hB hbig.1.1 hab hbc hcd hs0 ht0 hr0 hs ht hr hi hf he hj hJ hw hm
  have hb := ha.trans hab
  have hc := hb.trans hbc
  obtain ⟨A,B'',l,Q,hrel⟩ :=
    residue hn0 ha hc hr hs hf.sq he.sq hf.shape hj hw hm heq hJ'
  obtain ⟨hlin,hgap⟩ := hB' hbig.1.2 hab hbc hs0 ht0 hr0 hs ht hr hi hrel
  have hc' := hbig.2.1.2.trans hbc
  have h1 := exclude_one hn0 ha hb hbc ht hc' hcd hy hz hrel hgap hu (hbig.2.2.trans hbc)
  have hl0 := hrel.ne
  have hl1 : l+1 ≠ 0 := by
    intro h
    rw [show l = -1 by omega,abs_neg,abs_one] at h1
    omega
  have hnl : lin a L l ≠ 0 := by
    unfold lin
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) hl0) hl1) ha.ne'
  obtain ⟨hU,hV,_⟩ := coeffs ha hrel
  have hQ : 2*Q ≠ 0 := by
    intro hQ
    rw [hQ,zero_mul,eq_comm] at hlin
    have hh := le_mul_of_one_le_left hb.le (Int.one_le_abs hnl)
    rw [←abs_of_pos hb,←abs_mul,eq_neg_of_add_eq_zero_left hlin,abs_neg,abs_of_pos hb] at hh
    exact hbig.2.1.1.not_le (hh.trans hV)
  have hD := linear_bound ha hb hbc hc' hs hlin hk hU hV hgap
  exact ⟨A,B'',l,Q,hrel,h1,hQ,hnl,hD.trans (le_max_right _ _),
    hU.trans (le_max_left _ _),hV.trans (le_max_left _ _),hlin⟩

/-- Uniform bounded-coefficient form for the affine comparison. -/
theorem central_affine {n a : ℤ} (hn : ¬Square n) (ha : 0 < a) (M : ℕ) :
    ∃ T B H : ℤ, 8 ≤ T ∧ ∀ {b c d s t r x y z w f i w' e j J : ℤ},
      B < b → a < b → b < c → c < d → 0 ≤ s → 0 ≤ t → 0 ≤ r →
      s^2=a*c+n → t^2=b*c+n → r^2=a*b+n → c ≠ a+b+2*r →
      FixedSeed n a c s d x z w f i M →
      ReducedSeed n b c t d y z T w' e j (M+2) →
      EvenReduction n b c t d y z w' e j (M+2) →
      |J| ≤ translateBound n M → w=w'+J*c → c ∣ n^(M+2)*(n*J+i-j) →
      x^2=a*d+n → y^2=b*d+n → z^2=c*d+n → c^11 < d^3 →
      ∃ D U V : ℤ, D ≠ 0 ∧ U ≠ 0 ∧ |D| ≤ H ∧ |U| ≤ H ∧ |V| ≤ H ∧ D*s=U*b+V := by
  obtain ⟨T,B,H,hT,hB⟩ := central_strong hn ha M
  refine ⟨T,B,H,hT,?_⟩
  intro b c d s t r x y z w f i w' e j J hb hab hbc hcd hs0 ht0 hr0 hs ht hr hi
    hf he hj hJ hw hm hx hy hz hu
  obtain ⟨_,_,_,_,_,_,hD,hU,hd,hu,hv,heq⟩ :=
    hB hb hab hbc hcd hs0 ht0 hr0 hs ht hr hi hf he hj hJ hw hm hx hy hz hu
  exact ⟨_,_,_,hD,hU,hd,hu,hv,heq⟩

end Dn.Growing
end

/-! Source module Dn.FixedAffine -/
section
/-!
The separated affine case of §6. All thresholds are uniform in the
middle entries. A single sufficiently large solution makes both
coefficients of the residual vanish.
-/
namespace Dn.Growing
set_option maxHeartbeats 1300000
variable {n a b c r s t D U V X Y A B : ℤ}

private theorem small_square_difference (h : X^2-Y^2=A-B*r^2)
    (h₀ : 0 < r) (h₁ : |A|+|B| < r) (h₂ : r^3 ≤ |Y|) :
    X^2=Y^2 ∧ A=0 ∧ B=0 := by
  have hr : r ≤ r^2 := by nlinarith only [h₀]
  have hlarge : |A-B*r^2| < |Y| := by
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    linarith only [mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos h₀),h₂,
      le_mul_of_one_le_right (abs_nonneg A) (show 1 ≤ r^2 by omega)]
  have he : A-B*r^2 = 0 := by
    by_contra hn
    rw [sq_sub_sq] at h
    have hu := Int.le_of_dvd (abs_pos.mpr hn)
      ((dvd_abs _ _).mpr ((abs_dvd _ _).mpr (show X+Y ∣ A-B*r^2 from ⟨_,h.symm⟩)))
    have hv := Int.le_of_dvd (abs_pos.mpr hn)
      ((dvd_abs _ _).mpr ((abs_dvd _ _).mpr (show X-Y ∣ A-B*r^2 from ⟨X+Y,by
        rw [mul_comm (X-Y)]; exact h.symm⟩)))
    rw [abs_le] at hu hv
    rcases le_or_gt 0 Y with hy|hy
    · rw [abs_of_nonneg hy] at hlarge
      omega
    · rw [abs_of_neg hy] at hlarge
      omega
  have hb : B=0 := by
    by_contra hne
    have hq := Int.one_le_abs hne
    have he' := congrArg abs (sub_eq_zero.mp he)
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)] at he'
    linarith only [h₁,he',le_mul_of_one_le_left (sq_nonneg r) hq,
      hr,abs_nonneg B]
  rw [hb] at he
  exact ⟨by linarith only [h,hb,congrArg (fun x : ℤ => x*r^2) hb,he],
    by simpa using he,hb⟩

private theorem affine_core (hn : n ≠ 0) (ha : 0 < a) (hD : D ≠ 0) (hU : U ≠ 0) (V : ℤ) :
    ∃ B : ℤ, ∀ {r s t : ℤ}, B < r → r ≤ s → 0 ≤ t →
      D*s=U*r^2+V → (a*t)^2=(r^2-n)*(s^2-n)+a^2*n →
      0 < U*D ∧ 2*D*(a*t)=r*(2*D*s-U*n) ∧
      V^2=D^2*(a^2+n) ∧ n*U^2+4*U*V+4*D^2=0 := by
  let A := 4*n*(D^2*(a^2+n)-V^2)
  let B := n*(4*D^2+4*U*V+n*U^2)
  refine ⟨max (max (|A|+|B|) |2*V-U*n|) (max |U*V| |D*U*n|),?_⟩
  intro r s t hr hrs ht hs he
  simp only [max_lt_iff] at hr
  obtain ⟨⟨hr₁,hr₂⟩,hr₃,hr₄⟩ := hr
  have hr0 := (abs_nonneg _).trans_lt hr₃
  have hr2 : r ≤ r^2 := by nlinarith only [hr0]
  have hs0 := hr0.trans_le hrs
  have hp : 0 < U*D := by
    apply pos_of_mul_pos_left _ hs0.le
    rw [mul_assoc,hs]
    have hq : 1 ≤ U^2 := by have := sq_pos_of_ne_zero hU; omega
    linarith only [hr₃,hr2,neg_le_abs (U*V),le_mul_of_one_le_left (sq_nonneg r) hq]
  have hd : 1 ≤ D^2 := by have := sq_pos_of_ne_zero hD; omega
  have hy : 0 < D*(2*D*s-U*n) := by
    linarith only [le_mul_of_one_le_left hs0.le hd,hr₄,hrs,le_abs_self (D*U*n),hs0]
  have hbig : r^3 ≤ |r*(2*D*s-U*n)| := by
    rw [abs_mul,abs_of_pos hr0,pow_succ' r 2]
    apply mul_le_mul_of_nonneg_left _ hr0.le
    have hh := abs_sub (2*D*s-U*n) (2*V-U*n)
    rw [show 2*D*s-U*n-(2*V-U*n)=2*U*r^2 by linarith only [hs],abs_mul _ (r^2),
      abs_of_nonneg (sq_nonneg r),abs_mul 2 U,abs_of_pos (by decide : (0:ℤ)<2)] at hh
    linarith only [hh,hr₂,hr2,le_mul_of_one_le_left (sq_nonneg r) (Int.one_le_abs hU)]
  have hres : (2*D*(a*t))^2-(r*(2*D*s-U*n))^2=A-B*r^2 := by
    unfold A B
    linear_combination 4*D^2*he-4*n*(D*s+V)*hs
  obtain ⟨hsq,hA,hB⟩ := small_square_difference hres hr0 hr₁ hbig
  refine ⟨hp,?_,?_,?_⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · exact h
    · linarith only [congrArg (fun q : ℤ => D*q) h,mul_pos hr0 hy,
        show 0 ≤ D^2*a*t by positivity]
  · unfold A at hA
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left (mul_ne_zero (by decide) hn))).symm
  · unfold B at hB
    linarith only [(mul_eq_zero.mp hB).resolve_left hn]

/-- Integral version with the affine relation D s = U b + V. -/
theorem fixed_affine_int (hn : n ≠ 0) (ha : 0 < a) (hD : D ≠ 0) (hU : U ≠ 0) (V : ℤ) :
    ∃ B : ℤ, ∀ {b c r s t : ℤ}, B < b → b < c → 0 ≤ r → 0 ≤ s → 0 ≤ t →
      r^2=a*b+n → s^2=a*c+n → t^2=b*c+n → D*s=U*b+V →
      0 < U*(D*a) ∧ 2*(D*a)*(a*t)=r*(2*(D*a)*s-U*n) ∧
      (V*a-U*n)^2=(D*a)^2*(a^2+n) ∧ n*U^2+4*U*(V*a-U*n)+4*(D*a)^2=0 := by
  obtain ⟨B,hB⟩ := affine_core hn ha (mul_ne_zero hD ha.ne') hU (V*a-U*n)
  refine ⟨B^2+|n|,?_⟩
  intro b c r s t hb hbc hr0 hs0 ht0 hr hs ht he
  have hb0 : 0 < b := by linarith only [hb,sq_nonneg B,abs_nonneg n]
  have hr' : B < r := by
    by_contra! h
    linarith only [pow_le_pow_left₀ hr0 h 2,hr,hb,neg_le_abs n,
      le_mul_of_one_le_left hb0.le (show 1 ≤ a by omega)]
  have hrs : r ≤ s := by nlinarith only [hs0,hr,hs,mul_lt_mul_of_pos_left hbc ha]
  apply hB hr' hrs ht0
  · linear_combination a*he-U*hr
  · rw [mul_pow,ht,hr,hs]
    ring

/-- Rational version, with the two coefficients and sign used in §6. -/
theorem fixed_affine (hn : n ≠ 0) (ha : 0 < a) (hD : D ≠ 0) (hU : U ≠ 0) (V : ℤ) :
    let α := (U:ℚ)/(D*a)
    let β := ((V:ℚ)*a-U*n)/(D*a)
    ∃ B : ℤ, ∀ {b c r s t : ℤ}, B < b → b < c → 0 ≤ r → 0 ≤ s → 0 ≤ t →
      r^2=a*b+n → s^2=a*c+n → t^2=b*c+n → D*s=U*b+V →
      0 < α ∧ (s:ℚ)=α*r^2+β ∧ (a:ℚ)*t=r*(s-α*n/2) ∧
      β^2=(a:ℚ)^2+n ∧ n*α^2+4*α*β+4=0 := by
  obtain ⟨B,hB⟩ := fixed_affine_int hn ha hD hU V
  refine ⟨B,?_⟩
  intro b c r s t hb hbc hr0 hs0 ht0 hr hs ht he
  obtain ⟨hp,hq,h₁,h₂⟩ := hB hb hbc hr0 hs0 ht0 hr hs ht he
  have hD' : (D:ℚ) ≠ 0 := by exact_mod_cast hD
  have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hf : (D:ℚ)*a*s=U*(r:ℚ)^2+(V*a-U*n:ℚ) := by
    exact_mod_cast (show D*a*s=U*r^2+(V*a-U*n) by linear_combination a*he-U*hr)
  have ht' : 2*((D:ℚ)*a)*(a*t:ℚ)=r*(2*(D*a:ℚ)*s-U*n) := by exact_mod_cast hq
  have hb' : (V*a-U*n:ℚ)^2=(D*a:ℚ)^2*((a:ℚ)^2+n) := by exact_mod_cast h₁
  have hn' : n*(U:ℚ)^2+4*U*(V*a-U*n:ℚ)+4*(D*a:ℚ)^2=0 := by exact_mod_cast h₂
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh : 0 < (U:ℚ)*(D*a:ℚ) := by exact_mod_cast hp
    have heq : (U:ℚ)/(D*a) = (U*(D*a):ℚ)/(D*a:ℚ)^2 := by field_simp; ring
    rw [heq]
    exact div_pos hh (sq_pos_of_ne_zero (mul_ne_zero hD' ha'))
  · field_simp
    linarith only [hf]
  · field_simp
    linarith only [ht']
  · field_simp
    linarith only [hb']
  · field_simp
    linear_combination ((D:ℚ)*a)^2 * hn'

end Dn.Growing
end

/-! Source module Dn.AffineEndStatement -/
section
namespace Dn.Growing

def AffineEnd (n a : ℤ) (m : ℕ) : Prop :=
  ∀ α β : ℚ, 0 < α → β^2=(a:ℚ)^2+n → n*α^2+4*α*β+4=0 →
    ∃ B : ℤ, ∀ {b c r s t d x y z w w' e f i j J : ℤ},
      B < b → b < c → 0 ≤ s → s^2=a*c+n → t^2=b*c+n → r^2=a*b+n →
      (s:ℚ)=α*r^2+β → (a:ℚ)*t=r*(s-α*n/2) →
      w^2=c*f+n^(2*m+1) → w'^2=c*e+n^(2*m+1) →
      EvenReduction n a c s d x z w f i m → EvenReduction n b c t d y z w' e j m →
      w=w'+J*c → e=(n^m)^2*a → (J=0 ∨ J^2=(n^m)^2) → False

end Dn.Growing
end

/-! Source module Dn.CentralFinish -/
section
/-! Uniformity of the affine exclusion over the bounded integral
coefficients of the central equation. -/
namespace Dn.Growing
open Filter
set_option maxHeartbeats 1300000
variable {n a : ℤ}

private def CentralLimit (n a : ℤ) (m : ℕ) (D U V b : ℤ) : Prop :=
  ∀ {c r s t d x y z w w' e f i j J : ℤ}, D ≠ 0 → U ≠ 0 →
    b < c → 0 ≤ r → 0 ≤ s → 0 ≤ t →
    s^2=a*c+n → t^2=b*c+n → r^2=a*b+n → D*s=U*b+V →
    w^2=c*f+n^(2*m+1) → w'^2=c*e+n^(2*m+1) →
    EvenReduction n a c s d x z w f i m → EvenReduction n b c t d y z w' e j m →
    w=w'+J*c → e=(n^m)^2*a → (J=0 ∨ J^2=(n^m)^2) → False

private theorem fixed_limit (hn : ¬Square n) (ha : 0 < a) {m : ℕ}
    (h : AffineEnd n a m) (D U V : ℤ) :
    ∀ᶠ b : ℤ in atTop, CentralLimit n a m D U V b := by
  by_cases hD : D=0
  · exact Eventually.of_forall (fun _ => by unfold CentralLimit; intros; contradiction)
  by_cases hU : U=0
  · exact Eventually.of_forall (fun _ => by unfold CentralLimit; intros; contradiction)
  let α := (U:ℚ)/(D*a)
  let β := ((V:ℚ)*a-U*n)/(D*a)
  obtain ⟨B,hB⟩ := fixed_affine (nonsquare_ne_zero hn) ha hD hU V
  by_cases hp : 0 < α ∧ β^2=(a:ℚ)^2+n ∧ n*α^2+4*α*β+4=0
  · obtain ⟨B',hB'⟩ := h α β hp.1 hp.2.1 hp.2.2
    filter_upwards [eventually_gt_atTop B,eventually_gt_atTop B'] with b hb hb'
    intro c r s t d x y z w w' e f i j J _ _ hbc hr0 hs0 ht0 hs ht hr he
      hw hw' hi hj hW he' hJ
    obtain ⟨_,hs',ht',_⟩ := hB hb hbc hr0 hs0 ht0 hr hs ht he
    exact hB' hb' hbc hs0 hs ht hr hs' ht' hw hw' hi hj hW he' hJ
  · filter_upwards [eventually_gt_atTop B] with b hb
    intro c r s t d x y z w w' e f i j J _ _ hbc hr0 hs0 ht0 hs ht hr he
    obtain ⟨hα,_,_,hβ,h₀⟩ := hB hb hbc hr0 hs0 ht0 hr hs ht he
    exact False.elim (hp ⟨hα,hβ,h₀⟩)

private theorem uniform_limit (hn : ¬Square n) (ha : 0 < a) {m : ℕ}
    (h : AffineEnd n a m) (H : ℤ) :
    ∃ B : ℤ, ∀ b : ℤ, B < b → ∀ D : ℤ, |D| ≤ H → ∀ U : ℤ, |U| ≤ H →
      ∀ V : ℤ, |V| ≤ H → CentralLimit n a m D U V b := by
  have hh : ∀ᶠ b : ℤ in atTop, ∀ D : ℤ, |D| ≤ H → ∀ U : ℤ, |U| ≤ H →
      ∀ V : ℤ, |V| ≤ H → CentralLimit n a m D U V b := by
    apply Central.eventually_abs H; intro D
    apply Central.eventually_abs H; intro U
    apply Central.eventually_abs H; intro V
    exact fixed_limit hn ha h D U V
  obtain ⟨B,hB⟩ := eventually_atTop.mp hh
  exact ⟨B,fun b hb => hB b hb.le⟩

private lemma smaller_cut {p c s d x z T T' w e i : ℤ} {m : ℕ}
    (ht : T' ≤ T) (h : ReducedSeed n p c s d x z T w e i m) :
    ReducedSeed n p c s d x z T' w e i m :=
  ⟨h.pos,(mul_le_mul_of_nonneg_right ht h.pos.le).trans_lt h.small,h.low,h.sq,
    h.first,h.second,h.shape⟩

theorem central_of_end (hn : ¬Square n) (ha : 0 < a) (M : ℕ)
    (h : AffineEnd n a (M+2)) :
    ∃ T B : ℤ, 8 ≤ T ∧ ∀ {b c d s t r x y z w f i w' e j J : ℤ},
      B < b → a < b → b < c → c < d → 0 ≤ s → 0 ≤ t → 0 ≤ r →
      s^2=a*c+n → t^2=b*c+n → r^2=a*b+n → c ≠ a+b+2*r →
      FixedSeed n a c s d x z w f i M →
      ReducedSeed n b c t d y z T w' e j (M+2) →
      EvenReduction n b c t d y z w' e j (M+2) →
      |J| ≤ translateBound n M → w=w'+J*c → c ∣ n^(M+2)*(n*J+i-j) →
      x^2=a*d+n → y^2=b*d+n → z^2=c*d+n → c^11 < d^3 → False := by
  obtain ⟨T,B,H,hT,hB⟩ := central_affine hn ha M
  obtain ⟨T',B',_,hB'⟩ := middle_even hn ha M
  obtain ⟨C,hC⟩ := uniform_limit hn ha h H
  refine ⟨max T T',max (max B B') C,hT.trans (le_max_left _ _),?_⟩
  intro b c d s t r x y z w f i w' e j J hb hab hbc hcd hs0 ht0 hr0 hs ht hr hi
    hf he hj hJ hw hm hx hy hz hu
  simp only [max_lt_iff] at hb
  obtain ⟨D,U,V,hD,hU,hd',hu',hv',hlin⟩ :=
    hB hb.1.1 hab hbc hcd hs0 ht0 hr0 hs ht hr hi hf
      (smaller_cut (le_max_left _ _) he) hj hJ hw hm hx hy hz hu
  obtain ⟨heq,hJ'⟩ := hB' hb.1.2 hab hbc hcd hs0 ht0 hr0 hs ht hr hi hf
    (smaller_cut (le_max_right _ _) he) hj hJ hw hm
  exact hC b hb.2 D hd' U hu' V hv' hD hU hbc hr0 hs0 ht0 hs ht hr hlin hf.sq he.sq
    hf.shape hj hw heq hJ'

end Dn.Growing
end

/-! Source module Dn.MiddleOddAlgebra -/
section
/-! The two coefficients of the mixed-index congruence cannot both vanish.
The borderline positive even index 3 and odd index 3 would give n=4a². -/

namespace Dn.Growing.MiddleOdd
set_option maxHeartbeats 150000
variable {n a b c r s t h A D R J L j V B : ℤ}

private lemma index_small {S : ℤ} (hn : n ≠ 0) (hh : |n| < |h|)
    (hA : A ≠ 0) (hD : D^2=A^2) (hj : 0 ≤ j)
    (he : 2*A*h*S=(2*j+1)*n*D) : S ≠ 0 ∧ 2*|S| < 2*j+1 := by
  have hd : |D|=|A| := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hD with ht|ht
    · rw [ht]
    · rw [ht,abs_neg]
  have ht := congrArg (fun z : ℤ => |z|) he
  dsimp only at ht
  simp only [abs_mul,hd,abs_of_pos (show 0<2*j+1 by omega),
    abs_of_pos (show (0:ℤ)<2 by decide)] at ht
  have h0 : 2*|h| * |S| = (2*j+1)*|n| := by
    apply mul_right_cancel₀ (abs_pos.mpr hA).ne'
    linarith only [ht]
  have h1 := abs_pos.mpr hn
  have hs : S ≠ 0 := by
    intro hz
    rw [hz,abs_zero,mul_zero] at h0
    exact (mul_pos (show 0<2*j+1 by omega) h1).ne h0
  refine ⟨hs,?_⟩
  apply lt_of_mul_lt_mul_right _ h1.le
  linarith only [h0,mul_lt_mul_of_pos_right hh (abs_pos.mpr hs)]

theorem nonzero_coeff (hn : ¬Square n) (hh : |n| < |h|)
    (hA : A ≠ 0) (hD : D^2=A^2) (hj : 0 ≤ j)
    (hL : |L| ≤ 2*j+1) (hs : J*(2*A*h+J*n)=0)
    (hB : B=2*L*A*h+(2*L+1)*n*J-(2*j+1)*n*D)
    (he : B-2*h*(2*A*j*(j+1))=0) :
    2*a*h*n*(2*A*L*(L+1)*a)+B*(n*(n-a^2)-h^2) ≠ 0 := by
  have hn0 := nonsquare_ne_zero hn
  have hh0 := abs_pos.mp ((abs_pos.mpr hn0).trans hh)
  have hl := abs_le.mp hL
  rcases mul_eq_zero.mp hs with hj0|hj0
  · rw [hj0] at hB
    have eq1 : 2*A*h*(L-2*j*(j+1))=(2*j+1)*n*D := by linarith only [hB,he]
    obtain ⟨h0,h1⟩ := index_small hn0 hh hA hD hj eq1
    have h2 := abs_lt.mp (show |L-2*j*(j+1)| < j+1 by omega)
    have hj1 : j=1 := by
      have hh' := abs_pos.mpr h0
      by_contra h
      have ht : 2 ≤ j := by omega
      nlinarith only [h2.1,hl.2,ht,mul_nonneg (sub_nonneg.mpr ht) hj]
    subst j
    have hL3 : L=3 := by omega
    subst L
    have hs2 : 4*h^2=9*n^2 := by
      have hsq := congrArg (fun v : ℤ => v^2) eq1
      dsimp only at hsq
      apply mul_left_cancel₀ (pow_ne_zero 2 hA)
      linear_combination hsq + 9*n^2*hD
    intro hz
    have h4 : 10*A*h*n*(4*a^2-n)=0 := by
      linear_combination hz - (n*(n-a^2)-h^2)*he + 2*A*h*hs2
    have hh4 := (mul_eq_zero.mp h4).resolve_left (by positivity)
    exact hn ⟨2*a,by linarith only [hh4]⟩
  · have eq1 : 2*A*h*(-L-1-2*j*(j+1))=(2*j+1)*n*D := by
      linear_combination he - hB - (2*L+1)*hj0
    obtain ⟨h0,h1⟩ := index_small hn0 hh hA hD hj eq1
    have h2 := abs_lt.mp (show |-L-1-2*j*(j+1)| < j+1 by omega)
    have hj1 : 1 ≤ j := by have := abs_pos.mpr h0; omega
    nlinarith only [h2.1,hl.1,hj1,mul_nonneg (sub_nonneg.mpr hj1) hj]

/-- At fixed h a nonzero coefficient of b in a congruence modulo c
forces a bounded denominator for t modulo c. -/
theorem mod_obstruction (hn : ¬Square n) (ha : 0 < a) (hh : h ≠ 0)
    (hr : r^2=a*b+n) (hs : s^2=a*c+n) (ht : t^2=b*c+n)
    (hm : r*s-a*t=h) {X Z : ℤ} (hX : X ≠ 0)
    (hdiv : c ∣ X*b+Z) :
    c ≤ |(2*a*h*X)^2*n-(X*(n*(n-a^2)-h^2)-n*a*Z)^2| := by
  obtain ⟨q,hq⟩ := hdiv
  by_contra! hbig
  apply Descent.polynomial_obstruction hn (by positivity : 2*a*h*X ≠ 0)
    (q:=n*a*(X+q)) (by rw [mul_comm c]; exact ht : t^2=c*b+n) _ hbig
  linear_combination X*middle_identity hr hs ht hm+n*a*hq

end Dn.Growing.MiddleOdd
end

/-! Source module Dn.MiddleOddLinear -/
section
namespace Dn.Growing.MiddleOdd
set_option maxHeartbeats 600000
variable {n a b c r s t h A D R J L j V B : ℤ}

private lemma div_bound {q : ℤ} (_hc : 0 < c) (hd : c ∣ q) (hq : q ≠ 0) : c ≤ |q| :=
  Int.le_of_dvd (abs_pos.mpr hq) ((dvd_abs _ _).mpr hd)

theorem mixed_bound (hn : ¬Square n) (ha : 0 < a) (hh : |n| < |h|)
    (hR : R ≠ 0) (hA : A ≠ 0) (hD : D^2=A^2) (hj : 0 ≤ j)
    (hL : |L| ≤ 2*j+1) (hsj : J*(2*A*h+J*n)=0)
    (hB : B=2*L*A*h+(2*L+1)*n*J-(2*j+1)*n*D) :
    ∃ B₀ : ℤ, ∀ {b c r s t : ℤ}, 0<c → r^2=a*b+n → s^2=a*c+n → t^2=b*c+n →
      r*s-a*t=h → c ∣ R*((2*A*L*(L+1)*a-2*A*j*(j+1)*b)*t+B) → c ≤ B₀ := by
  let P := 2*A*j*(j+1)
  let Q := 2*A*L*(L+1)*a
  let X := R*a*n*(B-2*h*P)
  let Z := R*(2*a*h*n*Q+B*(n*(n-a^2)-h^2))
  refine ⟨max |Z| |(2*a*h*X)^2*n-(X*(n*(n-a^2)-h^2)-n*a*Z)^2|,?_⟩
  intro b c r s t hc hr hs ht hm hdiv
  obtain ⟨q,hq⟩ := hdiv
  change R*((Q-P*b)*t+B)=c*q at hq
  have hd : c ∣ X*b+Z := by
    refine ⟨2*a*h*t*q-R*(2*a*h*(Q-P*b)*b+B*n*a),?_⟩
    change R*a*n*(B-2*h*P)*b+R*(2*a*h*n*Q+B*(n*(n-a^2)-h^2))=_
    linear_combination 2*a*h*t*hq - R*(2*a*h*(Q-P*b))*ht - R*B*middle_identity hr hs ht hm
  by_cases h0 : B-2*h*P=0
  · have hx : X=0 := by unfold X; rw [h0,mul_zero]
    rw [hx,zero_mul,zero_add] at hd
    exact le_max_of_le_left (div_bound hc hd (mul_ne_zero hR
      (nonzero_coeff hn hh hA hD hj hL hsj hB h0)))
  · have hn0 := nonsquare_ne_zero hn
    have hh0 := abs_pos.mp ((abs_pos.mpr hn0).trans hh)
    exact le_max_of_le_right (mod_obstruction hn ha hh0 hr hs ht hm
      (show X ≠ 0 by unfold X; positivity) hd)

theorem collect (K : ℤ) {P : ℤ → ℤ → Prop}
    (h : ∀ i, ∃ B, ∀ c, B<c → P i c) :
    ∃ B, ∀ c, B<c → ∀ i, |i|≤K → P i c := by
  choose f hf using h
  obtain ⟨B,hB⟩ := ((Set.finite_Icc (-K) K).image f).bddAbove
  exact ⟨B,fun c hc i hu => hf i c ((hB ⟨i,abs_le.mp hu,rfl⟩).trans_lt hc)⟩

private lemma first_coeff (hh : |n| < |h|) (hA : A ≠ 0) :
    h*A^2+A*J*n=0 → h*J^2+A*J*n≠0 := by
  intro h1 h2
  have hh0 := abs_pos.mp ((abs_nonneg n).trans_lt hh)
  have he : A^2=J^2 := by apply mul_left_cancel₀ hh0; linarith only [h1,h2]
  have hl : h*A+J*n=0 := by apply mul_left_cancel₀ hA; linarith only [h1]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hj|hj
  · rw [← hj] at hl
    have hu : h= -n := by apply mul_right_cancel₀ hA; linarith only [hl]
    rw [hu,abs_neg] at hh
    exact lt_irrefl _ hh
  · have hu : h=n := by
      apply mul_right_cancel₀ hA
      linear_combination hl - n*hj
    rw [hu] at hh
    exact lt_irrefl _ hh

theorem form_large (hn : ¬Square n) (ha : 0 < a) (hh : |n| < |h|)
    (hA : A ≠ 0) (J K : ℤ) :
    ∃ B, ∀ c, B<c → ∀ V, |V|≤K → ∀ {b r s t : ℤ}, 0<c →
      r^2=a*b+n → s^2=a*c+n → t^2=b*c+n → r*s-a*t=h → A*r+J*s=V → False := by
  apply collect
  intro v
  let X := a*(h*A^2+A*J*n)
  let Y := a*(h*J^2+A*J*n)
  let Z := n*h*(A^2+J^2)+2*A*J*h^2+A*J*(n*(n-a^2)-h^2)-h*v^2
  refine ⟨max |Z| |(2*a*h*X)^2*n-(X*(n*(n-a^2)-h^2)-n*a*Z)^2|,?_⟩
  intro c hc b r s t hc0 hr hs ht hm hv
  have he : X*b+Y*c+Z=0 := by
    unfold X Y Z
    linear_combination -h*A^2*hr - h*J^2*hs - 2*A*J*h*hm -
      A*J*middle_identity hr hs ht hm + h*(A*r+J*s+v)*hv
  by_cases hx : X=0
  · have hh1 := (mul_eq_zero.mp hx).resolve_left ha.ne'
    have hy : Y ≠ 0 := mul_ne_zero ha.ne' (first_coeff hh hA hh1)
    rw [hx,zero_mul,zero_add] at he
    have ht' := le_mul_of_one_le_left hc0.le (Int.one_le_abs hy)
    rw [←abs_of_pos hc0,←abs_mul,eq_neg_of_add_eq_zero_left he,abs_neg] at ht'
    exact ((le_max_left _ _).trans_lt hc).not_le ((le_abs_self c).trans ht')
  · have hh0 := abs_pos.mp ((abs_nonneg n).trans_lt hh)
    exact ((le_max_right _ _).trans_lt hc).not_le
      (mod_obstruction hn ha hh0 hr hs ht hm hx ⟨-Y,by linarith only [he]⟩)

theorem form_eq (hn : ¬Square n) (ha : 0 < a) (hh : |n| < |h|)
    (hA : A ≠ 0) (J : ℤ) :
    ∃ B, ∀ c, B<c → ∀ {b r s t u : ℤ}, 0<c →
      r^2=a*b+n → s^2=a*c+n → t^2=b*c+n → r*s-a*t=h →
      (A*r+J*s)^2-u^2=J*(2*A*h+J*n) →
      J*(2*A*h+J*n)=0 ∧ (u=A*r+J*s ∨ u= -(A*r+J*s)) := by
  let F := J*(2*A*h+J*n)
  obtain ⟨B,hB⟩ := form_large hn ha hh hA J |F|
  refine ⟨B,?_⟩
  intro c hc b r s t u hc0 hr hs ht hm he
  let V := A*r+J*s
  have h0 : F=0 := by
    by_contra hf
    have hid : F=(V+u)*(V-u) := by rw [←sq_sub_sq]; exact he.symm
    have h1 : |V+u| ≤ |F| :=
      Int.le_of_dvd (abs_pos.mpr hf) ((dvd_abs _ _).mpr ((abs_dvd _ _).mpr ⟨_,hid⟩))
    have h2 : |V-u| ≤ |F| :=
      Int.le_of_dvd (abs_pos.mpr hf) ((dvd_abs _ _).mpr ((abs_dvd _ _).mpr
        ⟨V+u,by rw [mul_comm];exact hid⟩))
    have hv : |V| ≤ |F| := by
      rw [abs_le] at h1 h2 ⊢
      omega
    exact hB c hc V hv hc0 hr hs ht hm rfl
  change _=F at he
  rw [h0] at he
  exact ⟨h0,sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp he).symm⟩

end Dn.Growing.MiddleOdd
end

/-! Source module Dn.MiddleOddCore -/
section
/-! Uniformity over bounded signs, indices, middle defects and integer
translations, for the case of an odd reduction at the middle entry. -/

namespace Dn.Growing.MiddleOdd
set_option maxHeartbeats 1300000
variable {n a b c r s t h A D R J L j V B : ℤ}

private theorem signed (hn : ¬Square n) (ha : 0 < a) (hh : |n| < |h|)
    (hR : R ≠ 0) (hA : A ≠ 0) (hD : D^2=A^2) (hj : 0 ≤ j)
    (hL : |L| ≤ 2*j+1) (hsj : J*(2*A*h+J*n)=0) :
    ∃ B₀ : ℤ, ∀ {b c r s t : ℤ}, 0<c → r^2=a*b+n → s^2=a*c+n → t^2=b*c+n →
      r*s-a*t=h →
      c ∣ R*(n*J+2*(L^2*a*(A*t+J*c)+L*s*(A*r+J*s))-
        (2*j*(j+1)*b*(A*t)+(2*j+1)*D*n)) → c ≤ B₀ := by
  let B := 2*L*A*h+(2*L+1)*n*J-(2*j+1)*n*D
  obtain ⟨B₀,hb⟩ := mixed_bound hn ha hh hR hA hD hj hL hsj (B:=B) rfl
  refine ⟨B₀,?_⟩
  intro b c r s t hc hr hs ht hm hdiv
  obtain ⟨q,hq⟩ := hdiv
  apply hb hc hr hs ht hm
  refine ⟨q-2*R*L*(L+1)*a*J,?_⟩
  unfold B
  linear_combination hq - 2*R*L*A*hm - 2*R*L*J*hs

theorem core (hn : ¬Square n) (ha : 0<a) (hR : R ≠ 0) (H T I : ℤ) :
    ∃ B, ∀ c, B<c →
      ∀ h, |h| ≤ H → ∀ A, |A| ≤ |R| → ∀ D, |D| ≤ |R| →
      ∀ J, |J| ≤ T → ∀ k, |k| ≤ I → ∀ j, |j| ≤ I →
      ∀ {b r s t u : ℤ}, 0<c → |n| < |h| → A ≠ 0 → D^2=A^2 →
      0 ≤ j → |k| ≤ 2*j+1 →
      r^2=a*b+n → s^2=a*c+n → t^2=b*c+n → r*s-a*t=h →
      (A*r+J*s)^2-u^2=J*(2*A*h+J*n) →
      c ∣ R*(n*J+2*(k^2*a*(A*t+J*c)+k*s*u)-
        (2*j*(j+1)*b*(A*t)+(2*j+1)*D*n)) → False := by
  apply collect
  intro h
  apply collect
  intro A
  apply collect
  intro D
  apply collect
  intro J
  apply collect
  intro k
  apply collect
  intro j
  by_cases valid : |n| < |h| ∧ A ≠ 0 ∧ D^2=A^2 ∧ 0 ≤ j ∧ |k| ≤ 2*j+1
  case neg =>
    refine ⟨0,?_⟩
    intro c _ b r s t u _ hh hA hD hj hk
    exact fun _ _ _ _ _ _ => valid ⟨hh,hA,hD,hj,hk⟩
  obtain ⟨hh,hA,hD,hj,hk⟩ := valid
  obtain ⟨B₀,hB⟩ := form_eq hn ha hh hA J
  by_cases hsj : J*(2*A*h+J*n)=0
  case neg =>
    refine ⟨B₀,?_⟩
    intro c hc b r s t u hc0 _ _ _ _ _ hr hs ht hm he _
    exact hsj (hB c hc hc0 hr hs ht hm he).1
  obtain ⟨B₁,h1⟩ := signed hn ha hh hR hA hD hj hk hsj
  obtain ⟨B₂,h2⟩ := signed hn ha hh hR hA hD hj
    (show |-k| ≤ 2*j+1 by rwa [abs_neg]) hsj
  refine ⟨max B₀ (max B₁ B₂),?_⟩
  intro c hc b r s t u hc0 _ _ _ _ _ hr hs ht hm he hd
  simp only [max_lt_iff] at hc
  rcases (hB c hc.1 hc0 hr hs ht hm he).2 with hp|hm'
  · rw [hp] at hd
    exact hc.2.1.not_le (h1 hc0 hr hs ht hm hd)
  · rw [hm'] at hd
    apply hc.2.2.not_le
    apply h2 hc0 hr hs ht hm
    simpa only [neg_sq,neg_mul,mul_neg] using hd

end Dn.Growing.MiddleOdd
end

/-! Source module Dn.Unbalanced -/
section
/-! The mixed-index obstruction in §5. Multiplying the congruence by s
gives both integer equalities at once. The estimate below avoids a
subsequence comparison between q and s. -/
namespace Dn.Unbalanced
set_option maxHeartbeats 1500000
variable {n p q s c m K A B C F G H I J D : ℤ}

private theorem force_comparable (hk : 0 < K) (hp : 8*K^3 < p) (hq : 8*K^3 < q)
    (hs : 4*K*p < s) (hm : |m| *p^2*q ≤ K*s^2)
    (hb : s ≤ K*(p+q+|m|)) (hu : s ≤ 2*K*(p^2+p*q)) : s ≤ 4*K*q := by
  have hp0 : 0 < p := lt_trans (by positivity) hp
  have hq0 : 0 < q := lt_trans (by positivity) hq
  have hs0 : 0 < s := lt_trans (by positivity) hs
  by_contra! h
  have hsmall : s ≤ 2*K*|m| := by linarith only [h,hs,hb]
  have haux : p^2*q ≤ 2*K^2*s := by
    apply le_of_mul_le_mul_left _ hs0
    linarith only [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ p^2*q by positivity),
      mul_le_mul_of_nonneg_left hm hk.le]
  linarith only [haux,mul_le_mul_of_nonneg_left hu (sq_nonneg K),
    mul_lt_mul_of_pos_right hp (mul_pos hp0 hq0),mul_lt_mul_of_pos_right hq (sq_pos_of_pos hp0)]

private theorem force_bound (hk : 0 < K) (hp : 0 < p) (_hq : 0 < q) (hs : 0 < s)
    (hm0 : m ≠ 0) (hm : |m| *p^2*q ≤ K*s^2) (hb : s ≤ 4*K*q)
    (hu : |D| *s ≤ K*(p^2+p*|m|+1)) : |D| ≤ K*(8*K^2+1) := by
  have haux : |m| *p^2 ≤ 4*K^2*s := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ |m| *p^2 by positivity),
      mul_le_mul_of_nonneg_left hm hk.le]
  have h1 := le_mul_of_one_le_left (sq_nonneg p) (Int.one_le_abs hm0)
  have h2 := mul_le_mul_of_nonneg_left (show p ≤ p^2 by nlinarith only [hp]) (abs_nonneg m)
  apply le_of_mul_le_mul_right _ hs
  have htot : p^2+p*|m|+1 ≤ (8*K^2+1)*s := by linarith only [haux,h1,h2,hs]
  linarith only [hu,mul_le_mul_of_nonneg_left htot hk.le]

private lemma abs_lin {x y z a b d : ℤ} (ha : |x| ≤ K) (hb : |y| ≤ K)
    (hd : |z| ≤ K) : |x*a+y*b+z*d| ≤ K*(|a|+|b|+|d|) := by
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,mul_add,mul_add]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _))) (mul_le_mul_of_nonneg_right hd (abs_nonneg _))

private lemma abs_le_of_eq {x y z : ℤ} (hx : x ≠ 0) (h : x*y=z) : |y| ≤ |z| := by
  rw [← h,abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hx)

private theorem eliminate (hn : ¬Square n) (hk : 0 < K) (hp : 8*K^3 < p) (hq : 8*K^3 < q)
    (hs : 4*K*p < s) (hm : |m| *p^2*q ≤ K*s^2) (hm0 : m ≠ 0) (hsq : s^2=p*c+n)
    (hB : B ≠ 0) (hF : F ≠ 0) (hI : I ≠ 0) (hI' : |I| < p)
    (hA : |A| ≤ K) (hb : |B| ≤ K) (hC : |C| ≤ K)
    (hG : |G| ≤ K) (hH : |H| ≤ K) (hi : |I| ≤ K)
    (h1 : |B*G-H*A| ≤ K) (h2 : |H*C| ≤ K) (h3 : |B*I| ≤ K) (h4 : |B*I| < p)
    (h5 : (K*(8*K^2+1))^2*|n|+(B*I)^2 < p)
    (hlin : A*p+B*q+C*m+F*s=0) (hquad : J*s=G*p^2+H*(p*q)+I) : False := by
  have hp0 : 0 < p := lt_trans (by positivity) hp
  have hq0 : 0 < q := lt_trans (by positivity) hq
  have hs0 : 0 < s := lt_trans (by positivity) hs
  have hJ : J ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hquad
    have hd : p ∣ I := ⟨-(G*p+H*q),by linear_combination -hquad⟩
    exact hI'.not_le (Int.le_of_dvd (abs_pos.mpr hI) ((dvd_abs _ _).mpr hd))
  have hlin' : s ≤ K*(p+q+|m|) := by
    have h := abs_le_of_eq (y:=s) hF (show F*s= -(A*p+B*q+C*m) by linarith only [hlin])
    rw [abs_neg,abs_of_pos hs0] at h
    apply h.trans
    simpa only [abs_of_pos hp0,abs_of_pos hq0] using abs_lin (a:=p) (b:=q) (d:=m) hA hb hC
  have hquad' : s ≤ K*(p^2+p*q) + K := by
    have h := abs_le_of_eq hJ hquad
    rw [abs_of_pos hs0] at h
    apply h.trans
    have hi' := abs_lin (a:=p^2) (b:=p*q) (d:=1) hG hH hi
    rw [abs_pow,sq_abs,abs_of_pos (mul_pos hp0 hq0),abs_one,mul_one,mul_add K _ 1,mul_one] at hi'
    exact hi'
  have hu : s ≤ 2*K*(p^2+p*q) := by
    have h1' : 1 ≤ p^2+p*q := by nlinarith only [hp0,mul_pos hp0 hq0]
    linarith only [hquad',mul_le_mul_of_nonneg_left h1' hk.le]
  have hcomp := force_comparable hk hp hq hs hm hlin' hu
  let D := B*J+H*F*p
  have he : D*s = (B*G-H*A)*p^2+(- (H*C))*(p*m)+B*I := by
    unfold D
    linear_combination B*hquad+H*p*hlin
  have hd : D ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at he
    have hd' : p ∣ B*I := ⟨-((B*G-H*A)*p-H*C*m),by linear_combination -he⟩
    exact h4.not_le (Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hB hI)) ((dvd_abs _ _).mpr hd'))
  have hd' : |D| *s ≤ K*(p^2+p*|m|+1) := by
    rw [← abs_of_pos hs0,← abs_mul,he]
    have hv := abs_lin (a:=p^2) (b:=p*m) (d:=1) h1
      (show |-(H*C)| ≤ K by rw [abs_neg]; exact h2) h3
    rw [abs_pow,sq_abs,abs_mul p m,abs_of_pos hp0,abs_one,mul_one] at hv
    exact hv
  have hbd := force_bound hk hp0 hq0 hs0 hm0 hm hcomp hd'
  apply Descent.polynomial_obstruction (D:=D) (t:=B*I) (q:=(B*G-H*A)*p-H*C*m) hn hd hsq
    (by linear_combination he)
  apply lt_of_le_of_lt (abs_sub _ _)
  rw [abs_mul,abs_pow,abs_pow,sq_abs,sq_abs]
  have he2 := pow_le_pow_left₀ (abs_nonneg _) hbd 2
  rw [sq_abs] at he2
  linarith only [h5,mul_le_mul_of_nonneg_right he2 (abs_nonneg n)]

private lemma force_small (hk : 0 < K) (hp : 2*(4*K)^2*K < p)
    (hq : 2*(4*K)^2*K < q) (hc : 0 < c) (hprod : p*q ≤ K*c)
    (hs : 0 ≤ s) (hlo : p*c ≤ 2*s^2) (hhi : s^2 ≤ 2*p*c) (hm : |m| * (p*q) ≤ K*c) :
    4*K*p < s ∧ 4*K*s < c ∧ 4*K*p < c ∧ 4*K*q < c ∧ 4*K*|m| < c := by
  have hp0 : 0 < p := lt_trans (by positivity) hp
  have hq0 : 0 < q := lt_trans (by positivity) hq
  have aux : 4*K ≤ 2*(4*K)^2 := by nlinarith only [hk]
  have hpc : 2*(4*K)^2*p < c := by
    apply lt_of_mul_lt_mul_left _ hk.le
    linarith only [mul_lt_mul_of_pos_left hq hp0,hprod]
  have hqc : 4*K*q < c := by
    apply lt_of_mul_lt_mul_left _ hk.le
    linarith only [mul_lt_mul_of_pos_right hp hq0,hprod,
      mul_le_mul_of_nonneg_right aux (mul_pos hk hq0).le]
  refine ⟨?_,?_,lt_of_le_of_lt (mul_le_mul_of_nonneg_right aux hp0.le) hpc,hqc,?_⟩
  · by_contra! h
    linarith only [pow_le_pow_left₀ hs h 2,mul_lt_mul_of_pos_left hpc hp0,hlo]
  · by_contra! h
    linarith only [pow_le_pow_left₀ hc.le h 2,mul_lt_mul_of_pos_right hpc hc,
      mul_le_mul_of_nonneg_left hhi (sq_nonneg (4*K))]
  · have hq1 := le_mul_of_one_le_right hp0.le (show 1 ≤ q by omega)
    by_contra! h
    have hh : 4*K*K < p := (mul_le_mul_of_nonneg_right aux hk.le).trans_lt hp
    linarith only [mul_le_mul_of_nonneg_right hm hk.le,mul_le_mul_of_nonneg_right h (mul_pos hp0 hq0).le,
      mul_lt_mul_of_pos_left (hh.trans_le hq1) hc]

def budget (n A B C F G H I : ℤ) := 1+18*n^2+|A|+|B|+|C|+|F|+|G|+|H|+|I|+
  |B*G-H*A|+|H*C|+|B*I|
def threshold (n A B C F G H I : ℤ) :=
  let K := budget n A B C F G H I
  max (max (8*K^3) (2*(4*K)^2*K))
    (max (4*|n|) (max K ((K*(8*K^2+1))^2*|n|+(B*I)^2+I^2)))

theorem impossible (hn : ¬Square n) (hB : B ≠ 0) (hF : F ≠ 0) (hI : I ≠ 0)
    (hp : threshold n A B C F G H I < p) (hq : threshold n A B C F G H I < q)
    (hpc : p<c) (hs : 0 ≤ s) (hsq : s^2=p*c+n) (hm0 : m ≠ 0)
    (hprod : p*q ≤ 9*n^2*c) (hm : |m| * (p*q) ≤ 9*n^2*c)
    (he : (J*s-(G*p^2+H*(p*q)+I))*c = A*p+B*q+C*m+F*s) : False := by
  let K := budget n A B C F G H I
  have hk : 0 < K ∧ 18*n^2 ≤ K ∧ |A| ≤ K ∧ |B| ≤ K ∧ |C| ≤ K ∧ |F| ≤ K ∧ |G| ≤ K ∧
      |H| ≤ K ∧ |I| ≤ K ∧ |B*G-H*A| ≤ K ∧ |H*C| ≤ K ∧ |B*I| ≤ K := by
    unfold K budget
    have := sq_nonneg n
    have := abs_nonneg A; have := abs_nonneg B; have := abs_nonneg C; have := abs_nonneg F
    have := abs_nonneg G; have := abs_nonneg H; have := abs_nonneg I
    have := abs_nonneg (B*G-H*A); have := abs_nonneg (H*C); have := abs_nonneg (B*I)
    omega
  obtain ⟨hk0,hk,hA,hb,hC,hf,hG,hH,hi,h1,h2,h3⟩ := hk
  simp only [threshold,max_lt_iff] at hp hq
  obtain ⟨⟨hp',hP⟩,hpn,hpk,h5⟩ := hp
  obtain ⟨⟨hq',hQ⟩,hqn,-⟩ := hq
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by have := abs_nonneg n; omega
  have hc : 0 < c := by omega
  have hc' := le_mul_of_one_le_left hc.le (show 1 ≤ p by omega)
  have hlo : p*c ≤ 2*s^2 := by linarith only [hsq,hpn,hpc,hc',neg_le_abs n,hc]
  have hhi : s^2 ≤ 2*p*c := by linarith only [hsq,hpn,hpc,hc',le_abs_self n,hc]
  have hkg : 9*n^2*c ≤ K*c := mul_le_mul_of_nonneg_right (by omega) hc.le
  obtain ⟨hps,hsc,hpc',hqc,hmc⟩ := force_small hk0 hP hQ hc (hprod.trans hkg) hs hlo hhi (hm.trans hkg)
  have hlin : A*p+B*q+C*m+F*s = 0 := by
    have ht : |A*p+B*q+C*m+F*s| < c := by
      have h := abs_lin (a:=p) (b:=q) (d:=m) hA hb hC
      rw [abs_of_pos hp0,abs_of_pos hq0] at h
      have h' := abs_add_le (A*p+B*q+C*m) (F*s)
      rw [abs_mul F,abs_of_nonneg hs] at h'
      linarith only [h,h',mul_le_mul_of_nonneg_right hf hs,hsc,hpc',hqc,hmc]
    apply Classical.byContradiction
    intro hne
    exact ht.not_le (Int.le_of_dvd (abs_pos.mpr hne)
      ((dvd_abs _ _).mpr (show c ∣ _ from ⟨_,he.symm.trans (mul_comm _ _)⟩)))
  rw [hlin] at he
  have hquad := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hc.ne')
  have hm' : |m| *p^2*q ≤ K*s^2 := by
    linarith only [mul_le_mul_of_nonneg_left hm hp0.le,
      mul_le_mul_of_nonneg_left hlo (sq_nonneg n),mul_le_mul_of_nonneg_right hk (sq_nonneg s)]
  exact eliminate hn hk0 hp' hq' hps hm' hm0 hsq hB hF hI (hi.trans_lt hpk)
    hA hb hC hG hH hi h1 h2 h3 (h3.trans_lt hpk) (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg I)) h5) hlin hquad

theorem fixed (hn : ¬Square n) (hF : F ≠ 0) (hI : I ≠ 0)
    (hp : threshold n A B C F G H I < p) (hq : 0 < q) (hqp : q < p)
    (hbig : threshold n A B C F G H I *p < c)
    (hpc : p<c) (hs : 0 ≤ s) (hsq : s^2=p*c+n) 
    (hm : |m| * (p*q) ≤ 9*n^2*c)
    (he : (J*s-(G*p^2+H*(p*q)+I))*c = A*p+B*q+C*m+F*s) : False := by
  let K := budget n A B C F G H I
  have hk : 0 < K ∧ 18*n^2 ≤ K ∧ |A| ≤ K ∧ |B| ≤ K ∧ |C| ≤ K ∧ |F| ≤ K ∧ |G| ≤ K ∧
      |H| ≤ K ∧ |I| ≤ K ∧ |B*G-H*A| ≤ K ∧ |H*C| ≤ K ∧ |B*I| ≤ K := by
    unfold K budget
    have := sq_nonneg n
    have := abs_nonneg A; have := abs_nonneg B; have := abs_nonneg C; have := abs_nonneg F
    have := abs_nonneg G; have := abs_nonneg H; have := abs_nonneg I
    have := abs_nonneg (B*G-H*A); have := abs_nonneg (H*C); have := abs_nonneg (B*I)
    omega
  obtain ⟨hk0,hk,hA,hb,hC,hf,hG,hH,hi,-⟩ := hk
  simp only [threshold,max_lt_iff] at hp
  obtain ⟨⟨-,hP⟩,hpn,hpk,h5raw⟩ := hp
  have hp0 : 0 < p := by omega
  have hq0 := hq
  have hc : 0 < c := by omega
  have hc' := le_mul_of_one_le_left hc.le (show 1 ≤ p by omega)
  have hlo : p*c ≤ 2*s^2 := by linarith only [hsq,hpn,hpc,hc',neg_le_abs n,hc]
  have hhi : s^2 ≤ 2*p*c := by linarith only [hsq,hpn,hpc,hc',le_abs_self n,hc]
  have hkg : 9*n^2*c ≤ K*c := mul_le_mul_of_nonneg_right (by omega) hc.le
  have hpc1 : 2*(4*K)^2*p < c := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hp0.le) hbig
    apply le_trans (le_mul_of_one_le_right (show 0 ≤ 2*(4*K)^2 by positivity)
      (show 1 ≤ K by omega))
    exact (le_max_right _ _).trans (le_max_left _ _)
  have aux : 4*K ≤ 2*(4*K)^2 := by nlinarith only [hk0]
  have hpc' := (mul_le_mul_of_nonneg_right aux hp0.le).trans_lt hpc1
  have hqc := (mul_le_mul_of_nonneg_left hqp.le (show 0 ≤ 4*K by positivity)).trans_lt hpc'
  have hps : 4*K*p < s := by
    by_contra! h
    linarith only [pow_le_pow_left₀ hs h 2,mul_lt_mul_of_pos_left hpc1 hp0,hlo]
  have hsc : 4*K*s < c := by
    by_contra! h
    linarith only [pow_le_pow_left₀ hc.le h 2,mul_lt_mul_of_pos_right hpc1 hc,
      mul_le_mul_of_nonneg_left hhi (sq_nonneg (4*K))]
  have hmc : 4*K*|m| < c := by
    have hq1 := le_mul_of_one_le_right hp0.le (show 1 ≤ q by omega)
    by_contra! h
    have hh : 4*K*K < p := (mul_le_mul_of_nonneg_right aux hk0.le).trans_lt hP
    linarith only [mul_le_mul_of_nonneg_right (hm.trans hkg) hk0.le,
      mul_le_mul_of_nonneg_right h (mul_pos hp0 hq0).le,mul_lt_mul_of_pos_left (hh.trans_le hq1) hc]
  have hlin : A*p+B*q+C*m+F*s = 0 := by
    have ht : |A*p+B*q+C*m+F*s| < c := by
      have h := abs_lin (a:=p) (b:=q) (d:=m) hA hb hC
      rw [abs_of_pos hp0,abs_of_pos hq0] at h
      have h' := abs_add_le (A*p+B*q+C*m) (F*s)
      rw [abs_mul F,abs_of_nonneg hs] at h'
      linarith only [h,h',mul_le_mul_of_nonneg_right hf hs,hsc,hpc',hqc,hmc]
    apply Classical.byContradiction
    intro hne
    exact ht.not_le (Int.le_of_dvd (abs_pos.mpr hne)
      ((dvd_abs _ _).mpr (show c ∣ _ from ⟨_,he.symm.trans (mul_comm _ _)⟩)))
  rw [hlin] at he
  have hquad := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hc.ne')
  have hm' : |m| *p^2*q ≤ K*s^2 := by
    linarith only [mul_le_mul_of_nonneg_left hm hp0.le,
      mul_le_mul_of_nonneg_left hlo (sq_nonneg n),mul_le_mul_of_nonneg_right hk (sq_nonneg s)]
  have hs0 : 0 < s := lt_trans (by positivity) hps
  have hJ : J ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hquad
    have hd : p ∣ I := ⟨-(G*p+H*q),by linear_combination -hquad⟩
    exact (hi.trans_lt hpk).not_le (Int.le_of_dvd (abs_pos.mpr hI) ((dvd_abs _ _).mpr hd))
  have hlin' : s ≤ K*(p+q+|m|) := by
    have h := abs_le_of_eq (y:=s) hF (show F*s= -(A*p+B*q+C*m) by linarith only [hlin])
    rw [abs_neg,abs_of_pos hs0] at h
    apply h.trans
    simpa only [abs_of_pos hp0,abs_of_pos hq0] using abs_lin (a:=p) (b:=q) (d:=m) hA hb hC
  have hs1 : s ≤ 2*K*|m| := by
    linarith only [hlin',hps,mul_le_mul_of_nonneg_left hqp.le hk0.le]
  have hps' : p^2 ≤ 2*K^2*s := by
    apply le_of_mul_le_mul_left _ hs0
    have hle := le_mul_of_one_le_right (show 0 ≤ |m| *p^2 by positivity) (show 1 ≤ q by omega)
    linarith only [mul_le_mul_of_nonneg_right hs1 (sq_nonneg p),
      mul_le_mul_of_nonneg_left (hle.trans hm') hk0.le]
  have hJ' : |J| ≤ K*(8*K^2+1) := by
    apply le_of_mul_le_mul_right _ hs0
    rw [← abs_of_pos hs0,← abs_mul,hquad]
    have hi' := abs_lin (a:=p^2) (b:=p*q) (d:=1) hG hH hi
    rw [abs_pow,sq_abs,abs_of_pos (mul_pos hp0 hq0),abs_one,mul_one] at hi'
    apply hi'.trans
    rw [abs_of_pos hs0, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hk0.le
    linarith only [hps',mul_le_mul_of_nonneg_left hqp.le hp0.le,hs0,sq_nonneg p]
  apply Descent.polynomial_obstruction (D:=J) (t:=I) (q:=G*p+H*q) hn hJ hsq
    (by linear_combination hquad)
  apply lt_of_le_of_lt (abs_sub _ _)
  rw [abs_mul,abs_pow,abs_pow,sq_abs,sq_abs]
  have he2 := pow_le_pow_left₀ (abs_nonneg _) hJ' 2
  rw [sq_abs] at he2
  have h5 : (K*(8*K^2+1))^2*|n|+I^2 < p := by
    change (K*(8*K^2+1))^2*|n|+(B*I)^2+I^2 < p at h5raw
    linarith only [h5raw,sq_nonneg (B*I)]
  linarith only [h5,mul_le_mul_of_nonneg_right he2 (abs_nonneg n)]

end Dn.Unbalanced
end

/-! Source module Dn.MixedAny -/
section
namespace Dn.Growing
open Unbalanced Set
set_option maxHeartbeats 1500000
variable {n p q s t r c d x y z w e i j : ℤ}

private def costMix (n R k l b : ℤ) := threshold n
    (R*n*(2*(k*(k+1))-l)) (-R*n*l*(2*l+1)) (R*l) (R*(2*k+1)*b*n)
    (2*R*(k*(k+1))) (-2*R*l*(l+1)) (-R*l*n)

private lemma costMix_bound (n : ℤ) (m : ℕ) :
    ∃ B : ℤ, ∀ k l b : ℤ, |k| ≤ m → |l| ≤ m → |b| ≤ 1 →
      costMix n ((n^m)^2) k l b ≤ B := by
  let S := (Icc (-(m:ℤ)) m) ×ˢ ((Icc (-(m:ℤ)) m) ×ˢ Icc (-1:ℤ) 1)
  have h : S.Finite := (finite_Icc _ _).prod ((finite_Icc _ _).prod (finite_Icc _ _))
  obtain ⟨B,hB⟩ := (h.image (fun a => costMix n ((n^m)^2) a.1 a.2.1 a.2.2)).bddAbove
  exact ⟨B,fun k l b hk hl hb => hB ⟨(k,l,b),⟨abs_le.mp hk,abs_le.mp hl,abs_le.mp hb⟩,rfl⟩⟩

private lemma defect_either (hn : 0 < |n|) (hp : 4*|n| < p) (hq : 4*|n| < q)
    (hpc : p<c) (hqc : q<c)
    (hs : s^2=p*c+n) (ht : t^2=q*c+n) (hr : r^2=p*q+n)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hr0 : 0 ≤ r) :
    |n*(p+q+c)+2*p*q*c-2*r*s*t| * (p*q) ≤ 9*n^2*c := by
  rcases lt_trichotomy p q with h|h|h
  · exact defect hn (by omega) h hqc hq hr0 hs0 ht0 hr hs ht
  · subst q
    have h1 : (r-p)*(r+p)=n := by linear_combination hr
    have h2 := Int.le_of_dvd (show 0 < |n| from hn) ((dvd_abs _ _).mpr
      (show r+p ∣ n from ⟨_,h1.symm.trans (mul_comm _ _)⟩))
    omega
  · have H := defect hn (by omega) h hpc hp hr0 ht0 hs0 (by rw [mul_comm q]; exact hr) ht hs
    convert H using 1; ring_nf

private lemma force_mixed {R k l b J : ℤ} (hn : ¬Square n) (hR : R ≠ 0) (hl : l ≠ 0)
    (hb : b ≠ 0) (hp : costMix n R k l b < p) (hq : costMix n R k l b < q)
    (hpc : p<c) (hs : s^2=p*c+n) (hs0 : 0 ≤ s)
    (hprod : p*q ≤ 9*n^2*c) (hm0 : n*(p+q+c)+2*p*q*c-2*r*s*t ≠ 0)
    (hm : |n*(p+q+c)+2*p*q*c-2*r*s*t| * (p*q) ≤ 9*n^2*c)
    (he : R*(2*(k*(k+1)*p-l^2*q)*s-2*l*t*r+(2*k+1)*b*n)=c*J) : False := by
  have hn0 := nonsquare_ne_zero hn
  have hb' : -R*n*l*(2*l+1) ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hR) hn0) hl) (by omega)
  have hf : R*(2*k+1)*b*n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hR (by omega)) hb) hn0
  have hi : -R*l*n ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hR) hl) hn0
  unfold costMix at hp hq
  apply Unbalanced.impossible (J:=J) hn hb' hf hi hp hq hpc hs0 hs hm0 hprod hm
  linear_combination -s*he+2*R*(k*(k+1)*p-l^2*q)*hs

private lemma unit_abs {v : ℤ} (h : v^2=1) : |v|=1 := by
  have hi : (v-1)*(v+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp hi with he|he <;> rw [abs_eq (by decide : (0:ℤ) ≤ 1)] <;> omega

theorem mixed_any (hn : ¬Square n) (m : ℕ) :
    ∃ A : ℤ, ∀ {p q c s t d x y z w e i j r : ℤ},
    A < p → A < q → 0 < p → 0 < q → p < c → q < c →
    s^2=p*c+n → t^2=q*c+n → r^2=p*q+n → 0 ≤ s → 0 ≤ t → 0 ≤ r →
    p*q ≤ 9*n^2*c → n*(p+q+c)+2*p*q*c-2*r*s*t ≠ 0 →
    OddReduction n p c s d x z w e i m → EvenReduction n q c t d y z w e j m →
    c ∣ n^m*(i-j) → False := by
  obtain ⟨B,hB⟩ := costMix_bound n m
  refine ⟨max B (4*|n|),?_⟩
  intro p q c s t d x y z w e i j r hp hq _ _ hpc hqc hs ht hr hs0 ht0 hr0 hprod hm0 ho he hd
  have hn0 := nonsquare_ne_zero hn
  obtain ⟨k,α,β,hk,hα,hβ,rfl,rfl,rfl,-⟩ := ho
  obtain ⟨l,u,hl,hl',hu,rfl,-⟩ := he
  have hu' : u^2=(n^m*r)^2 := by
    rw [mul_pow,hr,hu,pow_succ n (2*m),show n^(2*m)=(n^m)^2 by rw [←pow_mul,Nat.mul_comm]]
    ring
  obtain ⟨γ,hγ,rfl⟩ := signs hu'
  let a := α*γ*(l:ℤ)
  let b := α*β
  have ha : |a|=l := by
    unfold a
    rw [abs_mul,abs_mul,unit_abs hα,unit_abs hγ,one_mul,one_mul,abs_of_nonneg (by positivity)]
  have hb : |b|=1 := by unfold b; rw [abs_mul,unit_abs hα,unit_abs hβ,one_mul]
  have ha' : a ≠ 0 := abs_pos.mp (by rw [ha]; omega)
  have hb' : b ≠ 0 := abs_pos.mp (by rw [hb]; decide)
  have hco := hB k a b (by rw [abs_of_nonneg (by positivity)]; omega)
    (by rw [ha]; omega) hb.le
  obtain ⟨J,hJ⟩ := hd
  have hm := defect_either (abs_pos.mpr hn0) ((le_max_right _ _).trans_lt hp)
    ((le_max_right _ _).trans_lt hq) hpc hqc hs ht hr hs0 ht0 hr0
  apply force_mixed (J:=α*J) hn (pow_ne_zero _ (pow_ne_zero m hn0)) ha' hb'
    (hco.trans_lt ((le_max_left _ _).trans_lt hp))
    (hco.trans_lt ((le_max_left _ _).trans_lt hq)) hpc hs hs0 hprod hm0 hm
  have ha2 : a^2=(l:ℤ)^2 := by rw [← sq_abs a,ha]
  rw [ha2]
  unfold oddTerm evenTerm at hJ
  rw [pow_succ n m] at hJ
  unfold a b
  linear_combination α*hJ-2*(n^m)^2*((k:ℤ)*(k+1)*p-(l:ℤ)^2*q)*s*hα

end Dn.Growing
end

/-! Source module Dn.MixedFixed -/
section

namespace Dn.Growing
open Unbalanced
set_option maxHeartbeats 1500000
variable {n p q s t r c : ℤ}

private lemma force_fixed {R k l b J : ℤ} (hn : ¬Square n) (hR : R ≠ 0) (hl : l ≠ 0)
    (hb : b ≠ 0) (hp : Dn.Growing.costMix n R k l b < p) (hq : 0 < q) (hqp : q < p)
    (hbig : Dn.Growing.costMix n R k l b*p < c)
    (hpc : p<c) (hs : s^2=p*c+n) (hs0 : 0 ≤ s)
    (hm : |n*(p+q+c)+2*p*q*c-2*r*s*t| * (p*q) ≤ 9*n^2*c)
    (he : R*(2*(k*(k+1)*p-l^2*q)*s-2*l*t*r+(2*k+1)*b*n)=c*J) : False := by
  have hn0 := nonsquare_ne_zero hn
  have hf : R*(2*k+1)*b*n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hR (by omega)) hb) hn0
  have hi : -R*l*n ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hR) hl) hn0
  unfold Dn.Growing.costMix at hp hbig
  apply Unbalanced.fixed (J:=J) hn hf hi hp hq hqp hbig hpc hs0 hs hm
  linear_combination -s*he+2*R*(k*(k+1)*p-l^2*q)*hs

theorem mixed_fixed (hn : ¬Square n) (m : ℕ) :
    ∃ A : ℤ, ∀ {p q c s t d x y z w e i j r : ℤ},
    A < p → A*p < c → 0 < q → q < p → p < c →
    s^2=p*c+n → t^2=q*c+n → r^2=p*q+n → 0 ≤ s → 0 ≤ t → 0 ≤ r →
    OddReduction n p c s d x z w e i m → EvenReduction n q c t d y z w e j m →
    c ∣ n^m*(i-j) → False := by
  obtain ⟨B,hB⟩ := Dn.Growing.costMix_bound n m
  refine ⟨max B (4*|n|),?_⟩
  intro p q c s t d x y z w e i j r hp hbig hq hqp hpc hs ht hr hs0 ht0 hr0 ho he hd
  have hn0 := nonsquare_ne_zero hn
  obtain ⟨k,α,β,hk,hα,hβ,rfl,rfl,rfl,-⟩ := ho
  obtain ⟨l,u,hl,hl',hu,rfl,-⟩ := he
  have hu' : u^2=(n^m*r)^2 := by
    rw [mul_pow,hr,hu,pow_succ n (2*m),show n^(2*m)=(n^m)^2 by rw [←pow_mul,Nat.mul_comm]]
    ring
  obtain ⟨γ,hγ,rfl⟩ := signs hu'
  let a := α*γ*(l:ℤ)
  let b := α*β
  have ha : |a|=l := by
    unfold a
    rw [abs_mul,abs_mul,Dn.Growing.unit_abs hα,Dn.Growing.unit_abs hγ,one_mul,one_mul,abs_of_nonneg (by positivity)]
  have hb : |b|=1 := by unfold b; rw [abs_mul,Dn.Growing.unit_abs hα,Dn.Growing.unit_abs hβ,one_mul]
  have ha' : a ≠ 0 := abs_pos.mp (by rw [ha]; omega)
  have hb' : b ≠ 0 := abs_pos.mp (by rw [hb]; decide)
  have hco := hB k a b (by rw [abs_of_nonneg (by positivity)]; omega)
    (by rw [ha]; omega) hb.le
  obtain ⟨J,hJ⟩ := hd
  have hm : |n*(p+q+c)+2*p*q*c-2*r*s*t| * (p*q) ≤ 9*n^2*c := by
    have H := defect (abs_pos.mpr hn0) hq hqp hpc ((le_max_right _ _).trans_lt hp)
      hr0 ht0 hs0 (by rw [mul_comm q]; exact hr) ht hs
    convert H using 1; ring_nf
  have hcost := hco.trans (le_max_left B (4*|n|))
  apply force_fixed (J:=α*J) hn (pow_ne_zero _ (pow_ne_zero m hn0)) ha' hb'
    (hcost.trans_lt hp) hq hqp
    ((mul_le_mul_of_nonneg_right hcost (hq.trans hqp).le).trans_lt hbig) hpc hs hs0 hm
  have ha2 : a^2=(l:ℤ)^2 := by rw [← sq_abs a,ha]
  rw [ha2]
  unfold oddTerm evenTerm at hJ
  rw [pow_succ n m] at hJ
  unfold a b
  linear_combination α*hJ-2*(n^m)^2*((k:ℤ)*(k+1)*p-(l:ℤ)^2*q)*s*hα

end Dn.Growing
end

/-! Source module Dn.MiddleOddSeparated -/
section
namespace Dn.Growing

theorem middle_odd_separated {n a : ℤ} (hn : ¬Square n) (ha : 0 < a) (M : ℕ) :
    ∃ B : ℤ, ∀ {b c d s t r x y z w f i w' e j J : ℤ},
      B < b → a < b → b < c → B*b < c → 0 ≤ s → 0 ≤ t → 0 ≤ r →
      s^2=a*c+n → t^2=b*c+n → r^2=a*b+n →
      FixedSeed n a c s d x z w f i M →
      OddReduction n b c t d y z w' e j (M+2) →
      |J| ≤ translateBound n M → w=w'+J*c → c ∣ n^(M+2)*(n*J+i-j) → False := by
  let R := n^(M+2)
  have hn0 := nonsquare_ne_zero hn
  have hR : R ≠ 0 := pow_ne_zero _ hn0
  obtain ⟨A,hA⟩ := mixed_fixed hn (M+2)
  obtain ⟨T,hT⟩ := shifted ha hn0 hR (show 0 < max 1 (translateBound n M) by omega)
  refine ⟨max A (max T (T*R^2)),?_⟩
  intro b c d s t r x y z w f i w' e j J hb hab hbc hbc' hs0 ht0 hr0 hs ht hr hfix hodd hJ hw hd
  have hb0 := ha.trans hab
  have hc := hb0.trans hbc
  have hs' : w'^2=c*e+n*R^2 ∧ e=R^2*b := by
    obtain ⟨k,α,β,_,hα,_,he,hw',_⟩ := hodd
    refine ⟨?_,he⟩
    rw [hw',he,mul_pow,mul_pow,hα,ht]
    unfold R
    ring
  have hJ0 : J=0 := by
    by_contra hne
    obtain ⟨k,u,_,_,hu,_⟩ := hfix.shape
    have hpower : n^(2*(M+2)+1) = n*R^2 := by
      unfold R
      rw [pow_succ',←pow_mul,Nat.mul_comm 2 (M+2)]
    have hf := hfix.sq
    rw [hpower] at hu hf
    have he : 0 < e := by rw [hs'.2]; positivity
    have ht' : T*e < c := by
      rw [hs'.2,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        hb0.le).trans_lt hbc'
    have h := (hT (by omega) hc he ht' hs'.1 hw hf hu hs hne
      (hJ.trans (le_max_right _ _))).1
    exact hab.ne (mul_left_cancel₀ (pow_ne_zero 2 hR) (h.symm.trans hs'.2))
  subst J
  rw [zero_mul,add_zero] at hw
  rw [mul_zero,zero_add] at hd
  subst w
  have hf := hfix.sq
  have hp : n^(2*(M+2)+1)=n*R^2 := by
    unfold R
    rw [pow_succ',←pow_mul,Nat.mul_comm 2 (M+2)]
  rw [hp,hs'.1] at hf
  have hef : e=f := mul_left_cancel₀ hc.ne' (add_right_cancel hf)
  subst f
  have hdiv : c ∣ n^(M+2)*(j-i) := by
    rw [←neg_sub i j,mul_neg,dvd_neg]
    exact hd
  exact hA ((le_max_left _ _).trans_lt hb)
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hb0.le).trans_lt hbc') ha hab hbc ht hs
    (by rw [mul_comm b]; exact hr : r^2=b*a+n) ht0 hs0 hr0 hodd hfix.shape hdiv

end Dn.Growing
end

/-! Source module Dn.OddUpper -/
section
/-! A uniform upper estimate for the odd reduction of the middle pair. -/
namespace Dn.Growing
open Descent.Pell
set_option maxHeartbeats 800000
variable {n b c t A : ℤ}

private theorem run_abs (hb : 0 < b) (hbc : b < c) (hc : 4*|n| < c) (ht : |t| ≤ 2*c)
    (v : ℤ × ℤ) (hv : |v.1| ≤ A) (hv' : |v.2| ≤ A) (l : ℕ) :
    |(run n b c t v l).1| ≤ (8*c^2)^l*A ∧ |(run n b c t v l).2| ≤ (8*c^2)^l*A := by
  have hc0 := hb.trans hbc
  have hp := (abs_nonneg _).trans hv
  have h₁ : |n+2*b*c| ≤ 4*c^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (show (0:ℤ)<2*b*c by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hbc.le hc0.le,hc,abs_nonneg n,
      show c ≤ c^2 by nlinarith only [hc0]]
  have h₂ {q : ℤ} (hq : 0<q) (hqc : q≤c) : |2*q*t| ≤ 4*c^2 := by
    rw [abs_mul,abs_of_pos (show 0<2*q by positivity)]
    linarith only [mul_le_mul hqc ht (abs_nonneg _) hc0.le]
  induction l with
  | zero => simpa [run] using And.intro hv hv'
  | succ l ih =>
    have h {u v x y : ℤ} (hu : |u| ≤ 4*c^2) (hv : |v| ≤ 4*c^2)
        (hx : |x| ≤ (8*c^2)^l*A) (hy : |y| ≤ (8*c^2)^l*A) :
        |u*x+v*y| ≤ (8*c^2)^(l+1)*A := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,pow_succ]
      linarith only [mul_le_mul hu hx (abs_nonneg _) (by positivity),
        mul_le_mul hv hy (abs_nonneg _) (by positivity)]
    rw [run]
    exact ⟨h h₁ (h₂ hb hbc.le) ih.1 ih.2,h (h₂ hc0 le_rfl) h₁ ih.1 ih.2⟩

theorem odd_upper {n : ℤ} (hn : ¬Square n) (M : ℕ) : OddUpper n M := by
  refine ⟨3*8^(M+2),by positivity,?_⟩
  intro b c t y z d α β l hb hbc hc ht hl ha hβ _ hw hu
  have hn0 := nonsquare_ne_zero hn
  have hc0 := hb.trans hbc
  have ht' : |t| ≤ 2*c := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by positivity) (show (2:ℕ) ≠ 0 by decide)
    rw [sq_abs] at hh
    linarith only [hh,ht,le_abs_self n,hc,abs_nonneg n,mul_le_mul_of_nonneg_right hbc.le hc0.le,
      show c ≤ c^2 by nlinarith only [hc0]]
  have bound {p x y : ℤ} (hp : 0<p) (hpc : p≤c) (hx : x^2=1) (hy : y^2=1) :
      |n^l*(x*t+y*p)| ≤ |n|^l*(3*c) := by
    rw [abs_mul,abs_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,show |x|=1 by nlinarith only [sq_abs x,hx,abs_nonneg x],
      show |y|=1 by nlinarith only [sq_abs y,hy,abs_nonneg y],abs_of_pos hp]
    linarith only [ht',hpc]
  let v := reduce b c t (y,z) (2*l)
  have hv : |v.1| ≤ |n|^l*(3*c) := by
    change |U b c t y z (2*l)| ≤ _
    rw [hu]
    exact bound hb hbc.le hβ ha
  have hv' : |v.2| ≤ |n|^l*(3*c) := by
    change |W b c t y z (2*l)| ≤ _
    rw [hw]
    exact bound hc0 le_rfl ha hβ
  have hh := (run_abs hb hbc hc ht' v hv hv' l).2
  unfold v at hh
  rw [reduce_even ht,inverse_run ht] at hh
  dsimp only at hh
  rw [abs_mul,abs_pow,mul_pow,←pow_mul] at hh
  have hp := abs_pos.mpr hn0
  apply le_of_mul_le_mul_left _ (pow_pos hp l)
  calc
    _ ≤ |n|^(2*l)*|z| := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (Int.one_le_abs hn0) (by omega)) (abs_nonneg z)
    _ ≤ _ := hh.trans (by
      rw [pow_succ c]
      linarith only [mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (show (1:ℤ) ≤ 8 by decide) (show l ≤ M+2 by omega))
        (show 0 ≤ |n|^l*c^(2*l)*c by positivity)])

end Dn.Growing
end

/-! Source module Dn.MiddleOdd -/
section
/-! Section 6, exclusion of the odd reduction for the middle entry.
For comparable b,c the signed middle defect h is bounded. The congruence
then gives a fixed linear expression in b modulo c. The index comparison
ensures that this obstruction is nontrivial. -/

namespace Dn.Growing
open MiddleOdd
set_option maxHeartbeats 1300000

private lemma form_identity {n a b c r s t u w f A R J h : ℤ}
    (hc : 0 < c) (hA : A^2=R^2)
    (hr : r^2=a*b+n) (hs : s^2=a*c+n) (ht : t^2=b*c+n)
    (hw : w=A*t+J*c) (hu : u^2=a*f+n*R^2) (hw' : w^2=c*f+n*R^2)
    (hm : r*s-a*t=h) :
    (A*r+J*s)^2-u^2=J*(2*A*h+J*n) := by
  have hf : f=R^2*b+2*A*J*t+J^2*c := by
    apply mul_left_cancel₀ hc.ne'
    rw [hw] at hw'
    linear_combination -hw' + A^2*ht + (b*c+n)*hA
  linear_combination A^2*hr + J^2*hs + 2*A*J*hm - hu - a*hf + (a*b+n)*hA

theorem middle_odd_comparable {n a : ℤ} (hn : ¬Square n) (ha : 0<a)
    (M : ℕ) (K : ℤ) (_hK : 0<K) (hup : OddUpper n M) :
    ∃ B : ℤ, ∀ {b c d s t r x y z w f i w' e j J : ℤ},
      B < b → a < b → b < c → c ≤ K*b → c < d → 0 ≤ s → 0 ≤ t → 0 ≤ r →
      s^2=a*c+n → t^2=b*c+n → r^2=a*b+n → c ≠ a+b+2*r →
      FixedSeed n a c s d x z w f i M →
      OddReduction n b c t d y z w' e j (M+2) →
      |J| ≤ translateBound n M → w=w'+J*c → c ∣ n^(M+2)*(n*J+i-j) → False := by
  let R := n^(M+2)
  let F := fixedScale n M+1
  have hn0 := nonsquare_ne_zero hn
  have hR : R ≠ 0 := pow_ne_zero _ hn0
  have hF : 0 < F := by
    have hu := fixedCost_pos hn0 M
    unfold F fixedScale
    positivity
  obtain ⟨B,hB,hup'⟩ := hup
  obtain ⟨C,hC⟩ := MiddleOdd.core hn ha hR (6*|n| *K) (translateBound n M) (M+2)
  refine ⟨max (max (2*n^2+a^2*|n|+|n|) (4*|n|)) (max (cutoff n a F B (M+2)) C),?_⟩
  intro b c d s t r x y z w f i w' e j J hb hab hbc hcomp _hcd hs0 ht0 hr0 hs ht hr hirr
    hfix hodd hJ hw hd
  simp only [max_lt_iff] at hb
  have hc : 0 < c := (ha.trans hab).trans hbc
  have hc' := hb.1.2.trans hbc
  let h := r*s-a*t
  have hh : |n| < |h| := middle_abs_gt hn0 ha hb.1.1 hbc hr0 hs0 hr hs ht hirr rfl
  have hh' : |h| ≤ 6*|n| *K := middle_abs_le ha hab hbc (by omega) hcomp hr0 hs0 ht0 hr hs ht rfl
  obtain ⟨l,α,β,hl,hα,hβ,_he,hw',hj,hzero,hw₀,hu₀⟩ := hodd
  obtain ⟨k,u,hk,hm,hu,hi,_hf,hw₁,hu₁⟩ := hfix.shape
  have hz := hup' (ha.trans hab) hbc hc' ht hl hα hβ hzero hw₀ hu₀
  have hkl := MiddleOdd.index_le hn0 ha hF hB (hb.2.1.trans hbc) hs hu hfix.sq hfix.low hk
    (by omega) hw₁ hu₁ hz
  let A := R*α
  let D := R*β
  have hA2 : A^2=R^2 := by unfold A; rw [mul_pow,hα,mul_one]
  have hD2 : D^2=R^2 := by unfold D; rw [mul_pow,hβ,mul_one]
  have hA : A ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ (0:ℕ))] at hA2
    exact pow_ne_zero 2 hR hA2.symm
  have mag {v : ℤ} (hh : v^2=R^2) : |v| ≤ |R| := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hv|hv
    · rw [hv]
    · rw [hv,abs_neg]
  have hk' : |(k:ℤ)| ≤ (M:ℤ)+2 := by rw [abs_of_nonneg (by positivity : 0 ≤ (k:ℤ))]; omega
  have hl' : |(l:ℤ)| ≤ (M:ℤ)+2 := by rw [abs_of_nonneg (by positivity : 0 ≤ (l:ℤ))]; omega
  have hkl' : |(k:ℤ)| ≤ 2*(l:ℤ)+1 := by rw [abs_of_nonneg (by positivity : 0 ≤ (k:ℤ))]; omega
  have hpower : n^(2*(M+2)+1)=n*R^2 := by
    unfold R
    rw [pow_succ',←pow_mul,Nat.mul_comm 2 (M+2)]
  have hwf := hfix.sq
  rw [hpower] at hu hwf
  change w' = A*t at hw'
  rw [hw'] at hw
  have hid := form_identity hc hA2 hr hs ht hw hu hwf (h:=h) rfl
  apply hC c (hb.2.2.trans hbc) h hh' A (mag hA2) D (mag hD2) J hJ k hk' l hl'
    hc hh hA (hD2.trans hA2.symm) (by positivity) hkl' hr hs ht rfl hid
  rw [hi,hj,hw,hw'] at hd
  unfold evenTerm oddTerm at hd
  change c ∣ R*(n*J+2*((k:ℤ)^2*a*(A*t+J*c)+k*s*u)-
    (2*l*(l+1:ℤ)*b*(A*t)+(2*l+1:ℤ)*β*n^(M+2+1))) at hd
  rw [show (2*l+1:ℤ)*β*n^(M+2+1)=(2*l+1:ℤ)*D*n by
    unfold D R; rw [pow_succ n (M+2)]; ring] at hd
  exact hd

theorem middle_odd {n a : ℤ} (hn : ¬Square n) (ha : 0<a) (M : ℕ) :
    ∃ B : ℤ, ∀ {b c d s t r x y z w f i w' e j J : ℤ},
      B < b → a < b → b < c → c < d → 0 ≤ s → 0 ≤ t → 0 ≤ r →
      s^2=a*c+n → t^2=b*c+n → r^2=a*b+n → c ≠ a+b+2*r →
      FixedSeed n a c s d x z w f i M →
      OddReduction n b c t d y z w' e j (M+2) →
      |J| ≤ translateBound n M → w=w'+J*c → c ∣ n^(M+2)*(n*J+i-j) → False := by
  obtain ⟨A,hA⟩ := middle_odd_separated hn ha M
  obtain ⟨B,hB⟩ := middle_odd_comparable hn ha M (max 1 A) (by omega) (odd_upper hn M)
  refine ⟨max A B,?_⟩
  intro b c d s t r x y z w f i w' e j J hb hab hbc hcd hs0 ht0 hr0 hs ht hr hirr hfix hodd hJ hw hd
  rcases le_or_gt c (max 1 A*b) with hcomp|hsep
  · exact hB ((le_max_right _ _).trans_lt hb) hab hbc hcomp hcd hs0 ht0 hr0 hs ht hr hirr
      hfix hodd hJ hw hd
  · have hsmall := (mul_le_mul_of_nonneg_right (le_max_right 1 A) (ha.trans hab).le).trans_lt hsep
    exact hA ((le_max_left _ _).trans_lt hb) hab hbc hsmall hs0 ht0 hr0 hs ht hr hfix hodd hJ hw hd

end Dn.Growing
end

/-! Source module Dn.GrowingCases -/
section
namespace Dn.Growing

def MixedCase (n P : ℤ) : Prop :=
  ∀ {p q c s t r x y z w e : ℤ}, 0 < p → 0 < q → p < c → q < c → 4*|n| < c →
    s^2=p*c+n → t^2=q*c+n → r^2=p*q+n → 0 ≤ s →
    e=n^4*p → p^3 ≤ O n*c → P < p → OddRoot n p c s x z w → High n q c t y z w e → False

def EvenCase (n B : ℤ) : Prop :=
  ∀ {a b c d s t r x y z w e : ℤ}, 0 < a → a < b → b < c → c < d → B < c →
    B*c^3 < d → d^3 ≤ c^11 →
    s^2=a*c+n → t^2=b*c+n → r^2=a*b+n → x^2=a*d+n → y^2=b*d+n → z^2=c*d+n →
    0 ≤ s → 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ z →
    Small n c w e →
    (∃ u : ℤ, u^2=a*e+n^5) → (Low n a c s x z d w e ∨ High n a c s x z w e) →
    (∃ u : ℤ, u^2=b*e+n^5) → (Low n b c t y z d w e ∨ High n b c t y z w e) → False

def BothHigh (n M B : ℤ) : Prop :=
  ∀ {a b c d s t x y z w e : ℤ}, 0 < a → a < b → b < c → c < d → B < c →
    B*c^3 < d → d^3 ≤ c^11 → b ≤ M → e^3 ≤ M*c →
    s^2=a*c+n → t^2=b*c+n → x^2=a*d+n → y^2=b*d+n → z^2=c*d+n →
    0 ≤ s → 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ z →
    Small n c w e → High n a c s x z w e → High n b c t y z w e → False

end Dn.Growing
end

/-! Source module Dn.FiberFinish -/
section
/-! The three separate square conditions suffice to control the fixed
triple. This argument avoids any input about integral points on curves. -/
namespace Dn
open Set

theorem finite_triple {n a b c : ℤ} (hn : n ≠ 0)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    {d : ℤ | 0 < d ∧ Square (a*d+n) ∧ Square (b*d+n) ∧ Square (c*d+n)}.Finite :=
  Fiber.triple Fiber.approx hn ha hab hbc

theorem finite_bounded_third {n : ℤ} (hn : n ≠ 0) (C : ℕ) :
    {q : Quad | Valid n q ∧ q.c ≤ C}.Finite := by
  let s := {p : ℤ × ℤ × ℤ |
    0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 ≤ C}
  let I := Icc 1 (C : ℤ)
  have hi : I.Finite := finite_Icc _ _
  have hs : s.Finite := by
    apply (hi.prod (hi.prod hi)).subset
    rintro ⟨a,b,c⟩ h
    simp only [s, mem_setOf_eq] at h
    simp only [I, mem_prod, mem_Icc]
    omega
  let t (p : ℤ × ℤ × ℤ) :=
    (fun d => Quad.mk p.1 p.2.1 p.2.2 d) ''
      {d | 0 < d ∧ Square (p.1*d+n) ∧ Square (p.2.1*d+n) ∧ Square (p.2.2*d+n)}
  have ht : ∀ p ∈ s, (t p).Finite := by
    intro p hp
    exact (finite_triple hn hp.1 hp.2.1 hp.2.2.1).image _
  apply (hs.biUnion ht).subset
  rintro q ⟨h,hc⟩
  simp only [Set.mem_iUnion]
  refine ⟨(q.a,q.b,q.c), ⟨h.pos,h.ab,h.bc,hc⟩, q.d, ?_, rfl⟩
  exact ⟨by have := h.d_four; omega,h.sad,h.sbd,h.scd⟩

theorem finish_direct {n : ℤ} (hn : n ≠ 0) (hs : FiniteSlices n)
    (hu : PolyUpper n) : BoundedCount n := by
  obtain ⟨C,M,h⟩ := hu
  apply bounded_iff_finite.mpr
  apply ((finite_bounded_third hn C).union (hs M)).subset
  intro q hq
  rcases le_total q.c C with hq'|hq'
  · exact Or.inl ⟨hq,hq'⟩
  · exact Or.inr ⟨hq,h _ hq hq'⟩

end Dn
end

/-! Source module Dn.GrowingFinal -/
section
/-! Joining the two reductions at a common small entry. -/
namespace Dn.Growing
open Descent.Pell
set_option maxHeartbeats 1500000
variable {n a b c d s t r x y z w e P B : ℤ}

private lemma incompat (hn : ¬Square n) (hp : 100*|n| ≤ P)
    (hm : MixedCase n P) (hev : EvenCase n B)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hc : 4*|n| < c) (hc' : B < c) (hd : B*c^3 < d) (hu : d^3 ≤ c^11)
    (hs : s^2=a*c+n) (ht : t^2=b*c+n) (hr : r^2=a*b+n)
    (hx : x^2=a*d+n) (hy : y^2=b*d+n) (hz : z^2=c*d+n)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hr0 : 0 ≤ r)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (he : Small n c w e) (h₁ : Reduced n a c s x z d w e P)
    (h₂ : Reduced n b c t y z d w e P) : False := by
  have hn0 := nonsquare_ne_zero hn
  have hb := ha.trans hab
  have hac := hab.trans hbc
  rcases h₁ with ⟨hea,hpa,hqa,hoa⟩|⟨ua,la⟩ <;>
    rcases h₂ with ⟨heb,hpb,hqb,hob⟩|⟨ub,lb⟩
  · exact hab.ne (mul_left_cancel₀ (pow_ne_zero 4 hn0) (hea.symm.trans heb))
  · rcases lb with lb|lb
    · exact mixed hn0 (hp.trans_lt hqa) hb hac hbc hs ht hr hs0 ht0 hr0 hy hz hoa lb.1
    exact hm ha hb hac hbc hc hs ht hr hs0 hea hpa hqa hoa lb
  · rw [mul_comm a b] at hr
    rcases la with la|la
    · exact mixed hn0 (hp.trans_lt hqb) ha hbc hac ht hs hr ht0 hs0 hr0 hx hz hob la.1
    exact hm hb ha hbc hac hc ht hs hr ht0 heb hpb hqb hob la
  exact hev ha hab hbc hcd hc' hd hu hs ht hr hx hy hz hs0 ht0 hx0 hy0 hz0 he ua la ub lb

def thresh (n B : ℤ) := max (max (100*|n|) (4*|n^5|))
  (max (max (C n (n^2) 1) B)
    (max ((2*J n (cut n)*L n)^3) (max (100^3*O n) ((8*n^4)^3*O n))))

theorem no_large (hn : ¬Square n) (hp : 100*|n| ≤ P)
    (hp1 : cut n*C n (n^4) 1*J n (cut n) ≤ P) (hm : MixedCase n P) (hev : EvenCase n B)
    (hv : Valid n ⟨a,b,c,d⟩) (hu : d^3 ≤ c^11) (hc : thresh n B < c)
    (hd : max 1 (max B (HugeFactor n P))*c^3 < d) : False := by
  have ha : 0<a := hv.pos
  have hab : a<b := hv.ab
  have hbc : b<c := hv.bc
  have hcd : c<d := hv.cd
  obtain ⟨r,hr0,hr⟩ := root hv.sab
  obtain ⟨s,hs0,hs⟩ := root hv.sac
  obtain ⟨t,ht0,ht⟩ := root hv.sbc
  obtain ⟨x,hx0,hx⟩ := root hv.sad
  obtain ⟨y,hy0,hy⟩ := root hv.sbd
  obtain ⟨z,hz0,hz⟩ := root hv.scd
  have hc0 : 0<c := by omega
  rw [max_mul_of_nonneg _ _ (pow_nonneg hc0.le 3),
    max_mul_of_nonneg _ _ (pow_nonneg hc0.le 3),one_mul,max_lt_iff,max_lt_iff] at hd
  simp only [thresh,max_lt_iff] at hc
  obtain ⟨⟨hc,hc'⟩,⟨hc1,hB⟩,hc2,hc3,hc4⟩ := hc
  have hP : 0 < P := by have := abs_pos.mpr (nonsquare_ne_zero hn); omega
  obtain ⟨u,i,hi,hu',h₁⟩ := reduce_all hn ha (hab.trans hbc) hc hc' hc1 hP hp1
    hc2 hc3 hc4 hs hcd hd.1.le hu hd.2.2 hs0 hx0 hz0 hx hz
  obtain ⟨v,j,hj,hv',h₂⟩ := reduce_all hn (ha.trans hab) hbc hc hc' hc1 hP hp1
    hc2 hc3 hc4 ht hcd hd.1.le hu hd.2.2 ht0 hy0 hz0 hy hz
  obtain ⟨rfl,rfl⟩ := uniq hi hj hu' hv'
  exact incompat hn hp hm hev ha hab hbc hcd (by omega) hB hd.2.1 hu hs ht hr hx hy hz
    hs0 ht0 hr0 hx0 hy0 hz0 hi h₁ h₂

theorem finite_pow_of_cases (hn : ¬Square n) (hm : ∃ A : ℤ, ∀ P : ℤ, A ≤ P → MixedCase n P)
    (hev : ∃ B : ℤ, EvenCase n B) : {p : Quad | Valid n p ∧ p.d^3 ≤ p.c^11}.Finite := by
  obtain ⟨A,hA⟩ := hm
  obtain ⟨B,hB⟩ := hev
  let P := max A (max (100*|n|) (cut n*C n (n^4) 1*J n (cut n)))
  let K := max 1 (max B (HugeFactor n P))
  have hk : 1 ≤ K := le_max_left _ _
  apply ((finite_bounded_third (nonsquare_ne_zero hn) (thresh n B).toNat).union
    (Cubic.finite_cubic_window hn K (by omega))).subset
  rintro ⟨a,b,c,d⟩ ⟨hv,hu⟩
  rcases le_or_gt c (thresh n B) with hc|hc
  · exact Or.inl ⟨hv,show c ≤ ((thresh n B).toNat:ℤ) by omega⟩
  right
  refine ⟨hv,?_⟩
  change d ≤ K^2*c^3
  have hc0 : 0 < c := by have : 3 ≤ c := hv.c_three; omega
  apply le_trans _ (mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith only [hk])
    (pow_nonneg hc0.le 3))
  exact le_of_not_gt (no_large hn ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) (hA P (le_max_left _ _)) hB hv hu hc)

lemma real_to_pow {p : Quad} {M : ℝ} (hv : Valid n p) (hM : M ≤ 11/3)
    (hd : (p.d:ℝ) ≤ (p.c:ℝ)^M) : p.d^3 ≤ p.c^11 := by
  have hc : (1:ℝ) ≤ p.c := by exact_mod_cast (show 1 ≤ p.c by have := hv.c_three; omega)
  have h0 : (0:ℝ) ≤ p.d := by exact_mod_cast (show 0 ≤ p.d by have := hv.d_four; omega)
  have h := pow_le_pow_left₀ h0 (hd.trans (Real.rpow_le_rpow_of_exponent_le hc hM)) 3
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hc),
    show (11/3:ℝ)*(↑(3:ℕ)) = ((11:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
  exact_mod_cast h

end Dn.Growing
end

/-! Source module Dn.GrowingHigh -/
section
namespace Dn.Growing
open Descent.Pell
set_option maxHeartbeats 2600000
variable {n p c s d x z q y t r K T w e B P M : ℤ}

lemma recover4 (hs : s^2=p*c+n) :
    n^4*z=(n^2+8*p*c*(p*c+n))*W p c s x z 4+
      4*c*s*(n+2*p*c)*U p c s x z 4 := by
  have hh := congrArg Prod.snd (inverse_run hs (x,z) 2)
  rw [← reduce_even hs (x,z) 2] at hh
  let v := reduce p c s (x,z) 4
  change (step n p c s (step n p c s v)).2=n^4*z at hh
  change n^4*z=(n^2+8*p*c*(p*c+n))*v.2+4*c*s*(n+2*p*c)*v.1
  dsimp only [step] at hh
  linear_combination -hh+4*c*p*v.2*hs

def Q (n : ℤ) := n^4*(L n+|n^3|)+n^2

lemma high_error (hn : ¬Square n) (hp : 0 < p) (hpc : p<c)
    (hs : s^2=p*c+n) (hc : 4*|n| < c)
    (hcd : c < d) (hd : c^3 ≤ d) (hc1 : C n (n^2) 1 < c)
    (hu : d^3 ≤ c^11)
    (hs0 : 0 ≤ s) (hx0 : 0 ≤ x) (hz0 : 0 ≤ z)
    (hx : x^2=p*d+n) (hz : z^2=c*d+n)
    (he : Small n c w e) (hf : High n p c s x z w e) :
    ∃ R : ℤ, R^2 ≤ Q n*c ∧ n^4*z=n^2*w+4*c*n*(p*w+R)+8*p*c^2*R := by
  have hn0 := nonsquare_ne_zero hn
  have hc0 : 0 < c := by omega
  have hc2 : c^2 ≤ c^3 := pow_le_pow_right₀ (by omega) (by decide)
  have hc3 : 1 ≤ c^3 := by have : 0<c^3 := (by positivity); omega
  have kL := L_pos hn0
  have hu' : d ≤ c^4 := by
    by_contra! hh
    have hh' := pow_lt_pow_left₀ hh (by positivity) (show (3:ℕ) ≠ 0 by decide)
    linarith only [hu,hh',pow_le_pow_right₀ (show 1 ≤ c by omega) (show 11 ≤ 12 by decide)]
  let f := E n p c s x z d
  have hne : f 2 ≠ 0 := even_seed_nonzero hn hs hx hz 1
  have h12 := (two_steps hn0 hp hpc hs hc hcd hd hc1 hs0 hx0 hz0 hx hz (L:=L n) rfl hne).1
  change |f 2| * (p*c)^2 ≤ L n*d at h12
  have h2 : (W p c s x z 2)^2 ≤ (L n+|n^3|)*c^3 := by
    have hh := (seed_squares hs hx hz 2).2
    change (W p c s x z 2)^2=c*f 2+n^3 at hh
    apply le_of_mul_le_mul_left _ hc0
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self (f 2)) (sq_nonneg c),
      mul_le_mul_of_nonneg_left (show 1 ≤ p^2 by nlinarith only [hp])
        (show 0 ≤ |f 2| * c^2 by positivity),
      h12,mul_le_mul_of_nonneg_left hu' kL.le,
      mul_le_mul_of_nonneg_left hc3 (show 0 ≤ |n^3| *c by positivity),
      mul_le_mul_of_nonneg_left (le_abs_self (n^3)) hc0.le,
      congrArg (fun u : ℤ => c*u) hh]
  let R := p*w+s*U p c s x z 4
  have hR : 2*c*R = n^2*W p c s x z 2-n*w := by
    have hh := reverse_four (x:=x) (z:=z) hs
    rw [←hf.1] at hh
    unfold R
    linear_combination -hh
  refine ⟨R,?_,?_⟩
  · have hh := congrArg (fun u : ℤ => u^2) hR
    dsimp at hh
    have h3 : w^2 ≤ c^3 := by
      have hw : |w| ≤ c := by have := he.low; omega
      have hw' := pow_le_pow_left₀ (abs_nonneg _) hw 2
      rw [sq_abs] at hw'
      exact hw'.trans hc2
    unfold Q
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc0)
    linarith only [hh,sq_nonneg (n^2*W p c s x z 2+n*w),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ n^4 by positivity),
      mul_le_mul_of_nonneg_left h3 (sq_nonneg n),
      show 0 ≤ n^4*(L n+|n^3|)*c^3 by positivity,show 0 ≤ n^2*c^3 by positivity]
  · have hh := recover4 (x:=x) (z:=z) hs
    rw [←hf.1] at hh
    unfold R
    linear_combination hh

lemma both_high (hn : ¬Square n) (M : ℤ) (hm : 0 < M) :
    ∃ B : ℤ, BothHigh n M B := by
  have hn0 := nonsquare_ne_zero hn
  have hn1 := abs_pos.mpr hn0
  have hL := L_pos hn0
  have hD : 0 < D n := by unfold D; positivity
  let T := 8*n^2*M^3+8*Q n+2
  have hQ : 0 < Q n := by unfold Q; positivity
  have hT : 0 < T := by unfold T; positivity
  refine ⟨max (max (D n*T^3) (4*|n^5|)) (max (4*|n|) (C n (n^2) 1)),?_⟩
  intro a b c d s t x y z w e ha hab hbc hcd hbc' hbd hu hb hem
    hs ht hx hy hz hs0 ht0 hx0 hy0 hz0 he hfa hfb
  have hc0 : 0 < c := by omega
  have hd : c^3 ≤ d := by
    refine le_trans (b:=1*c^3) (by simp) ?_
    apply le_trans _ hbd.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    omega
  simp only [max_lt_iff] at hbc'
  obtain ⟨⟨hc1,hc2⟩,hc,hc3⟩ := hbc'
  obtain ⟨A,hA,hA'⟩ := high_error hn ha (hab.trans hbc) hs hc hcd hd hc3 hu hs0 hx0 hz0 hx hz he hfa
  obtain ⟨B,hB,hB'⟩ := high_error hn (ha.trans hab) hbc ht hc hcd hd hc3 hu ht0 hy0 hz0 hy hz he hfb
  have he0 := he.pos
  have hbig : T < e := by
    by_contra! h
    have ha' : 1 ≤ a^6 := by have : 0<a^6 := (by positivity); omega
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he0.le h 3) hD.le,
      mul_le_mul_of_nonneg_right ha' hc0.le,hc1,hfa.2.1]
  unfold T at hbig
  have hsm {v : ℤ} (hv : v^2 ≤ Q n*c) : 2*|v| < |w| := by
    by_contra! h
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [mul_pow,sq_abs,sq_abs] at h'
    have hT1 : 8*Q n +2 ≤ e := by
      linarith only [hbig,show 0 ≤ n^2*M^3 by positivity]
    linarith only [h',hv,mul_le_mul_of_nonneg_right hT1 hc0.le,
      he.sq,hc2,neg_le_abs (n^5),abs_nonneg (n^5),mul_pos hQ hc0]
  have hne : 0 < |w| := by have := hsm hA; have := abs_nonneg A; omega
  have hw : 2*|n| * M * |w| < c := by
    have hi : 8*n^2*M^2*e < c := by
      apply lt_of_mul_lt_mul_left _ hm.le
      linarith only [mul_lt_mul_of_pos_right hbig he0,hem,
        show e^2 ≤ e^3 by exact pow_le_pow_right₀ (by omega) (by decide),
        mul_pos hQ he0,he0]
    by_contra! h
    have hh := pow_le_pow_left₀ hc0.le h 2
    rw [mul_pow,mul_pow,mul_pow,sq_abs,sq_abs] at hh
    have hw2 : w^2 ≤ 2*c*e := by
      linarith only [he.sq,hc2,le_abs_self (n^5),
        mul_le_mul_of_nonneg_left (show 1 ≤ e by omega) hc0.le,hc0]
    linarith only [hh,mul_lt_mul_of_pos_right hi hc0,
      mul_le_mul_of_nonneg_left hw2 (show 0 ≤ n^2*M^2 by positivity)]
  let v := (b-a)*w + (B-A)
  have heq : n*v = c*(2*(a*A-b*B)) := by
    apply mul_left_cancel₀ (show 4*c ≠ 0 by omega)
    unfold v
    linear_combination hA'-hB'
  have hu1 : |B-A| < |w| := by
    linarith only [abs_sub B A,hsm hA,hsm hB]
  have hv : |v| ≤ 2*M*|w| := by
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos (sub_pos.mpr hab)]
    linarith only [hu1,mul_le_mul_of_nonneg_right (show b-a+1 ≤ 2*M by omega) hne.le]
  have hnz : v ≠ 0 := by
    intro h
    have h1 : (b-a)*w= -(B-A) := by unfold v at h; linarith only [h]
    have h2 := le_mul_of_one_le_left hne.le (Int.one_le_abs (show b-a ≠ 0 by omega))
    rw [←abs_mul,h1,abs_neg] at h2
    exact hu1.not_le h2
  have hle := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hn0 hnz))
    ((dvd_abs _ _).mpr (show c ∣ n*v from ⟨_,heq⟩))
  rw [abs_mul] at hle
  linarith only [hle,hw,mul_le_mul_of_nonneg_left hv hn1.le]

end Dn.Growing
end

/-! Source module Dn.GrowingEven -/
section
/-!
Two even steps in the reduction through exponent 11/3. If one index is
four, the common seed grows. Applying the cubic gap to the scaled
quadruple bounds the cube of the larger of b and the seed by a constant
times c, without any lower threshold on a.
-/
namespace Dn.Growing
set_option maxHeartbeats 1200000
variable {n a b c d p r s t x y z w e : ℤ}

private def gapK (n : ℤ) := 3000*|n^9|^4*n^4
private def seedCut (n : ℤ) := max (2000*|n^9|^5) (n^4*|n^5|)

private theorem distinct_large (hn : n ≠ 0) (he : seedCut n < e)
    (hu : ∃ u : ℤ, u^2=p*e+n^5) : e ≠ n^4*p := by
  rcases lt_or_ge |n^5| p with hp|hp
  · exact distinct hn hp hu
  have hh : n^4*p ≤ n^4*|n^5| := mul_le_mul_of_nonneg_left hp (by positivity)
  exact (hh.trans_lt ((le_max_right _ _).trans_lt he)).ne'

private theorem gap_max (hn : ¬Square n) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : r^2=a*b+n) (hs : s^2=a*c+n) (ht : t^2=b*c+n)
    (he : Small n c w e) (hlarge : seedCut n < e)
    (hu : ∃ u : ℤ, u^2=a*e+n^5) (hv : ∃ v : ℤ, v^2=b*e+n^5) :
    (max b e)^3 ≤ gapK n*c := by
  have hn0 := nonsquare_ne_zero hn
  have hN : 0<n^4 := by positivity
  have hN1 : 1 ≤ n^4 := by omega
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hnb := le_mul_of_one_le_left hb.le hN1
  have hnc := le_mul_of_one_le_left hc.le hN1
  have h1 := mul_lt_mul_of_pos_left hab hN
  have h2 := mul_lt_mul_of_pos_left hbc hN
  have h3 := distinct_large hn0 hlarge hu
  have h4 := distinct_large hn0 hlarge hv
  have h5 := right_sq hu
  have h6 := right_sq hv
  have h7 := right_sq (show ∃ v : ℤ, v^2=c*e+n^5 from ⟨w,he.sq⟩)
  have he' : 2000*|n^9|^5 < e := (le_max_left _ _).trans_lt hlarge
  rw [mul_comm (n^4*c) e] at h7
  rw [gapK,mul_assoc (3000*|n^9|^4)]
  rcases lt_or_gt_of_ne h4 with h|h
  · refine (pow_le_pow_left₀ (hb.le.trans (le_max_left _ _)) (max_le hnb h.le) 3).trans ?_
    rcases lt_or_gt_of_ne h3 with h'|h'
    · rw [mul_comm (n^4*a) e] at h5
      rw [mul_comm (n^4*b) e] at h6
      exact sorted_gap (twist hn) he.pos h' h1 h2 (he'.trans h) h5 h6
        (left_sq hr) h7 (left_sq hs) (left_sq ht)
    · rw [mul_comm (n^4*b) e] at h6
      exact sorted_gap (twist hn) (mul_pos hN ha) h' h h2 (he'.trans h) h5 (left_sq hr)
        h6 (left_sq hs) h7 (left_sq ht)
  · rw [max_eq_right (hnb.trans h.le)]
    exact sorted_gap (twist hn) (mul_pos hN ha) h1 h (he.lt.trans_le hnc) he'
      (left_sq hr) h5 h6 (left_sq hs) (left_sq ht) h7

private theorem high_seed (hn : n ≠ 0) (hp : 0 < p) (hc : 0 < c)
    (hc' : D n * seedCut n ^ 3 < c) (he : Small n c w e)
    (hh : High n p c s x z w e) : seedCut n < e := by
  have hL := L_pos hn
  have hD : 0 ≤ D n := by unfold D; positivity
  have hp' : 1 ≤ p^6 := one_le_pow₀ (show 1 ≤ p by omega)
  have h := (le_mul_of_one_le_left hc.le hp').trans hh.2.1
  by_contra! hl
  exact hc'.not_le (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.pos.le hl 3) hD))

private theorem no_low (hp : 0 < p) (hc : 0 < c) (hb : p ≤ b)
    (he : 0 < e) (hg : (max b e)^3 ≤ gapK n*c) (hd : H n * gapK n * c^3 < d)
    (hl : Low n p c s x z d w e) : False := by
  have hH : 0 < H n := by unfold H; positivity
  have hu : p^2*e ≤ gapK n*c := by
    refine le_trans ?_ hg
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hp.le (hb.trans (le_max_left _ _)) 2)
      (le_max_right _ _) he.le (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ H n*c^2 by positivity),hd,hl.2]

theorem even_case_from {n : ℤ} (hn : ¬Square n)
    (hh : ∀ M : ℤ, 0 < M → ∃ B : ℤ, BothHigh n M B) :
    ∃ B : ℤ, EvenCase n B := by
  have hn0 := nonsquare_ne_zero hn
  have hL := L_pos hn0
  have hK : 0 < gapK n := by unfold gapK; positivity
  have hD : 0 < D n := by unfold D; positivity
  let M := max (gapK n) (D n * gapK n)
  have hM : 0 < M := hK.trans_le (le_max_left _ _)
  obtain ⟨B,hB⟩ := hh M hM
  refine ⟨max B (max (D n * seedCut n ^ 3) (H n * gapK n)),?_⟩
  intro a b c d s t r x y z w e ha hab hbc hcd hc hd hd' hs ht hr hx hy hz
    hs0 ht0 hx0 hy0 hz0 he hu h1 hv h2
  have hb := ha.trans hab
  have hc0 := hb.trans hbc
  have hB' : B < c := (le_max_left _ _).trans_lt hc
  have hc' : D n * seedCut n ^ 3 < c := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hc
  have hdB : B*c^3 < d := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_lt hd
  have hdK : H n * gapK n * c^3 < d :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (show 0 ≤ c^3 by positivity)).trans_lt hd
  have hlarge : seedCut n < e := by
    rcases h1 with hl|hh'
    · rcases h2 with hl'|hh'
      · exact False.elim (same_two hn ha hab hbc hcd hs ht hr hx hy hz (hl.1.symm.trans hl'.1))
      · exact high_seed hn0 hb hc0 hc' he hh'
    · exact high_seed hn0 ha hc0 hc' he hh'
  have hg := gap_max hn ha hab hbc hr hs ht he hlarge hu hv
  have hh1 := h1.resolve_left (no_low ha hc0 hab.le he.pos hg hdK)
  have hh2 := h2.resolve_left (no_low hb hc0 le_rfl he.pos hg hdK)
  have he' : e^3 ≤ gapK n*c := (pow_le_pow_left₀ he.pos.le (le_max_right _ _) 3).trans hg
  have hbM : b ≤ M := by
    have hbb : b ≤ b^6 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ b by omega) (show 1 ≤ 6 by decide)
    refine hbb.trans (le_trans ?_ (le_max_right _ _))
    apply le_of_mul_le_mul_right _ hc0
    rw [mul_assoc]
    exact hh2.2.1.trans (mul_le_mul_of_nonneg_left he' hD.le)
  exact hB ha hab hbc hcd hB' hdB hd' hbM
    (he'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hc0.le))
    hs ht hx hy hz hs0 ht0 hx0 hy0 hz0 he hh1 hh2

theorem even_case {n : ℤ} (hn : ¬Square n) : ∃ B : ℤ, EvenCase n B :=
  even_case_from hn (both_high hn)

end Dn.Growing
end

/-! Source module Dn.GrowingMixed -/
section
/-! Exact obstruction for a third and fourth reduction.
The two coefficients I and V have bounded size and I*s is congruent to V
modulo the growing entry p. No choice of the sign of the fourth seed is needed.
-/
namespace Dn.Growing
set_option maxHeartbeats 650000
variable {n p c s x z q y t r w e P I h β : ℤ}

def R (n : ℤ) := 2*(O n+1)
def F (n : ℤ) := 8*|n| *R n + 10*n^2
def G (n : ℤ) := (|n| *F n + 4*|n| *(F n + 4*|n|)+3*n^2)*R n
def MixLimit (n : ℤ) := F n^2*|n| + G n^2 + G n

lemma Opos (hn : n ≠ 0) : 0 < O n := by
  have := L_pos hn
  unfold O cut
  positivity

lemma mixed_end
    (hn : ¬Square n) (hp : MixLimit n < p) (hq : 0<q) (hqp : q<p)
    (hc : 4*|n| < c) (hpc : p<c)
    (hs : s^2=p*c+n) (hs0 : 0 ≤ s)
    (ho : p^3 ≤ O n*c) (hb : |β|=1)
    (he : I*c=4*n*(p-q)*s+3*β*n^2-4*n*h)
    (hi : I=8*q*h-4*n*β*p) : False := by
  have hn0 := nonsquare_ne_zero hn
  have hp0 : 0<p := by omega
  have hc0 : 0<c := by omega
  have hN := abs_pos.mpr hn0
  have hO := Opos hn0
  have hR : 0 < R n := by unfold R; positivity
  have hF : 0 < F n := by unfold F; positivity
  have hG : 0 < G n := by unfold G; positivity
  have hc1 : c ≤ p*c := le_mul_of_one_le_left hc0.le (by omega)
  have hl : p*c ≤ 2*s^2 := by linarith only [hs,hc1,hc,neg_le_abs n,hN]
  have hs1 : 0 < s := by nlinarith only [hl,hs0,hc1,hc0]
  have hR' : 2*O n ≤ R n^2 := by unfold R; nlinarith only [hO,sq_nonneg (O n)]
  have hps : p*s ≤ R n*c := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by positivity) (show (2:ℕ) ≠ 0 by decide)
    have h2 : s^2 ≤ 2*p*c := by linarith only [hs,hc1,hc,le_abs_self n,hN]
    linarith only [hh,mul_le_mul_of_nonneg_right ho hc0.le,
      mul_le_mul_of_nonneg_left h2 (sq_nonneg p),
      mul_le_mul_of_nonneg_right hR' (sq_nonneg c)]
  have hp2 : p^2 ≤ R n*s := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by positivity) (show (2:ℕ) ≠ 0 by decide)
    linarith only [hh,mul_le_mul_of_nonneg_right ho hp0.le,
      mul_le_mul_of_nonneg_left hl hO.le,mul_le_mul_of_nonneg_right hR' (sq_nonneg s)]
  have he' : I*(n+2*q*c)=8*n*q*(p-q)*s-4*n^2*β*p+6*n^2*q*β := by
    linear_combination 2*q*he+n*hi
  have hI : |I| ≤ F n := by
    have hqc : c ≤ q*c := le_mul_of_one_le_left hc0.le (by omega)
    apply le_of_mul_le_mul_right _ (mul_pos hq hc0)
    calc
      _ ≤ |I*(n+2*q*c)| := by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact le_trans (by linarith only [hqc,hc,neg_le_abs n,hN]) (le_abs_self _)
      _ ≤ _ := by
        rw [he']
        refine le_trans (abs_add_le _ _) (le_trans (add_le_add_right (abs_sub _ _) _) ?_)
        simp only [abs_mul,hb,abs_of_pos hq,abs_of_pos hp0,abs_of_pos hs1,
          abs_of_pos (sub_pos.mpr hqp),abs_of_nonneg (sq_nonneg n)]
        norm_num
        unfold F
        linarith only [mul_le_mul_of_nonneg_left hps (show 0 ≤ |n| *q by positivity),
          mul_le_mul_of_nonneg_left (hpc.le.trans hqc) (sq_nonneg n),
          mul_le_mul_of_nonneg_left ((hqp.trans hpc).le.trans hqc) (sq_nonneg n),
          show 0 ≤ |n| *q^2*s by positivity]
  have hh : |h| ≤ (F n+4*|n|)*p := by
    have hx : |h| ≤ |I+4*n*β*p| := by
      rw [hi,sub_add_cancel,abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs (by omega))
    apply hx.trans
    refine le_trans (abs_add_le _ _) ?_
    simp only [abs_mul,hb,abs_of_pos hp0]
    norm_num
    linarith only [hI,le_mul_of_one_le_right hF.le (show 1 ≤ p by omega)]
  let V := I*s-4*n*p*(p-q)
  have hv : V*s=I*n+3*β*n^2*p-4*n*h*p := by
    unfold V
    linear_combination I*hs+p*he
  have hv' : |V| ≤ G n := by
    let Y := |n| *F n+4*|n| *(F n+4*|n|)+3*n^2
    have hy : 0<Y := by unfold Y; positivity
    apply le_of_mul_le_mul_right _ hs1
    change |V| * s ≤ Y*R n*s
    refine le_trans (b:=Y*p^2) ?_ (by linarith only [mul_le_mul_of_nonneg_left hp2 hy.le])
    rw [←abs_of_pos hs1,←abs_mul,hv]
    refine le_trans (abs_sub _ _) (le_trans (add_le_add_right (abs_add_le _ _) _) ?_)
    simp only [abs_mul,hb,abs_of_pos hp0,abs_of_nonneg (sq_nonneg n)]
    norm_num
    unfold Y
    linarith only [mul_le_mul_of_nonneg_right hI hN.le,
      mul_le_mul_of_nonneg_right hh (show 0 ≤ |n| *p by positivity),
      mul_le_mul_of_nonneg_left (show 1 ≤ p^2 by nlinarith only [hp0])
        (show 0 ≤ |n| * F n by positivity),
      mul_le_mul_of_nonneg_left (show p ≤ p^2 by nlinarith only [hp0]) (sq_nonneg n)]
  have hIN : I ≠ 0 := by
    intro hz
    unfold V at hv'
    rw [hz,zero_mul,zero_sub,abs_neg,abs_mul,abs_mul,abs_of_pos hp0] at hv'
    have h1 : p ≤ |4*n| *p :=
      le_mul_of_one_le_left hp0.le (Int.one_le_abs (by omega))
    have h2 := le_mul_of_one_le_right (show 0 ≤ |4*n| *p by positivity)
      (Int.one_le_abs (show p-q ≠ 0 by omega))
    unfold MixLimit at hp
    linarith only [h1,h2,hv',hp,sq_nonneg (G n),show 0 ≤ F n^2*|n| by positivity]
  apply Descent.polynomial_obstruction (D:=I) (t:=V) (q:=4*n*(p-q)) hn hIN hs
    (by unfold V; ring)
  refine lt_of_le_of_lt (abs_sub _ _) ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg I),abs_of_nonneg (sq_nonneg V)]
  have hI2 := pow_le_pow_left₀ (abs_nonneg I) hI 2
  have hV2 := pow_le_pow_left₀ (abs_nonneg V) hv' 2
  rw [sq_abs] at hI2 hV2
  unfold MixLimit at hp
  linarith only [hp,hG,hV2,mul_le_mul_of_nonneg_right hI2 hN.le]

theorem mixed_case (hn : ¬Square n) :
    ∃ A : ℤ, ∀ P : ℤ, A ≤ P → MixedCase n P := by
  refine ⟨max (MixLimit n) (D n*n^12*O n),?_⟩
  intro P hP p q c s t r x y z w e hp hq hpc _hqc hc hs ht hr hs0 he ho hp' hod hh
  have hn0 := nonsquare_ne_zero hn
  have hc0 : 0<c := by omega
  have hd : 0 < D n := by have := L_pos hn0; unfold D; positivity
  obtain ⟨hw4,hq6,hu4⟩ := hh
  obtain ⟨α,β,hα,hβ,hw,hw2,hu2⟩ := hod
  rw [he] at hq6 hu4
  have hqp : q < p := by
    have hu : q^6 ≤ D n*n^12*O n := by
      apply le_of_mul_le_mul_right _ hc0
      linarith only [hq6,mul_le_mul_of_nonneg_left ho (show 0 ≤ D n*n^12 by positivity)]
    have hu' : q ≤ q^6 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ q by omega) (show 1 ≤ 6 by decide)
    omega
  have he1 : n*z=(n+4*p*c)*α*s+β*(4*p*c+3*n)*c := by
    have ha := recover (x:=x) (z:=z) hs
    rw [hw2,hu2] at ha
    apply mul_left_cancel₀ hn0
    linear_combination ha+2*n*c*β*hs
  have hu : (U q c t y z 4)^2=(n^2*r)^2 := by
    rw [hu4,mul_pow,hr]; ring
  obtain ⟨γ,_,hγ⟩ := signs hu
  let v := γ*r
  have he2 : n^2*z=(n^2+8*q*c*(q*c+n))*α*s+4*c*t*(n+2*q*c)*v := by
    have hh := recover4 (x:=y) (z:=z) ht
    rw [←hw4,hw,hγ] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 hn0)
    unfold v
    linear_combination hh
  have hb : |α*β|=1 := by
    have h1 : (α*β)^2=1 := by rw [mul_pow,hα,hβ]; norm_num
    nlinarith only [h1,sq_abs (α*β),abs_nonneg (α*β)]
  let h := q*s+α*t*v
  let I := 8*q*h-4*n*(α*β)*p
  apply mixed_end (I:=I) (h:=h) hn (by omega) hq hqp hc hpc hs hs0 ho hb _ rfl
  apply mul_left_cancel₀ hc0.ne'
  unfold I h
  linear_combination α*n*he1-α*he2-(8*q^2*c^2+8*n*q*c-4*n*p*c)*s*hα

end Dn.Growing
end

/-! Source module Dn.ElevenThirds -/
section
namespace Dn

theorem finite_pow_eleven {n : ℤ} (hn : ¬Square n) :
    {p : Quad | Valid n p ∧ p.d^3 ≤ p.c^11}.Finite :=
  Growing.finite_pow_of_cases hn (Growing.mixed_case hn) (Growing.even_case hn)

theorem finite_eleven_thirds {n : ℤ} (hn : ¬Square n) {M : ℝ} (hm : M ≤ 11/3) :
    {p : Quad | Valid n p ∧ (p.d:ℝ) ≤ (p.c:ℝ)^M}.Finite :=
  (finite_pow_eleven hn).subset fun _ h => ⟨h.1,Growing.real_to_pow h.1 hm h.2⟩

end Dn
end

/-! Source module Dn.Window -/
section
/-! Selection of the regular-triple subsequence in §4. -/
noncomputable section
namespace Dn
open Filter Set Topology

structure RegWindow (n : ℤ) where
  a : ℕ → ℤ
  b : ℕ → ℤ
  c : ℕ → ℤ
  d : ℕ → ℤ
  r : ℕ → ℤ
  m : ℕ
  k₀ : ℝ
  B : ℝ
  hm : 2 ≤ m
  hk : k₀ ∈ Set.Icc (0:ℝ) 1
  hB : 0 < B
  hv : ∀ i, Valid n ⟨a i,b i,c i,d i⟩
  hr : ∀ i, 0 ≤ r i ∧ r i ^ 2 = a i * b i + n ∧ c i = a i + b i + 2 * r i
  hb : Tendsto b atTop atTop
  hlo : Tendsto (fun i => (b i:ℝ)^(m-1) / Real.sqrt ((d i:ℝ) / a i)) atTop (𝓝 0)
  hhi : ∀ i, Real.sqrt ((d i:ℝ) / a i) ≤ B * (b i:ℝ)^m
  hlim : Tendsto (fun i => Real.sqrt ((a i:ℝ) / b i)) atTop (𝓝 k₀)
  L : ℝ
  hL : Tendsto (fun i => Real.sqrt ((d i:ℝ) / a i) / (b i:ℝ)^m) atTop (𝓝 L)

end Dn
end
end

/-! Source module Dn.RegBase -/
section
/-! Regular triples. Radical coordinates on a window and their exact identities. -/
noncomputable section
namespace Dn.RegWindow
open Filter Topology RegularForms RegularForms.Series

variable {n : ℤ} (s : RegWindow n) (i : ℕ)

def u : ℝ := Real.sqrt (s.a i)
def v : ℝ := Real.sqrt (s.b i)
def w : ℝ := Real.sqrt (s.c i)
def D : ℝ := Real.sqrt (s.d i)
def R : ℝ := s.D i / s.u i
def k : ℝ := s.u i / s.v i
def W : ℝ := s.w i / s.v i
def t : ℝ := s.w i - s.v i
def q : ℝ := s.w i + s.v i
def H : ℤ := s.b i + s.r i
def ell : ℝ := s.v i * s.w i
def E : ℝ := s.H i - s.ell i
def J : ℝ := s.H i + s.ell i
def U : ℝ := (s.a i:ℝ) / s.ell i

def x : ℤ := |(s.hv i).sad.choose|
def y : ℤ := |(s.hv i).sbd.choose|
def z : ℤ := |(s.hv i).scd.choose|

theorem a1 : (1:ℝ) ≤ s.a i := by
  exact_mod_cast (show (1:ℤ) ≤ s.a i from (s.hv i).pos)
theorem ab : (s.a i:ℝ) < s.b i := by exact_mod_cast (show s.a i < s.b i from (s.hv i).ab)
theorem bc : (s.b i:ℝ) < s.c i := by exact_mod_cast (show s.b i < s.c i from (s.hv i).bc)
theorem cd : (s.c i:ℝ) < s.d i := by exact_mod_cast (show s.c i < s.d i from (s.hv i).cd)
theorem ap : (0:ℝ) < s.a i := lt_of_lt_of_le zero_lt_one (s.a1 i)
theorem bp : (0:ℝ) < s.b i := (s.ap i).trans (s.ab i)
theorem cp : (0:ℝ) < s.c i := (s.bp i).trans (s.bc i)
theorem dp : (0:ℝ) < s.d i := (s.cp i).trans (s.cd i)
theorem up : 0 < s.u i := Real.sqrt_pos.2 (s.ap i)
theorem vp : 0 < s.v i := Real.sqrt_pos.2 (s.bp i)
theorem wp : 0 < s.w i := Real.sqrt_pos.2 (s.cp i)
theorem Dp : 0 < s.D i := Real.sqrt_pos.2 (s.dp i)
theorem Rp : 0 < s.R i := div_pos (s.Dp i) (s.up i)
theorem kp : 0 < s.k i := div_pos (s.up i) (s.vp i)
theorem Wp : 0 < s.W i := div_pos (s.wp i) (s.vp i)
theorem ep : 0 < s.ell i := mul_pos (s.vp i) (s.wp i)
theorem tp : 0 < s.t i := sub_pos.2 (Real.sqrt_lt_sqrt (s.bp i).le (s.bc i))
theorem u2 : s.u i ^ 2 = s.a i := Real.sq_sqrt (s.ap i).le
theorem v2 : s.v i ^ 2 = s.b i := Real.sq_sqrt (s.bp i).le
theorem w2 : s.w i ^ 2 = s.c i := Real.sq_sqrt (s.cp i).le
theorem D2 : s.D i ^ 2 = s.d i := Real.sq_sqrt (s.dp i).le
theorem x2 : (s.x i:ℝ) ^ 2 = (s.a i:ℝ)*s.d i + n := by
  exact_mod_cast (show s.x i ^ 2 = s.a i*s.d i+n by rw [x,sq_abs]; exact (s.hv i).sad.choose_spec)
theorem y2 : (s.y i:ℝ) ^ 2 = (s.b i:ℝ)*s.d i + n := by
  exact_mod_cast (show s.y i ^ 2 = s.b i*s.d i+n by rw [y,sq_abs]; exact (s.hv i).sbd.choose_spec)
theorem z2 : (s.z i:ℝ) ^ 2 = (s.c i:ℝ)*s.d i + n := by
  exact_mod_cast (show s.z i ^ 2 = s.c i*s.d i+n by rw [z,sq_abs]; exact (s.hv i).scd.choose_spec)

theorem data_reg :
    s.E i * s.J i = n ∧ s.t i ^ 2 = s.a i + 2*s.E i ∧
    s.t i * s.q i = (s.c i:ℝ) - s.b i := by
  unfold E J ell H t q
  push_cast
  exact regular_data (by exact_mod_cast (s.hr i).2.1) (by exact_mod_cast (s.hr i).2.2)
    (s.v2 i) (s.w2 i)

theorem geJ : (s.b i:ℝ) ≤ s.J i := by
  have hr : (0:ℝ) ≤ s.r i := by exact_mod_cast (s.hr i).1
  unfold J H
  push_cast
  linarith only [s.ep i,hr]
theorem Jp : 0 < s.J i := (s.bp i).trans_le (s.geJ i)
theorem ene (hn : (n:ℝ) ≠ 0) : s.E i ≠ 0 :=
  left_ne_zero_of_mul (by rw [(s.data_reg i).1]; exact hn)
theorem ell_eq : s.ell i = s.W i * s.b i := by
  have := s.vp i
  rw [W,ell,←s.v2 i]; field_simp; ring
theorem xnn : (0:ℝ) ≤ s.x i := by exact_mod_cast (show 0 ≤ s.x i from abs_nonneg _)
theorem ynn : (0:ℝ) ≤ s.y i := by exact_mod_cast (show 0 ≤ s.y i from abs_nonneg _)
theorem znn : (0:ℝ) ≤ s.z i := by exact_mod_cast (show 0 ≤ s.z i from abs_nonneg _)

def x₀ : ℝ := s.x i / (s.u i*s.D i)
def y₀ : ℝ := s.y i / (s.v i*s.D i)
def z₀ : ℝ := s.z i / (s.w i*s.D i)
def dx : ℝ := s.x i - s.z i / s.w i * s.u i
def dy : ℝ := s.y i - s.z i / s.w i * s.v i
def AX : ℝ := 2*s.R i*s.a i*s.dx i/n
def AY : ℝ := 2*s.R i*s.ell i*s.dy i/n

set_option maxHeartbeats 800000 in
theorem AX_id (hn : (n:ℝ) ≠ 0) :
    s.AX i * (s.x₀ i + s.z₀ i) = 2*(1 - (s.k i/s.W i)^2) := by
  have hu := s.up i
  have hv := s.vp i
  have hw := s.wp i
  have hd := s.Dp i
  unfold AX R dx x₀ z₀ k W
  rw [←s.u2 i]
  have hx := s.x2 i
  have hz := s.z2 i
  rw [←s.u2 i] at hx
  rw [←s.w2 i] at hz
  field_simp
  linear_combination 2*(s.D i)^2*(s.u i)^2*(s.w i)^4*hx - 2*(s.D i)^2*(s.u i)^4*(s.w i)^2*hz

set_option maxHeartbeats 800000 in
theorem AY_id (hn : (n:ℝ) ≠ 0) :
    s.AY i * (s.y₀ i + s.z₀ i) = 2*(s.t i/s.u i)*(s.q i/s.w i) := by
  have hu := s.up i
  have hv := s.vp i
  have hw := s.wp i
  have hd := s.Dp i
  unfold AY R dy y₀ z₀ ell t q
  have hy := s.y2 i
  have hz := s.z2 i
  rw [←s.v2 i] at hy
  rw [←s.w2 i] at hz
  field_simp
  linear_combination 2*(s.D i)^2*s.u i*s.v i*(s.w i)^4*hy - 2*(s.D i)^2*s.u i*(s.v i)^3*(s.w i)^2*hz

end Dn.RegWindow
end
end

/-! Source module Dn.RegLimits -/
section
/-! Regular windows. Limits of the ratios of radicals, and the two normalized errors. -/
noncomputable section
namespace Dn.RegWindow
open Filter Topology RegularForms RegularForms.Series

abbrev Lim (f : ℕ → ℝ) (x : ℝ) := Tendsto f atTop (𝓝 x)

theorem lc (x : ℝ) : Lim (fun _ => x) x := tendsto_const_nhds

theorem sqrt_one {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : Lim (fun i => f i ^ 2) 1) : Lim f 1 := by
  have hh := h.sqrt
  rw [Real.sqrt_one] at hh
  exact hh.congr' (Eventually.of_forall fun i => Real.sqrt_sq (hf i))

theorem of_product {f g h : ℕ → ℝ} {a b : ℝ} (hg : Lim g a) (hh : Lim h b)
    (ha : a ≠ 0) (he : ∀ i, f i * g i = h i) : Lim f (b/a) := by
  refine (hh.div hg ha).congr' ?_
  filter_upwards [hg.eventually (isOpen_ne.mem_nhds ha)] with i hi
  exact (div_eq_iff hi).2 (he i).symm

variable {n : ℤ} (s : RegWindow n)

def W₀ : ℝ := 1+s.k₀
def Q₀ : ℝ := 1+1/s.W₀
def U₀ : ℝ := s.k₀^2 / s.W₀
def R₀ : ℝ := s.L / s.W₀^s.m

theorem W₀p : 0 < s.W₀ := by unfold W₀; linarith only [s.hk.1]
theorem Q₀p : 0 < s.Q₀ := by have := s.W₀p; unfold Q₀; positivity
theorem U₀nn : 0 ≤ s.U₀ := div_nonneg (sq_nonneg _) s.W₀p.le
theorem U₀ub : s.U₀ ≤ 1/2 := by
  rw [U₀,div_le_iff₀ s.W₀p,W₀]
  nlinarith only [s.hk.1,s.hk.2]

theorem b_top : Tendsto (fun i => (s.b i:ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro B
  obtain ⟨z,hz⟩ := exists_int_gt B
  filter_upwards [s.hb.eventually (eventually_ge_atTop z)] with i hi
  exact hz.le.trans (by exact_mod_cast hi)

theorem v_top : Tendsto s.v atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro B
  filter_upwards [s.b_top.eventually (eventually_ge_atTop (B^2))] with i hi
  change B^2 ≤ (s.b i:ℝ) at hi
  nlinarith only [s.v2 i,s.vp i,hi]

theorem uv_lim : Lim (fun i => 1/(s.u i*s.v i)) 0 := by
  refine (lc 1).div_atTop (tendsto_atTop_mono ?_ s.v_top)
  intro i
  exact le_mul_of_one_le_left (s.vp i).le (by nlinarith only [s.up i,s.u2 i,s.a1 i])

theorem ell_top : Tendsto s.ell atTop atTop := by
  refine tendsto_atTop_mono ?_ s.b_top
  intro i
  rw [←s.v2,ell,sq]
  exact mul_le_mul_of_nonneg_left (sub_pos.mp (s.tp i)).le (s.vp i).le

theorem J_top : Tendsto s.J atTop atTop := tendsto_atTop_mono s.geJ s.b_top

theorem E_lim : Lim s.E 0 := by
  refine ((lc n).div_atTop s.J_top).congr' ?_
  exact Eventually.of_forall fun i => (div_eq_iff (s.Jp i).ne').2 (s.data_reg i).1.symm

theorem E_a_lim : Lim (fun i => s.E i / s.a i) 0 := by
  have h : Tendsto (fun i => s.J i * s.a i) atTop atTop :=
    tendsto_atTop_mono (fun i => le_mul_of_one_le_right (s.Jp i).le (s.a1 i)) s.J_top
  refine ((lc n).div_atTop h).congr' ?_
  filter_upwards with i
  rw [← div_div, (div_eq_iff (s.Jp i).ne').2 (s.data_reg i).1.symm]

theorem E_ell_lim : Lim (fun i => s.E i/s.ell i) 0 := s.E_lim.div_atTop s.ell_top

theorem J_lim : Lim (fun i => s.J i / s.ell i) 2 := by
  have hh := (lc 2).add s.E_ell_lim
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards with i
  have := s.ep i
  rw [E,J]
  field_simp
  ring

theorem E_mul_lim : Lim (fun i => s.E i*s.ell i) (n/2:ℝ) := by
  refine of_product s.J_lim (lc n) (by norm_num) ?_
  intro i
  have := s.ep i
  rw [←(s.data_reg i).1]
  field_simp; ring

theorem tu_lim : Lim (fun i => s.t i/s.u i) 1 := by
  refine sqrt_one (fun i => (div_pos (s.tp i) (s.up i)).le) ?_
  have h := (lc 1).add (s.E_a_lim.const_mul 2)
  rw [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards with i
  rw [div_pow,(s.data_reg i).2.1,s.u2]
  have := s.ap i
  field_simp

theorem k_lim : Lim s.k s.k₀ := by
  refine s.hlim.congr' ?_
  exact Eventually.of_forall fun i => Real.sqrt_div (s.ap i).le _

theorem W_lim : Lim s.W s.W₀ := by
  have h := (lc 1).add (s.tu_lim.mul s.k_lim)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards with i
  have hu := s.up i
  have hv := s.vp i
  unfold t k W
  field_simp

theorem U_lim : Lim s.U s.U₀ := by
  refine ((s.k_lim.pow 2).div s.W_lim s.W₀p.ne').congr' ?_
  filter_upwards with i
  change s.k i ^ 2 / s.W i = s.U i
  rw [k,W,U,ell,div_pow,s.u2]
  have hv := s.vp i
  have hw := s.wp i
  field_simp; ring

theorem qw_lim : Lim (fun i => s.q i/s.w i) s.Q₀ := by
  refine ((lc 1).add ((lc 1).div s.W_lim s.W₀p.ne')).congr' ?_
  filter_upwards with i
  change 1 + 1/s.W i = s.q i/s.w i
  have hv := s.vp i
  have hw := s.wp i
  unfold W q
  field_simp

theorem R_lim : Lim (fun i => s.R i/s.ell i^s.m) s.R₀ := by
  refine (s.hL.div (s.W_lim.pow s.m) (pow_ne_zero _ s.W₀p.ne')).congr' ?_
  filter_upwards with i
  dsimp only [Pi.div_apply]
  rw [Real.sqrt_div (s.dp i).le,s.ell_eq,mul_pow,mul_comm,div_div]
  rfl

theorem lo_lim : Lim (fun i => s.ell i^(s.m-1) / s.R i) 0 := by
  have h := (s.W_lim.pow (s.m-1)).mul s.hlo
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards with i
  rw [Real.sqrt_div (s.dp i).le,s.ell_eq,mul_pow,←mul_div_assoc]
  rfl

private theorem root_lim {g x : ℕ → ℝ} (hg : ∀ i, (1:ℝ) ≤ g i ^ 2)
    (hp : ∀ i, 0 < g i) (hx : ∀ i, 0 ≤ x i)
    (he : ∀ i, x i ^ 2 = g i ^ 2 * s.d i + n) :
    Lim (fun i => x i/(g i*s.D i)) 1 := by
  have hd : Tendsto (fun i => g i ^ 2 * s.d i) atTop atTop := by
    refine tendsto_atTop_mono ?_ s.b_top
    intro i
    exact ((s.bc i).trans (s.cd i)).le.trans (le_mul_of_one_le_left (s.dp i).le (hg i))
  refine sqrt_one (fun i => div_nonneg (hx i) (mul_pos (hp i) (s.Dp i)).le) ?_
  have hh := (lc 1).add ((lc n).div_atTop hd)
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards with i
  rw [div_pow,mul_pow,s.D2,he i]
  have hp' := hp i
  have hd' := s.dp i
  field_simp

theorem x_lim : Lim s.x₀ 1 :=
  s.root_lim (g:=s.u) (x:=fun i => s.x i) (fun i => by rw [s.u2]; exact s.a1 i)
    s.up s.xnn (fun i => by rw [s.u2]; exact s.x2 i)
theorem y_lim : Lim s.y₀ 1 :=
  s.root_lim (g:=s.v) (x:=fun i => s.y i) (fun i => by rw [s.v2]; exact (s.a1 i).trans (s.ab i).le)
    s.vp s.ynn (fun i => by rw [s.v2]; exact s.y2 i)
theorem z_lim : Lim s.z₀ 1 :=
  s.root_lim (g:=s.w) (x:=fun i => s.z i)
    (fun i => by rw [s.w2]; exact (s.a1 i).trans ((s.ab i).trans (s.bc i)).le)
    s.wp s.znn (fun i => by rw [s.w2]; exact s.z2 i)

theorem AX_lim (hn : (n:ℝ) ≠ 0) : Lim s.AX (1 - (s.k₀/s.W₀)^2) := by
  have h := ((lc 1).sub ((s.k_lim.div s.W_lim s.W₀p.ne').pow 2)).const_mul 2
  have hl := of_product (f:=s.AX) (s.x_lim.add s.z_lim) h (by norm_num) (fun i => s.AX_id i hn)
  norm_num at hl
  exact hl
theorem AY_lim (hn : (n:ℝ) ≠ 0) : Lim s.AY s.Q₀ := by
  have h := (s.tu_lim.const_mul 2).mul s.qw_lim
  have hl := of_product (f:=s.AY) (s.y_lim.add s.z_lim) h (by norm_num) (fun i => s.AY_id i hn)
  norm_num at hl
  exact hl

end Dn.RegWindow
end
end

/-! Source module Dn.RegCoeffs -/
section
/-!
The integral forms and their errors on a regular window. For the plus sign we
divide the coefficient by an extra k = u/v. The limiting formula remains
valid when k tends to zero.
-/
noncomputable section
namespace Dn.RegWindow
open Filter Topology RegularForms RegularForms.Series

set_option maxHeartbeats 800000
variable {n : ℤ} (s : RegWindow n) (i : ℕ)

def β (s : RegWindow n) (sg : ℤ) (j i : ℕ) : ℝ :=
  (coeff (s.b i) (s.c i) (s.H i) sg j).1

def σ (s : RegWindow n) (sg : ℤ) (j i : ℕ) : ℤ :=
  star (s.b i) (s.c i) (s.H i) (s.y i) (s.z i) sg j

def bt (s : RegWindow n) (j i : ℕ) := s.β (-1) j i / s.ell i ^ j
def bq (s : RegWindow n) (j i : ℕ) := s.β 1 j i / (s.ell i ^ j * s.k i)

theorem β_id (sg : ℤ) (j : ℕ) : 2*s.v i*s.β sg j i =
    (s.w i+sg*s.v i)*s.E i^j - (s.w i-sg*s.v i)*s.J i^j :=
  coeff_first (s.v2 i) (s.w2 i) (s.H i) sg j

theorem σ_id (sg : ℤ) (j : ℕ) :
    (s.σ sg j i:ℝ) = s.z i/s.w i * ((s.w i+sg*s.v i)*s.E i^j) + s.β sg j i * s.dy i := by
  have he : s.β sg j i*s.v i + (coeff (s.b i) (s.c i) (s.H i) sg j).2*s.w i =
      (s.w i+sg*s.v i)*s.E i^j := coeff_eval (s.v2 i) (s.w2 i) (s.H i) sg j
  rw [←he,σ,RegularForms.star]
  push_cast
  unfold β dy
  have hw := s.wp i
  field_simp
  ring

theorem bt_id (j : ℕ) : s.bt j i =
    ((s.W i-1)*(s.E i/s.ell i)^j - (s.W i+1)*(s.J i/s.ell i)^j)/2 := by
  have h := s.β_id i (-1) j
  push_cast at h
  have hv := s.vp i
  have he := s.ep i
  rw [bt,W,div_pow,div_pow]
  field_simp
  linear_combination (s.ell i)^j * h

theorem bq_id (j : ℕ) : s.bq (j+1) i =
    ((s.q i/s.w i) * (1/(s.u i*s.v i)) * s.E i * (s.E i/s.ell i)^j -
     (s.t i/s.u i) * (s.J i/s.ell i)^(j+1))/2 := by
  have h := s.β_id i 1 (j+1)
  push_cast at h
  have hv := s.vp i
  have hu := s.up i
  have hw := s.wp i
  have he := s.ep i
  rw [bq,k,q,t,div_pow,div_pow]
  field_simp
  rw [pow_succ,ell]
  linear_combination (s.v i*s.w i)^(j+1) * (s.v i*s.w i)^(j+1) * (s.u i)^2 * h

theorem bt_lim (j : ℕ) (hj : 0 < j) : Lim (s.bt j) (-(s.W₀+1)*2^j/2) := by
  have h := (((s.W_lim.sub (lc 1)).mul (s.E_ell_lim.pow j)).sub
    ((s.W_lim.add (lc 1)).mul (s.J_lim.pow j))).div (lc 2) (by norm_num)
  rw [zero_pow hj.ne',mul_zero,zero_sub,←neg_mul] at h
  exact h.congr' (Eventually.of_forall fun i => (s.bt_id i j).symm)

theorem bq_lim (j : ℕ) : Lim (s.bq (j+1)) (-(2:ℝ)^j) := by
  have h := ((((s.qw_lim.mul s.uv_lim).mul s.E_lim).mul (s.E_ell_lim.pow j)).sub
    (s.tu_lim.mul (s.J_lim.pow (j+1)))).div (lc 2) (by norm_num)
  rw [mul_zero,zero_mul,one_mul,zero_sub,pow_succ,neg_div,mul_div_cancel_right₀ _ (by norm_num)] at h
  exact h.congr' (Eventually.of_forall fun i => (s.bq_id i j).symm)

def Lint (s : RegWindow n) (j i : ℕ) : ℤ :=
  RegularForms.L (s.a i) (s.b i) (s.c i) (s.H i) (s.x i) (s.y i) (s.z i) j
def Gint (s : RegWindow n) (j i : ℕ) : ℤ :=
  RegularForms.G (s.a i) (s.b i) (s.c i) (s.H i) (s.x i) (s.y i) (s.z i) j

def Lr (s : RegWindow n) (j i : ℕ) : ℝ := s.Lint j i / (2:ℝ)^j
def Lt (s : RegWindow n) (j i : ℕ) : ℝ := trunc (s.a i) (s.t i) (s.u i) (s.E i) j
def δ (s : RegWindow n) (j i : ℕ) : ℝ := s.Lr j i - s.z i / s.w i * s.Lt j i
def A (s : RegWindow n) (j i : ℕ) : ℝ := 2*s.R i*s.ell i*s.δ j i / (n*s.ell i^j)

theorem bin_real (j : ℕ) : (bin j:ℝ) / 2^j = e j := by
  unfold bin e C
  push_cast
  rw [div_pow]
  ring

theorem Lr_rec (j : ℕ) :
    s.Lr (j+1) i = s.a i * s.Lr j i + e (j+1) * s.σ (-1) (j+1) i := by
  unfold Lr Lint σ
  rw [RegularForms.L,←bin_real]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem δ_zero : s.δ 0 i = -s.dx i - s.dy i := by
  unfold δ Lr Lint Lt dx dy t
  rw [RegularForms.L,trunc]
  push_cast
  have hw := s.wp i
  field_simp
  ring

theorem δ_rec (j : ℕ) :
    s.δ (j+1) i = s.a i * s.δ j i + e (j+1) * s.β (-1) (j+1) i * s.dy i := by
  unfold δ Lt
  rw [s.Lr_rec,trunc,s.σ_id]
  unfold t
  push_cast
  ring

theorem A_one (hn : (n:ℝ) ≠ 0) :
    s.A 1 i = -s.AX i + (e 1*s.bt 1 i - s.U i)*s.AY i := by
  rw [A,s.δ_rec,s.δ_zero,AX,AY,bt,U]
  have he := s.ep i
  field_simp
  ring

theorem A_rec (hn : (n:ℝ) ≠ 0) (j : ℕ) :
    s.A (j+1) i = s.U i * s.A j i + e (j+1)*s.bt (j+1) i*s.AY i := by
  rw [A,A,s.δ_rec,AY,bt,U,pow_succ]
  have he := s.ep i
  field_simp
  ring

end Dn.RegWindow
end
end

/-! Source module Dn.RegNormal -/
section
/-!
Regular triples. Two normalized limits share a single unknown scalar X₀.
The increasing index is fixed on the chosen window. All limits below are
ordinary real sequence limits, including at the endpoints k₀=0,1.
-/
noncomputable section
namespace Dn.RegWindow
open Filter Topology RegularForms RegularForms.Series
set_option maxHeartbeats 1500000
variable {n : ℤ} (s : RegWindow n)

private theorem A_one_const :
    -(1-(s.k₀/s.W₀)^2) + (e 1 * (-(s.W₀+1)*2^1/2) - s.U₀) * s.Q₀ = 3 := by
  have he : e 1 = -1 := by norm_num [e,C,Nat.choose]
  rw [he,U₀,Q₀,W₀]
  have hw : (0:ℝ) < 1+s.k₀ := s.W₀p
  field_simp
  ring

private theorem A_rec_const (j : ℕ) :
    s.U₀*((-1)^j*T s.U₀ (j+1)) + e (j+2)*(-(s.W₀+1)*2^(j+2)/2)*s.Q₀ =
      (-1)^(j+1)*T s.U₀ (j+2) := by
  have hh : (s.W₀+1)*s.Q₀/2 = 2+s.U₀/2 := by
    unfold Q₀ U₀ W₀
    have hw : (0:ℝ) < 1+s.k₀ := s.W₀p
    field_simp
    ring
  rw [T,←hh,e,div_pow,pow_succ (-1:ℝ) (j+1),pow_succ (-1:ℝ) j]
  field_simp
  ring

theorem A_lim (hn : (n:ℝ) ≠ 0) (j : ℕ) :
    Lim (s.A (j+1)) ((-1)^j * T s.U₀ (j+1)) := by
  induction j with
  | zero =>
    have h := (s.AX_lim hn).neg.add ((((s.bt_lim 1 (by decide)).const_mul (e 1)).sub
      s.U_lim).mul (s.AY_lim hn))
    rw [s.A_one_const] at h
    rw [pow_zero,one_mul,T]
    exact h.congr' (Eventually.of_forall fun i => (s.A_one i hn).symm)
  | succ j ih =>
    have h := (s.U_lim.mul ih).add
      (((s.bt_lim (j+2) (by omega)).const_mul (e (j+2))).mul (s.AY_lim hn))
    rw [s.A_rec_const j] at h
    exact h.congr' (Eventually.of_forall fun i => (s.A_rec i hn (j+1)).symm)

def LF (i : ℕ) : ℝ := s.a i * s.Lt s.m i / (s.u i * s.E i ^ (s.m+1))
def X (i : ℕ) : ℝ := 2/n * s.z₀ i * (s.E i * s.ell i) ^ (s.m+1) * (s.R i/s.ell i^s.m) ^ 2
def X₀ : ℝ := 2/n * ((n:ℝ)/2) ^ (s.m+1) * s.R₀ ^ 2

def NL (i : ℕ) : ℝ := 2*s.R i*s.ell i*s.Lr s.m i / (n*s.ell i^s.m)
def NQ (i : ℕ) : ℝ := 2*s.R i*s.σ 1 (s.m+1) i / (n*s.ell i^s.m*s.k i)

theorem LF_lim (hn : (n:ℝ) ≠ 0) : Lim s.LF (-e (s.m+1)) :=
  trunc_limit (fun i => (s.a i:ℝ)) s.t s.u s.E
    (Eventually.of_forall fun i => (s.ap i).ne')
    (Eventually.of_forall fun i => (s.up i).ne')
    (Eventually.of_forall fun i => s.ene i hn)
    (Eventually.of_forall fun i => ⟨s.u2 i,(s.data_reg i).2.1⟩)
    s.E_a_lim s.tu_lim s.m

theorem X_lim : Lim s.X s.X₀ := by
  have h := ((s.z_lim.const_mul (2/n:ℝ)).mul (s.E_mul_lim.pow (s.m+1))).mul (s.R_lim.pow 2)
  rw [mul_one] at h
  exact h

theorem NL_id (hn : (n:ℝ) ≠ 0) (i : ℕ) :
    s.NL i = s.A s.m i + s.X i * s.LF i := by
  have hu := s.up i
  have hw := s.wp i
  have hd := s.Dp i
  have hl := s.ep i
  have he := s.ene i hn
  unfold NL A δ X LF z₀ R
  rw [←s.u2 i,mul_pow,div_pow,pow_succ (s.ell i)]
  field_simp
  ring

theorem NQ_id (hn : (n:ℝ) ≠ 0) (i : ℕ) :
    s.NQ i = s.bq (s.m+1) i * s.AY i + s.X i * (s.q i/s.w i) := by
  have hu := s.up i
  have hv := s.vp i
  have hw := s.wp i
  have hd := s.Dp i
  have hl := s.ep i
  unfold NQ bq AY X z₀ R k q
  rw [s.σ_id,mul_pow,div_pow,pow_succ (s.ell i)]
  push_cast
  field_simp
  rw [ell]
  ring

theorem NL_lim (hn : (n:ℝ) ≠ 0) :
    Lim s.NL ((-1:ℝ)^(s.m-1) * T s.U₀ s.m + s.X₀*(-e (s.m+1))) := by
  have h := s.A_lim hn (s.m-1)
  have hm := s.hm
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s.m)] at h
  exact (h.add (s.X_lim.mul (s.LF_lim hn))).congr'
    (Eventually.of_forall fun i => (s.NL_id hn i).symm)

theorem NQ_lim (hn : (n:ℝ) ≠ 0) :
    Lim s.NQ (-(2:ℝ)^s.m*s.Q₀ + s.X₀*s.Q₀) :=
  (((s.bq_lim s.m).mul (s.AY_lim hn)).add (s.X_lim.mul s.qw_lim)).congr'
    (Eventually.of_forall fun i => (s.NQ_id hn i).symm)

end Dn.RegWindow
end
end

/-! Source module Dn.Selection -/
section
/-! Compactness and the selection of a fixed integer window in §4. -/
noncomputable section
namespace Dn
open Filter Set Topology

theorem unbounded_c_of_infinite {n : ℤ} {M : ℕ} {S : Set Quad} (hs : S ⊆ slice n M)
    (hi : S.Infinite) : ∃ s : ℕ → Quad, (∀ i, s i ∈ S) ∧ Tendsto (fun i => (s i).c) atTop atTop := by
  have he (i : ℕ) : ∃ q ∈ S, (i:ℤ) < q.c := by
    by_contra! h
    exact hi (finite_if_c_bounded hs ⟨i,h⟩)
  choose s hv hc using he
  exact ⟨s,hv,tendsto_atTop_mono (fun i => (hc i).le) tendsto_natCast_atTop_atTop⟩

theorem Regular.bound {n : ℤ} {q : Quad} (hr : Regular n q) (h : Valid n q) :
    q.c ≤ (4+2*|n|)*q.b := by
  obtain ⟨r,hp,he,hc⟩ := hr
  have ha := h.pos
  have hb := h.ab
  have h1 : 1 ≤ q.b := by omega
  have h0 := abs_nonneg n
  have hbt := mul_le_mul_of_nonneg_right hb.le (show 0 ≤ q.b by omega)
  have h2 := le_mul_of_one_le_right (abs_nonneg n) h1
  have hl : r ≤ q.b+|n| := by
    by_contra! hgt
    have := mul_self_lt_mul_self (by omega : 0 ≤ q.b + |n|) hgt
    nlinarith [le_abs_self n]
  linarith

theorem select_window (b R : ℕ → ℝ) (hb : ∀ i, 1 ≤ b i)
    (hmin : ∀ B : ℝ, 0 < B → ∀ᶠ i in atTop, B*b i < R i)
    (hmax : ∃ (M : ℕ) (B : ℝ), 0 < B ∧ ∀ i, R i ≤ B*(b i)^M) :
    ∃ (m : ℕ) (B : ℝ) (φ : ℕ → ℕ), 2 ≤ m ∧ 0 < B ∧ StrictMono φ ∧
      (∀ i, R (φ i) ≤ B*(b (φ i))^m) ∧
      Tendsto (fun i => (b (φ i))^(m-1) / R (φ i)) atTop (𝓝 0) := by
  classical
  let P (m : ℕ) := ∃ B : ℝ, 0 < B ∧ ∃ᶠ i in atTop, R i ≤ B*(b i)^m
  have ex : ∃ m, P m := by
    obtain ⟨M,B,hp,h⟩ := hmax
    exact ⟨M,B,hp,(Eventually.of_forall h).frequently⟩
  let m := Nat.find ex
  obtain ⟨B,hp,hfr⟩ : P m := Nat.find_spec ex
  have hm : 2 ≤ m := by
    by_contra! hm
    obtain ⟨i,h₁,h₂⟩ := (hfr.and_eventually (hmin B hp)).exists
    have hs := pow_le_pow_right₀ (hb i) (show m ≤ 1 by omega)
    rw [pow_one] at hs
    exact h₂.not_le (h₁.trans (mul_le_mul_of_nonneg_left hs hp.le))
  have hl : ¬P (m-1) := Nat.find_min ex (show m-1 < m by omega)
  have ht : Tendsto (fun i => R i / (b i)^(m-1)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro D
    have h : ¬ ∃ᶠ i in atTop, R i ≤ max D 1*(b i)^(m-1) :=
      fun h => hl ⟨max D 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),h⟩
    filter_upwards [not_frequently.mp h] with i hi
    have hb' := zero_lt_one.trans_le (hb i)
    exact (le_max_left D 1).trans ((le_div_iff₀ (pow_pos hb' _)).mpr (not_le.mp hi).le)
  obtain ⟨φ,hφ,hp'⟩ := extraction_of_frequently_atTop hfr
  refine ⟨m,B,φ,hm,hp,hφ,hp',?_⟩
  simpa only [Function.comp_def,inv_div] using (tendsto_inv_atTop_zero.comp ht).comp hφ.tendsto_atTop

private theorem scale_gap {n : ℤ} (hn : ¬Square n) {p : Quad} (hv : Valid n p)
    (hc : 2000*|n|^5 < p.c) (B : ℝ) (hB : 0 < B)
    (hl : (3000*|n|^4:ℤ) * B^2 < (p.c:ℝ)) :
    B * p.b < Real.sqrt ((p.d:ℝ) / p.a) := by
  have ha := hv.pos
  have hb := ha.trans hv.ab
  have hbc := hv.bc
  have hc' := hb.trans hbc
  have ht : (0:ℝ) < p.c := by exact_mod_cast hc'
  have ha' : (0:ℝ) < p.a := by exact_mod_cast ha
  have hb' : (0:ℝ) < p.b := by exact_mod_cast hb
  have hw : (p.a:ℝ) * (p.c:ℝ)^3 ≤ ((3000*|n|^4:ℤ) : ℝ) * p.d := by
    have hr := cubic_gap hn hv hc
    exact_mod_cast (mul_le_mul_of_nonneg_right (show p.a ≤ p.a^2 by nlinarith)
      (pow_nonneg hc'.le 3)).trans hr
  have hbc' : (p.b:ℝ) ≤ p.c := by exact_mod_cast hbc.le
  let G : ℝ := ((3000*|n|^4:ℤ) : ℝ)
  have hg : 0 ≤ G := by unfold G; positivity
  by_contra! h
  have hu := (div_le_iff₀ ha').mp (Real.sqrt_le_iff.mp h).2
  have hh : (p.a:ℝ) * (p.c:ℝ)^3 < (p.a:ℝ) * (p.c:ℝ)^3 := calc
    _ ≤ G * p.d := hw
    _ ≤ G * ((B * p.b)^2 * p.a) := mul_le_mul_of_nonneg_left hu hg
    _ ≤ G * ((B * p.c)^2 * p.a) := by gcongr
    _ = G * B^2 * (p.a * (p.c:ℝ)^2) := by ring
    _ < (p.c:ℝ) * (p.a * (p.c:ℝ)^2) := mul_lt_mul_of_pos_right hl (by positivity)
    _ = _ := by ring
  exact lt_irrefl _ hh

private theorem scale_upper {n : ℤ} {p : Quad} {M : ℕ} (h : p ∈ slice n M)
    (hr : Regular n p) :
    Real.sqrt ((p.d:ℝ) / p.a) ≤ ((4+2*|n|:ℤ) : ℝ)^M * (p.b:ℝ)^M := by
  have hc := h.1.c_three
  have ha := h.1.pos
  have hd := h.1.d_four
  have ha' : 1 ≤ (p.a:ℝ) := by exact_mod_cast (show 1 ≤ p.a by omega)
  have hd' : 1 ≤ (p.d:ℝ) := by exact_mod_cast (show 1 ≤ p.d by omega)
  apply le_trans (b := (p.d:ℝ))
  · exact Real.sqrt_le_iff.mpr ⟨by linarith,(div_le_self (by linarith) ha').trans (by nlinarith)⟩
  rw [← mul_pow]
  exact_mod_cast h.2.trans (pow_le_pow_left₀ (by omega : 0 ≤ p.c) (hr.bound h.1) M)

theorem reg_window {n : ℤ} (hn : ¬Square n) (M : ℕ)
    (hin : {q ∈ slice n M | Regular n q}.Infinite) : Nonempty (RegWindow n) := by
  obtain ⟨s,h,hc⟩ := unbounded_c_of_infinite (show {q ∈ slice n M | Regular n q} ⊆ slice n M
    from fun _ h => h.1) hin
  have hv (i : ℕ) : Valid n (s i) := (h i).1.1
  have hr (i : ℕ) : Regular n (s i) := (h i).2
  choose r he using fun i => hr i
  let R (i : ℕ) := Real.sqrt (((s i).d:ℝ) / (s i).a)
  let b (i : ℕ) := ((s i).b : ℝ)
  let k (i : ℕ) := Real.sqrt (((s i).a:ℝ) / (s i).b)
  have hb (i : ℕ) : 1 ≤ b i := by
    have := (hv i).pos.trans (hv i).ab
    unfold b
    exact_mod_cast (show 1 ≤ (s i).b by omega)
  have hmin (B : ℝ) (hp : 0 < B) : ∀ᶠ i in atTop, B*b i < R i := by
    have ht : Tendsto (fun i => ((s i).c:ℝ)) atTop atTop := tendsto_intCast_atTop_atTop.comp hc
    filter_upwards [hc.eventually (eventually_gt_atTop (2000*|n|^5)),
      ht.eventually (eventually_gt_atTop (((3000*|n|^4:ℤ):ℝ)*B^2))] with i hi hj
    exact scale_gap hn (hv i) hi B hp hj
  have ht : Tendsto (fun i => (s i).b) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [hc.eventually (eventually_ge_atTop ((4+2*|n|)*N))] with i hi
    exact le_of_mul_le_mul_left (hi.trans ((hr i).bound (hv i))) (by positivity)
  obtain ⟨m,B,φ,hm,hB,hφ,hhi,hlo⟩ :=
    select_window b R hb hmin ⟨M,_,by positivity,fun i => scale_upper (h i).1 (hr i)⟩
  let g (j : ℕ) := (k (φ j), R (φ j) / b (φ j)^m)
  have hg (j : ℕ) : g j ∈ (Icc 0 1 ×ˢ Icc 0 B : Set (ℝ × ℝ)) := by
    have hp : (0:ℝ) < (s (φ j)).b := zero_lt_one.trans_le (hb _)
    have hp' : 0 < b (φ j) := hp
    refine ⟨⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩,div_nonneg (Real.sqrt_nonneg _)
      (pow_nonneg hp'.le m), (div_le_iff₀ (pow_pos hp' _)).mpr (hhi j)⟩
    rw [div_le_iff₀ hp,one_mul]
    exact_mod_cast (hv (φ j)).ab.le
  obtain ⟨p,hp,ψ,hψ,hp'⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hg
  let f := φ ∘ ψ
  exact ⟨⟨fun i => (s (f i)).a,fun i => (s (f i)).b,fun i => (s (f i)).c,
    fun i => (s (f i)).d,r ∘ f,m,p.1,B,hm,hp.1,hB,fun i => hv (f i),fun i => he (f i),
    ht.comp (hφ.comp hψ).tendsto_atTop,hlo.comp hψ.tendsto_atTop,fun i => hhi (ψ i),
    (continuous_fst.tendsto p).comp hp',p.2,(continuous_snd.tendsto p).comp hp'⟩⟩
end Dn
end
end

/-! Source module Dn.RegFinite -/
section
/-!
The regular case of Theorem 7. First the integer L must vanish. Its leading
coefficient then excludes a zero limiting value of R/(vw)^m. This permits a
second integrality argument via a G − (c−b) L, avoiding a separate asymptotic
expansion of G. The two limiting equations contradict the binomial gap.
-/
noncomputable section
namespace Dn
namespace RegWindow
open Filter Topology RegularForms RegularForms.Series
set_option maxHeartbeats 1000000

theorem int_vanish {f : ℕ → ℤ} (h : Lim (fun i => (f i:ℝ)) 0) :
    ∀ᶠ i in atTop, f i = 0 := by
  filter_upwards [h.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))]
    with i hi
  have hh : -1 < f i ∧ f i < 1 := by
    exact_mod_cast (show (-1:ℝ)<f i ∧ (f i:ℝ)<1 from hi)
  omega

theorem zero_limit {f : ℕ → ℝ} {a : ℝ} (h : Lim f a) (hz : ∀ᶠ i in atTop, f i = 0) : a = 0 :=
  tendsto_nhds_unique h ((lc 0).congr' (EventuallyEq.symm hz))

variable {n : ℤ} (s : RegWindow n)

theorem Lint_id (hn : (n:ℝ) ≠ 0) (i : ℕ) :
    (s.Lint s.m i:ℝ) = 2^s.m * (n/2:ℝ) * s.NL i * (s.ell i^(s.m-1) / s.R i) := by
  have hr := s.Rp i
  have he := s.ep i
  have hm := s.hm
  unfold NL Lr
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ s.m)]
  rw [pow_succ (s.ell i)]
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

theorem Lint_zero (hn : (n:ℝ) ≠ 0) : ∀ᶠ i in atTop, s.Lint s.m i = 0 := by
  have h := ((s.NL_lim hn).const_mul (2^s.m * (n/2:ℝ))).mul s.lo_lim
  rw [mul_zero] at h
  exact int_vanish (h.congr' (Eventually.of_forall fun i => (s.Lint_id hn i).symm))

theorem first_eq (hn : (n:ℝ) ≠ 0) :
    (-1:ℝ)^(s.m-1) * T s.U₀ s.m + s.X₀*(-e (s.m+1)) = 0 := by
  refine zero_limit (s.NL_lim hn) ?_
  filter_upwards [s.Lint_zero hn] with i hi
  simp [NL,Lr,hi]

theorem separated_strict : RegularForms.B s.m < T s.U₀ s.m := by
  have hp := C_pos s.m
  exact sub_pos.mp (lt_of_lt_of_le (by positivity)
    (separated s.U₀nn s.U₀ub s.m s.hm))

theorem R₀_ne (hn : (n:ℝ) ≠ 0) : s.R₀ ≠ 0 := by
  intro hz
  have h := s.first_eq hn
  have ht := (B_pos s.m).trans s.separated_strict
  have hx : s.X₀ = 0 := by simp [X₀,hz]
  rw [hx,zero_mul,add_zero] at h
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) ht.ne') h

theorem σ_div_id (hn : (n:ℝ) ≠ 0) (i : ℕ) :
    (s.σ 1 (s.m+1) i:ℝ) / s.a i = (n/2:ℝ) * s.NQ i * (1/(s.u i*s.v i)) /
      (s.R i / s.ell i^s.m) := by
  have hr := s.Rp i
  have he := s.ep i
  have hu := s.up i
  have hv := s.vp i
  unfold NQ k
  rw [← s.u2]
  field_simp
  ring

theorem σ_div_lim (hn : (n:ℝ) ≠ 0) : Lim (fun i => (s.σ 1 (s.m+1) i:ℝ) / s.a i) 0 := by
  have h := (((s.NQ_lim hn).const_mul (n/2:ℝ)).mul s.uv_lim).div s.R_lim (s.R₀_ne hn)
  rw [mul_zero,zero_div] at h
  exact h.congr' (Eventually.of_forall fun i => (s.σ_div_id hn i).symm)

theorem comb_id (i : ℕ) (hl : s.Lint s.m i = 0) :
    s.a i * s.Gint (s.m-1) i = -2 * bin s.m * s.σ 1 (s.m+1) i := by
  have hr := (s.hr i).2.2
  have ha : s.a i = s.b i+s.c i-2*s.H i := by unfold H; omega
  have h := combination ha (s.x i) (s.y i) (s.z i) (s.m-1)
  have hm := s.hm
  rw [show s.m-1+2=s.m+1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ s.m)] at h
  unfold Lint at hl
  rw [hl,mul_zero,sub_zero] at h
  exact h

theorem Gint_zero (hn : (n:ℝ) ≠ 0) : ∀ᶠ i in atTop, s.Gint (s.m-1) i = 0 := by
  have h := (s.σ_div_lim hn).const_mul (-2 * (bin s.m:ℝ))
  rw [mul_zero] at h
  refine int_vanish (h.congr' ?_)
  filter_upwards [s.Lint_zero hn] with i hi
  rw [← mul_div_assoc,div_eq_iff (s.ap i).ne',mul_comm _ (s.a i:ℝ)]
  exact_mod_cast (s.comb_id i hi).symm

theorem σ_zero (hn : (n:ℝ) ≠ 0) : ∀ᶠ i in atTop, s.σ 1 (s.m+1) i = 0 := by
  filter_upwards [s.Lint_zero hn,s.Gint_zero hn] with i hl hg
  have h := s.comb_id i hl
  rw [hg,mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (by decide) (bin_ne_zero _))

theorem second_eq (hn : (n:ℝ) ≠ 0) : s.X₀ = (2:ℝ)^s.m := by
  have h : -(2:ℝ)^s.m*s.Q₀ + s.X₀*s.Q₀ = 0 := by
    refine zero_limit (s.NQ_lim hn) ?_
    filter_upwards [s.σ_zero hn] with i hi
    simp [NQ,hi]
  apply mul_right_cancel₀ s.Q₀p.ne'
  linarith only [h]

theorem e_scaled (j : ℕ) : (2:ℝ)^j * (-e (j+1)) = (-1:ℝ)^j * RegularForms.B j := by
  have h := leading_constant j
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,show 2*j=j*2 by omega,pow_mul,pow_succ (2:ℝ)] at h
  field_simp at h
  apply mul_left_cancel₀ (show (2:ℝ)^j ≠ 0 by positivity)
  linear_combination (1/2:ℝ) * h

include s in
theorem impossible (hn : (n:ℝ) ≠ 0) : False := by
  have h := s.first_eq hn
  have hm := s.hm
  rw [s.second_eq hn,e_scaled] at h
  have he : (-1:ℝ)^s.m = (-1:ℝ)^(s.m-1) * (-1) := by
    rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ s.m)]
  rw [he] at h
  have hz : (-1:ℝ)^(s.m-1) * (T s.U₀ s.m - RegularForms.B s.m) = 0 := by linarith only [h]
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) (sub_pos.mpr s.separated_strict).ne') hz

end RegWindow

/-- Theorem 7, regular case, for every fixed polynomial exponent. -/
theorem finite_regular {n : ℤ} (hn : ¬Square n) (M : ℕ) :
    {q ∈ slice n M | Regular n q}.Finite := by
  by_contra h
  obtain ⟨s⟩ := reg_window hn M h
  exact s.impossible (by exact_mod_cast nonsquare_ne_zero hn)

end Dn
end
end

/-! Source module Dn.Exponent -/
section
/-! A polynomial dependence on the cubic multiplier gives a fixed
improvement in the real exponent. All rounding is carried out in ℤ. -/
namespace Dn
open Set

theorem round_multiplier {D : ℕ} (hD : 0 < D) {c : ℤ} (hc : 3 ≤ c) :
    ∃ K : ℤ, 0 < K ∧ (c:ℝ)^(1/(D:ℝ)) ≤ (K:ℝ)^2 ∧
      (3 < K → K^D < c) := by
  have he : ∃ k : ℕ, c ≤ (k:ℤ)^(2*D) := by
    refine ⟨c.toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    simpa only [pow_one] using (pow_le_pow_right₀ (show 1 ≤ c by omega)
      (show 1 ≤ 2*D by omega))
  let k := Nat.find he
  have h : c ≤ (k:ℤ)^(2*D) := Nat.find_spec he
  have hp : 0 < k := by
    by_contra! h0
    rw [show k = 0 by omega, Nat.cast_zero,zero_pow (by omega : 2*D ≠ 0)] at h
    omega
  have hc' : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  refine ⟨k,by omega,?_,?_⟩
  · apply (pow_le_pow_iff_left₀ (by positivity) (sq_nonneg _) hD.ne').mp
    rw [← Real.rpow_mul_natCast hc'.le,one_div,inv_mul_cancel₀ (by positivity : (D:ℝ) ≠ 0),
      Real.rpow_one,← pow_mul]
    exact_mod_cast h
  · intro hm
    have hu : (↑(k-1:ℕ) : ℤ)^(2*D) < c := lt_of_not_ge
      (Nat.find_min he (show k-1 < k by omega))
    rw [pow_mul,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at hu
    exact (pow_le_pow_left₀ (by positivity) (show (k:ℤ) ≤ ((k:ℤ)-1)^2 by nlinarith) D).trans_lt hu

def CubicEstimate (n : ℤ) (D : ℕ) : Prop :=
  ∀ (K : ℤ) (p : Quad), 0 < K → Valid n p → p.d ≤ K^2*p.c^3 →
    p.c ≤ (max (max 3000 |n|) K)^D

theorem exponent_c_bound {n : ℤ} {D : ℕ} (hD : 0 < D) (bound : CubicEstimate n D)
    {p : Quad} (hv : Valid n p) {M : ℝ} (hm : M ≤ 3+1/(D:ℝ))
    (hd : (p.d:ℝ) ≤ (p.c:ℝ)^M) : p.c ≤ (max 3000 |n|)^D := by
  have hc := hv.c_three
  obtain ⟨K,hK,hs,hh⟩ := round_multiplier hD hc
  have hp : (1:ℝ) ≤ p.c := by exact_mod_cast (show 1 ≤ p.c by omega)
  have hc' := zero_lt_one.trans_le hp
  have hd' := hd.trans (Real.rpow_le_rpow_of_exponent_le hp hm)
  rw [Real.rpow_add hc',mul_comm,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hd'
  have hu : p.d ≤ K^2*p.c^3 := by
    exact_mod_cast hd'.trans (mul_le_mul_of_nonneg_right hs (pow_nonneg hc'.le 3))
  have top := bound K p hK hv hu
  rcases le_total K (max 3000 |n|) with h|h
  · rwa [max_eq_left h] at top
  rw [max_eq_right h] at top
  exact False.elim ((hh (by omega)).not_le top)

theorem exponent_range {n : ℤ} {D : ℕ} (hD : 0 < D) (bound : CubicEstimate n D)
    {M : ℝ} (hm : M ≤ 3+1/(D:ℝ)) :
    {p : Quad | Valid n p ∧ (p.d:ℝ) ≤ (p.c:ℝ)^M}.Finite := by
  let C := (max 3000 |n|)^D
  have hf : {p : Quad | Valid n p ∧ (p.d:ℝ) ≤ (p.c:ℝ)^M} ⊆ slice n 4 := by
    rintro p ⟨hv,hd⟩
    have hr : 1 ≤ (D:ℝ) := by exact_mod_cast hD
    have hl := one_div_le_one_div_of_le zero_lt_one hr
    have hm' : M ≤ ((4:ℕ):ℝ) := by norm_num at hl hm ⊢; linarith
    have hp : (1:ℝ) ≤ p.c := by exact_mod_cast (show 1 ≤ p.c by have := hv.c_three; omega)
    have hu := hd.trans (Real.rpow_le_rpow_of_exponent_le hp hm')
    rw [Real.rpow_natCast] at hu
    exact ⟨hv,by exact_mod_cast hu⟩
  exact finite_if_c_bounded hf ⟨C,fun _ h => exponent_c_bound hD bound h.1 hm h.2⟩
end Dn
end

/-! Source module Dn.FixedBounds -/
section
/-! Polynomial cost bookkeeping for a moving cubic window. The base R controls
the nonsquare shift, the multiplier K, and the small numerical constants. -/

namespace Dn.Fixed

structure Cap (R : ℤ) (x : ℤ) (i : ℕ) : Prop where
  base : 3000 ≤ R
  le : |x| ≤ R^i

namespace Cap

variable {R x y : ℤ} {i j : ℕ}

theorem upper (h : Cap R x i) : x ≤ R^i := (le_abs_self x).trans h.le

theorem large (h : Cap R x i) : 1 ≤ R := by have := h.base; omega

theorem lit (hr : 3000 ≤ R) {x : ℤ} (hx : |x| ≤ 3000) : Cap R x 1 :=
  ⟨hr,by rw [pow_one]; exact hx.trans hr⟩

theorem var (hr : 3000 ≤ R) {x : ℤ} (hx : |x| ≤ R) : Cap R x 1 :=
  ⟨hr,by rw [pow_one]; exact hx⟩

theorem bounded (hr : 3000 ≤ R) {x : ℤ} (hx : 0 ≤ x) (h : x ≤ R^i) : Cap R x i :=
  ⟨hr,by rwa [abs_of_nonneg hx]⟩

theorem weaken (h : Cap R x i) (hp : i ≤ j) : Cap R x j :=
  ⟨h.base,h.le.trans (pow_le_pow_right₀ h.large hp)⟩

theorem neg (h : Cap R x i) : Cap R (-x) i :=
  ⟨h.base,by rw [abs_neg]; exact h.le⟩

theorem mag (h : Cap R x i) : Cap R |x| i :=
  ⟨h.base,by rw [abs_abs]; exact h.le⟩

theorem mul (h : Cap R x i) (g : Cap R y j) : Cap R (x*y) (i+j) := by
  refine ⟨h.base,?_⟩
  rw [abs_mul,pow_add]
  exact mul_le_mul h.le g.le (abs_nonneg _) ((abs_nonneg _).trans h.le)

theorem pow (h : Cap R x i) (k : ℕ) : Cap R (x^k) (i*k) := by
  refine ⟨h.base,?_⟩
  rw [abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h.le _

theorem add (h : Cap R x i) (g : Cap R y j) : Cap R (x+y) (max i j + 1) := by
  have hh := (h.weaken (le_max_left i j)).le
  have gg := (g.weaken (le_max_right i j)).le
  refine ⟨h.base, (abs_add_le x y).trans ?_⟩
  rw [pow_succ]
  have h2 : (2 : ℤ) ≤ R := by have := h.base; omega
  linarith only [hh,gg,mul_le_mul_of_nonneg_left h2 ((abs_nonneg _).trans hh)]

theorem sub (h : Cap R x i) (g : Cap R y j) : Cap R (x-y) (max i j + 1) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem mx (h : Cap R x i) (g : Cap R y j) : Cap R (max x y) (max i j) := by
  rcases le_total x y with hxy|hyx
  · rw [max_eq_right hxy]
    exact g.weaken (le_max_right _ _)
  · rw [max_eq_left hyx]
    exact h.weaken (le_max_left _ _)

theorem abs_le (h : Cap R x i) (g : |y| ≤ x) : Cap R y i := ⟨h.base,g.trans h.upper⟩

theorem down (h : Cap R x i) (hy : 0 ≤ y) (g : y ≤ x) : Cap R y i :=
  h.abs_le (by rwa [abs_of_nonneg hy])

theorem sq_le (h : Cap R x i) (hy : y^2 ≤ x) (hh : i ≤ j*2) : Cap R y j := by
  refine ⟨h.base,?_⟩
  by_contra! hbig
  have h0 := h.large
  have hgt := pow_lt_pow_left₀ hbig (pow_nonneg (by omega) _) (show (2:ℕ) ≠ 0 by decide)
  rw [← pow_mul,sq_abs] at hgt
  exact hgt.not_le (hy.trans (h.weaken hh).upper)

end Cap

end Dn.Fixed
end

/-! Source module Dn.FixedLarge -/
section
/-! Explicit bounds on the second entry in a moving cubic window. -/

namespace Dn.Fixed
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

private theorem forbidden {R a n l S : ℤ} (hn : n ≠ 0) (pa : Cap R a 4)
    (pn : Cap R n 1) (pl : Cap R l 18) (hs : R^46 < |S|)
    (he : (4*S^2-n+4*a*S-2*(S+l)*S)^2*a =
       4*(a*(S+l)+n)*((S+l)*(S^2-n)+a*n)) : False := by
  let A := 16*a^2-16*a*l-4*n
  let B := 16*a^3-16*a^2*l-4*l*n
  let C := -12*a^2*n+12*a*l*n+4*n^2
  let D := 4*a*l^2*n-4*a^2*l*n+4*l*n^2-3*a*n^2
  have p3 := Cap.lit (x:=3) pa.base (by decide)
  have p4 := Cap.lit (x:=4) pa.base (by decide)
  have p12 := Cap.lit (x:=12) pa.base (by decide)
  have p16 := Cap.lit (x:=16) pa.base (by decide)
  have pA : Cap R A 25 :=
    ((p16.mul (pa.pow 2)).sub ((p16.mul pa).mul pl)).sub (p4.mul pn)
  have pB : Cap R B 29 :=
    ((p16.mul (pa.pow 3)).sub ((p16.mul (pa.pow 2)).mul pl)).sub ((p4.mul pl).mul pn)
  have pC : Cap R C 26 :=
    (((p12.neg.mul (pa.pow 2)).mul pn).add (((p12.mul pa).mul pl).mul pn)).add
      (p4.mul (pn.pow 2))
  have pD : Cap R D 45 :=
    (((((p4.mul pa).mul (pl.pow 2)).mul pn).sub (((p4.mul (pa.pow 2)).mul pl).mul pn)).add
      ((p4.mul pl).mul (pn.pow 2))).sub ((p3.mul pa).mul (pn.pow 2))
  have hm : A*S^3+B*S^2+C*S+D=0 := by
    unfold A B C D
    linear_combination he
  have hl : |A|+|B|+|C|+|D| ≤ R^46 :=
    (((pA.mag.add pB.mag).add pC.mag).add pD.mag).upper
  obtain ⟨hA,hB⟩ := Dn.Cubic.poly3 A B C D S (hl.trans_lt hs) hm
  unfold A at hA
  unfold B at hB
  have hal : 4*(a-l)*n=0 := by linear_combination hB - a*hA
  have h0 := show a=l by linarith only [(mul_eq_zero.mp hal).resolve_right hn]
  subst l
  exact hn (by linarith only [hA])

private theorem poly_cap {R a n S b : ℤ} (ha : 0 < a) (hn : n ≠ 0)
    (pa : Cap R a 4) (pn : Cap R n 1) (hb : 0 < b) (hbl : b ≤ 2*S^2)
    (he : (4*S^2-n+4*a*S-2*b*S)^2*a=4*(a*b+n)*(b*(S^2-n)+a*n)) :
    Cap R S 46 := by
  let U := |16*a^3-8*a*n|+|8*a^2*n|+|32*a^2|+|3*a*n^2|
  let V := |4*a*n| *2+|4*a^2*n|+|16*a^2|+|4*a*n|+|4*n^2|+|4*n|
  have p1 := Cap.lit (x:=1) pa.base (by decide)
  have p2 := Cap.lit (x:=2) pa.base (by decide)
  have p3 := Cap.lit (x:=3) pa.base (by decide)
  have p4 := Cap.lit (x:=4) pa.base (by decide)
  have p8 := Cap.lit (x:=8) pa.base (by decide)
  have p16 := Cap.lit (x:=16) pa.base (by decide)
  have p32 := Cap.lit (x:=32) pa.base (by decide)
  have pU : Cap R U 17 :=
    (((((p16.mul (pa.pow 3)).sub ((p8.mul pa).mul pn)).mag.add
      ((p8.mul (pa.pow 2)).mul pn).mag).add (p32.mul (pa.pow 2)).mag).add
      ((p3.mul pa).mul (pn.pow 2)).mag)
  have pV : Cap R V 15 :=
    (((((((p4.mul pa).mul pn).mag.mul p2).add ((p4.mul (pa.pow 2)).mul pn).mag).add
      (p16.mul (pa.pow 2)).mag).add ((p4.mul pa).mul pn).mag).add
      (p4.mul (pn.pow 2)).mag).add (p4.mul pn).mag
  refine ⟨pa.base,?_⟩
  by_contra! hbig
  have hv := (pV.weaken (j:=46) (by decide)).upper.trans hbig.le
  have hs := (p1.weaken (j:=46) (by decide)).upper.trans hbig.le
  have pl : Cap R (b-S) 18 := (pU.add pV).abs_le (Dn.Cubic.poly_offset ha hb hs hbl he hv)
  apply forbidden hn pa pn pl hbig
  rwa [add_sub_cancel]

/-- Two nested spacings. The first uses that B is small relative to s².
The second uses that e is small relative to B. -/
private theorem squeeze {R₀ : ℤ} (a h C L M : ℤ) (ha : 0 < a) (hh : h ≠ 0)
    (pa : Cap R₀ a 4) (pc : Cap R₀ C 13) (pl : Cap R₀ L 5) (pm : Cap R₀ M 11) :
    ∃ T : ℤ, 0<T ∧ Cap R₀ T 32 ∧ ∀ x B e v : ℤ, T < |B| → T*|B| < x → T*|e| ≤ |B| →
      v^2=(2*h*x+a*B)^2+C*x+L*e+M →
      C=0 ∧ L*e+M=0 ∧ (v=2*h*x+a*B ∨ v= -(2*h*x+a*B)) := by
  let D := |C|+|L|+|M|
  let T := 1+a+|L|+|M|+D^2+2*a*D
  have hd : 0 ≤ D := by unfold D; positivity
  have hl := abs_nonneg L
  have hm := abs_nonneg M
  have hd2 : 0 ≤ D^2 := sq_nonneg _
  have had := mul_nonneg ha.le hd
  have ht : 1+a+|L|+|M|+D^2+2*a*D=T := rfl
  have ht1 : 1 ≤ T := by linarith only [ht,ha,hl,hm,hd2,had]
  have pd : Cap R₀ D 15 := (pc.mag.add pl.mag).add pm.mag
  have p1 := Cap.lit (x:=1) pa.base (by decide)
  have p2 := Cap.lit (x:=2) pa.base (by decide)
  have pt : Cap R₀ T 32 :=
    ((((p1.add pa).add pl.mag).add pm.mag).add (pd.pow 2)).add ((p2.mul pa).mul pd)
  refine ⟨T,ht1,pt,?_⟩
  intro x B e v hB hx he hv
  have hb : 1 ≤ |B| := by omega
  have hbx : |B| ≤ x := by linarith only [hx,mul_le_mul_of_nonneg_right ht1 (abs_nonneg B)]
  have heb : |e| ≤ |B| := by linarith only [he,mul_le_mul_of_nonneg_right ht1 (abs_nonneg e)]
  have hx' : 0 < x := by omega
  let R := 2*h*x+a*B
  have hr : x ≤ |R| := by
    have hu : a ≤ T := by linarith only [ht,hl,hm,hd2,had]
    have h1 := mul_le_mul_of_nonneg_right hu (abs_nonneg B)
    have h2 := abs_sub R (a*B)
    rw [show R-a*B=2*h*x by unfold R; ring,abs_mul,abs_mul,abs_of_pos (show (0:ℤ)<2 by decide),
      abs_of_pos hx',abs_mul,abs_of_pos ha] at h2
    linarith only [h1,h2,hx,mul_le_mul_of_nonneg_right (Int.one_le_abs hh) hx'.le]
  have hw : ∃ w, w^2=v^2 ∧ x ≤ |w+R| := by
    by_cases h : x ≤ |v+R|
    · exact ⟨v,rfl,h⟩
    refine ⟨-v,by ring,?_⟩
    have hh' := abs_add_le (v+R) (-v+R)
    rw [show v+R+(-v+R)=2*R by ring,abs_mul,abs_of_pos (show (0:ℤ)<2 by decide)] at hh'
    linarith only [h,hh',hr]
  obtain ⟨w,hw,hw'⟩ := hw
  let d := w-R
  have hprod : d*(w+R)=C*x+L*e+M := by
    change v^2=R^2+C*x+L*e+M at hv
    unfold d
    linarith only [hw,hv]
  have hD : |d| ≤ D := by
    apply le_of_mul_le_mul_right _ hx'
    calc
      _ ≤ |d*(w+R)| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw' (abs_nonneg _)
      _ ≤ |C*x|+|L*e|+|M| := by
        rw [hprod]
        exact le_trans (abs_add_le _ _) (add_le_add_right (abs_add_le _ _) _)
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_pos hx']
        unfold D
        linarith only [mul_le_mul_of_nonneg_left (heb.trans hbx) hl,
          mul_le_mul_of_nonneg_left (hb.trans hbx) hm]
  have hD2 : |d^2| ≤ D^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hD _
  have hd' : d*(4*h*x+2*a*B)+d^2=C*x+L*e+M := by
    unfold d R at hprod ⊢
    linarith only [hprod]
  have hC : 4*h*d-C=0 := by
    have hu : (4*h*d-C)*x=L*e+M-d^2-2*a*d*B := by linarith only [hd']
    have hv' : |L*e+M-d^2-2*a*d*B| < x := by
      apply lt_of_le_of_lt (abs_sub _ _)
      apply lt_of_le_of_lt (add_le_add_right (abs_sub _ _) _)
      apply lt_of_le_of_lt (add_le_add_right (add_le_add_right (abs_add_le _ _) _) _)
      rw [abs_mul L, abs_mul _ B,abs_mul _ d,abs_mul,abs_of_pos ha,abs_of_pos (show (0:ℤ)<2 by decide)]
      unfold T at hx
      linarith only [hx,mul_le_mul_of_nonneg_left heb hl,
        mul_le_mul_of_nonneg_left hb hm,hD2,mul_le_mul_of_nonneg_left hb hd2,
        mul_le_mul_of_nonneg_right hD (mul_nonneg ha.le (abs_nonneg B)),
        mul_nonneg ha.le (abs_nonneg B),hb]
    by_contra h
    rw [← hu] at hv'
    have h1 := Dn.Cubic.abs_bound (y:=x) h
    rw [abs_of_pos hx'] at h1
    omega
  have hm' : (2*a*d)*B=L*e+M-d^2 := by linarith only [hd',congrArg (· * x) hC]
  have hd0 : d=0 := by
    by_contra h
    have h1 := Dn.Cubic.abs_bound (y:=B) (show 2*a*d ≠ 0 by positivity)
    rw [hm'] at h1
    have h2 := le_trans h1 (le_trans (abs_sub _ _) (add_le_add_right (abs_add_le _ _) _))
    rw [abs_mul L] at h2
    have h3 : |L|+|M|+D^2+1 ≤ T := by linarith only [ht,ha,had]
    by_cases he0 : e=0
    · rw [he0,abs_zero,mul_zero] at h2
      linarith only [hB,h2,h3,hD2,hl]
    · linarith only [h2,he,hD2,mul_le_mul_of_nonneg_right h3 (abs_nonneg e),
        mul_le_mul_of_nonneg_left (Int.one_le_abs he0) hm,
        mul_le_mul_of_nonneg_left (Int.one_le_abs he0) hd2,Int.one_le_abs he0]
  rw [hd0] at hC hm'
  have hc : C=0 := by linarith only [hC]
  refine ⟨hc,by linarith only [hm'],sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
  have hwR : w=R := sub_eq_zero.mp hd0
  rw [← hw,hwR]

private lemma threshold (G N U T : ℤ) (hG : 1 ≤ G) (ht : 1 ≤ T) :
    ∀ b c z x B e : ℤ, 0<b → b<c → 2*T^2<c → 2*G*T<c → T^2+|N|<c →
      2*T*|N|<c → 4*T*G*U<b → c ≤ 2*x →
      c^2 ≤ 2*G*|z| → b*|z| *|B| ≤ U*c^3 → e ≠ 0 → B^2=c*e+N →
      2*T^2 < c ∧ T*c < |z| ∧ T < |B| ∧ T*|B| < x ∧ T*|e| ≤ |B| ∧ |B| ≤ c := by
  intro b c z x B e hb hbc hc₁ hz₁ hc₂ hc₃ hu₁ hx hz hu he heq
  have hc : 0 < c := by omega
  have ht0 : 0<T := by omega
  have hg : 0<G := by omega
  have hz' : T*c < |z| := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*G by omega)
    linarith only [mul_lt_mul_of_pos_right hz₁ hc,hz]
  have hB : T < |B| := by
    by_contra! h
    have hh := Dn.Cubic.abs_bound (y:=c) he
    rw [abs_of_pos hc,mul_comm e c,show c*e=B^2-N by linarith only [heq]] at hh
    have hh' := hh.trans (abs_sub _ _)
    rw [abs_pow] at hh'
    linarith only [pow_le_pow_left₀ (abs_nonneg _) h 2,hh',hc₂,hbc]
  have hb₁ : b*|B| ≤ 2*G*U*c := by
    apply le_of_mul_le_mul_right _ (show 0<c^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hz (show 0 ≤ b*|B| by positivity),
      mul_le_mul_of_nonneg_left hu hg.le]
  have hb₂ : 2*T*|B| < c := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [mul_le_mul_of_nonneg_left hb₁ ht0.le,mul_lt_mul_of_pos_right hu₁ hc]
  have ht' : |B| ≤ c := by
    linarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg B),hb₂,abs_nonneg B]
  refine ⟨hc₁,hz',hB,by linarith only [hb₂,hx],?_,ht'⟩
  have h₁ : c*|e| ≤ |B|^2+|N| := by
    rw [← abs_of_pos hc,← abs_mul,show c*e=B^2-N by linarith only [heq]]
    rw [← abs_pow]; exact abs_sub _ _
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_left h₁ ht0.le, hc₃,hbc,
    mul_le_mul_of_nonneg_right (show 1 ≤ |B| by omega) hc.le,
    mul_lt_mul_of_pos_right hb₂ (show 0 < |B| by omega)]

/-- If the third entry is larger than R⁹³, the second is at most R⁵⁰. -/
theorem second {R n a h E G : ℤ}
    (hn : ¬ Square n) (ha : 0 < a) (hh : h ≠ 0) (hg : 1 ≤ G)
    (pn : Cap R n 1) (pa : Cap R a 4) (ph : Cap R h 5)
    (pe : Cap R E 5) (pg : Cap R G 5) :
    ∀ b c d X z s : ℤ, 0<b → b<c → c<d → 2*|n| ≤ c →
      c^3 ≤ G*d → X^2 ≤ E*c^2 → z^2=c*d+n → s^2=a*c+n →
      2*a*b*h*z = (b-a)*X^2 - 2*a*h*X - n*(a*b+n)*(b-a) - a*h^2 →
      a*n*(c+d) = 2*a*z*X + X^2 + a^2*n-n^2 → R^93 < c → b ≤ R^50 := by
  have hn0 := nonsquare_ne_zero hn
  have p1 := Cap.lit (x:=1) pa.base (by decide)
  have p2 := Cap.lit (x:=2) pa.base (by decide)
  have p4 := Cap.lit (x:=4) pa.base (by decide)
  obtain ⟨T,ht,pt,ht'⟩ := squeeze a h (n^3-4*h^2*n) (a*n) (-a^2*n^3) ha hh
    pa ((pn.pow 3).sub ((p4.mul (ph.pow 2)).mul pn)) (pa.mul pn) ((pa.pow 2).neg.mul (pn.pow 3))
  let V := max T (1+2*|h|)
  have htV : T ≤ V := le_max_left _ _
  have hhV : 1+2*|h| ≤ V := le_max_right _ _
  have hv : 1 ≤ V := by omega
  have pv : Cap R V 32 := pt.mx (p1.add (p2.mul ph.mag))
  have pu : Cap R (2*n^2+|n|+2*E+2*h^2) 12 :=
    (((p2.mul (pn.pow 2)).add pn.mag).add (p2.mul pe)).add (p2.mul (ph.pow 2))
  have hbound := threshold G (n^3) (2*n^2+|n|+2*E+2*h^2) V hg hv
  intro b c d X z s hb hbc hcd hcn hgap hX hz hs he hx hlarge
  by_contra! hbig
  let B := n*z-2*c*(X+h)
  have hB : B=n*z-2*c*(X+h) := rfl
  have hc : 0 < c := by omega
  have hy := Dn.Cubic.transfer ha he hx
  have hzl := Dn.Cubic.z_lower hg hc hcd hgap hcn hz
  have hbu := Dn.Cubic.b_upper hb hbc hz hB hy hX
  have hc' : c ≤ 2*s^2 := by
    linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hc.le, hs,
      neg_le_abs n,hcn,hc]
  obtain ⟨e,he0,heq⟩ := Dn.Cubic.exists_seed hn hz hB
  have large {y : ℤ} {i : ℕ} (p : Cap R y i) (hi : i ≤ 93) : y < c :=
    (p.weaken hi).upper.trans_lt hlarge
  obtain ⟨_,hz₁,hB₁,hB₂,he₁,hB₃⟩ :=
    hbound b c z (s^2) B e hb hbc
      (large (p2.mul (pv.pow 2)) (by decide))
      (large ((p2.mul pg).mul pv) (by decide))
      (large ((pv.pow 2).add (pn.pow 3).mag) (by decide))
      (large ((p2.mul pv).mul (pn.pow 3).mag) (by decide))
      ((((p4.mul pv).mul pg).mul pu).upper.trans_lt hbig) hc' hzl hbu he0 heq
  have hBt := (mul_le_mul_of_nonneg_right htV (abs_nonneg B)).trans_lt hB₂
  have het := (mul_le_mul_of_nonneg_right htV (abs_nonneg e)).trans he₁
  obtain ⟨hC,hL,hor⟩ :=
    ht' (s^2) B e (n*X-a*(B+2*c*h)) (htV.trans_lt hB₁) hBt het
      (Dn.Cubic.sq_a hc hz hs heq hB hx)
  rcases hor with hp | hm
  · obtain ⟨S,hS,hpoly⟩ := Dn.Cubic.terminal hn0 ha hc hh hz hs heq hB hy hC hL hp
    have ps := poly_cap ha hn0 pa pn hb (by omega) hpoly
    have hv₂ : 2*S^2 ≤ R^93 := (p2.mul (ps.pow 2)).upper
    rw [hS] at hv₂
    exact hlarge.not_le (hc'.trans hv₂)
  · exact Dn.Cubic.negative_impossible hn0 hs hB hm hc hB₃
      ((mul_le_mul_of_nonneg_right hhV hc.le).trans_lt hz₁)

end Dn.Fixed
end

/-! Source module Dn.FixedSmall -/
section
/-! Division of the error identities in the range of bounded second entry.
We retain a short divisor 2Dc − nAX − S so that the resulting exponent
does not include the full cost of an uncleared polynomial resultant. -/

namespace Dn.Fixed
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- Exponent in the upper bound for c. -/
def degree : ℕ := 325

theorem degree_pos : 0 < degree := by decide

private lemma divide {n a c d X z A B C D S Q : ℤ}
    (hS : 2*a*n*B - n*D = 2*a*S)
    (hz : z^2=c*d+n) (hz' : D*z=A*X^2+B*X+C)
    (hs : a*n*(c+d)=2*a*z*X+X^2+Q) :
    let O := 2*a*n*D^2
    let L := 2*a*n*(B^2+2*A*C)-(n*A)*(2*a*C)-S*(2*a*B+D)
    let M := 4*a*n*B*C-(n*A)*(D*Q)-S*(2*a*C)
    let N := 2*a*n*(C^2-D^2*n)-S*(D*Q)
    (2*D*c-n*A*X-S)*(D*a*n)*(c+d)=O*c^2+L*X^2+M*X+N := by
  have hh : D*a*n*(c+d)=2*a*X*(A*X^2+B*X+C)+D*(X^2+Q) := by
    linear_combination D*hs + 2*a*X*hz'
  dsimp
  linear_combination -(2*a*n*D^2)*hz + 2*a*n*(D*z+(A*X^2+B*X+C))*hz'
    - (n*A*X+S)*hh + A*X^3*hS

private theorem exact_case {R n c d X z A B C D S : ℤ}
    (hn : ¬ Square n) (hA : A ≠ 0) (hD : D ≠ 0)
    (pn : Cap R n 1) (pA : Cap R A 51) (pB : Cap R B 10)
    (pC : Cap R C 108) (pD : Cap R D 60) (pS : Cap R S 57)
    (hz : z^2=c*d+n) (hz' : D*z=A*X^2+B*X+C)
    (he : 2*D*c-n*A*X-S=0) : c ≤ R^degree := by
  let t := S^2-n*B*S+n^2*A*C
  have ht : n^2*A*D*z=t+c*(2*D*(2*D*c-2*S+n*B)) := by
    unfold t
    linear_combination n^2*A*hz' - (n*A*X+2*D*c-S+n*B)*he
  have pt : Cap R t 162 :=
    ((pS.pow 2).sub ((pn.mul pB).mul pS)).add (((pn.pow 2).mul pA).mul pC)
  have pd : Cap R (n^2*A*D) 113 := ((pn.pow 2).mul pA).mul pD
  have pp : Cap R ((n^2*A*D)^2*n-t^2) degree := ((pd.pow 2).mul pn).sub (pt.pow 2)
  have hn0 := nonsquare_ne_zero hn
  by_contra! h
  exact Descent.polynomial_obstruction hn (by positivity) hz ht (pp.le.trans_lt h)

private theorem controlled {R n a E G A B C D S Q : ℤ}
    (hn : ¬ Square n) (ha : 0 < a) (hg : 0 ≤ G) (hA : A ≠ 0) (hD : D ≠ 0)
    (hS : 2*a*n*B - n*D = 2*a*S)
    (pa : Cap R a 4) (pn : Cap R n 1) (pe : Cap R E 5) (pg : Cap R G 5)
    (pA : Cap R A 51) (pB : Cap R B 10) (pC : Cap R C 108)
    (pD : Cap R D 60) (pS : Cap R S 57) (pQ : Cap R Q 10) :
    ∀ c d z X : ℤ, 0 < c → 0 < d → c^3 ≤ G*d → X^2 ≤ E*c^2 →
      z^2=c*d+n → D*z=A*X^2+B*X+C → a*n*(c+d)=2*a*z*X+X^2+Q → c ≤ R^degree := by
  let O := 2*a*n*D^2
  let L := 2*a*n*(B^2+2*A*C)-(n*A)*(2*a*C)-S*(2*a*B+D)
  let M := 4*a*n*B*C-(n*A)*(D*Q)-S*(2*a*C)
  let N := 2*a*n*(C^2-D^2*n)-S*(D*Q)
  let H := |O|+|L| *E+|M| *(E+1)+|N|
  have p1 := Cap.lit (x:=1) pa.base (by decide)
  have p2 := Cap.lit (x:=2) pa.base (by decide)
  have p4 := Cap.lit (x:=4) pa.base (by decide)
  have pO : Cap R O 126 := ((p2.mul pa).mul pn).mul (pD.pow 2)
  have pL : Cap R L 169 :=
    ((((p2.mul pa).mul pn).mul ((pB.pow 2).add ((p2.mul pA).mul pC))).sub
      ((pn.mul pA).mul ((p2.mul pa).mul pC))).sub (pS.mul (((p2.mul pa).mul pB).add pD))
  have pM : Cap R M 171 :=
    (((((p4.mul pa).mul pn).mul pB).mul pC).sub ((pn.mul pA).mul (pD.mul pQ))).sub
      (pS.mul ((p2.mul pa).mul pC))
  have pN : Cap R N 224 :=
    (((p2.mul pa).mul pn).mul ((pC.pow 2).sub ((pD.pow 2).mul pn))).sub (pS.mul (pD.mul pQ))
  have pH : Cap R H 225 :=
    ((pO.mag.add (pL.mag.mul pe)).add (pM.mag.mul (pe.add p1))).add pN.mag
  intro c d z X hc hd hgap hX hz hz' hs
  by_cases he : 2*D*c-n*A*X-S=0
  · exact exact_case hn hA hD pn pA pB pC pD pS hz hz' he
  have him : (2*D*c-n*A*X-S)*(D*a*n)*(c+d)=O*c^2+L*X^2+M*X+N :=
    divide hS hz hz' hs
  have hn0 := nonsquare_ne_zero hn
  have hF : D*a*n ≠ 0 := by positivity
  have hr : d ≤ H*c^2 := by
    apply le_trans _ (Dn.Descent.CubicSlice.bound_rem (O:=O) (L:=L) (M:=M) (N:=N) hc hX)
    rw [← him, abs_mul, abs_of_pos (show 0 < c+d by omega)]
    linarith only [hc,mul_le_mul_of_nonneg_right
      (Int.one_le_abs (mul_ne_zero he hF)) (show 0 ≤ c+d by omega)]
  apply le_trans _ ((pg.mul pH).weaken (j:=degree) (by decide)).upper
  apply le_of_mul_le_mul_right _ (show 0 < c^2 by positivity)
  linarith only [hgap, mul_le_mul_of_nonneg_left hr hg]

/-- Short-division bound for the third entry, uniform in the error h. -/
theorem small {R n a b h E G : ℤ} (hn : ¬ Square n) (ha : 0 < a) (hab : a < b)
    (hh : h ≠ 0) (hg : 0 ≤ G) (pn : Cap R n 1) (pa : Cap R a 4) (pb : Cap R b 50)
    (ph : Cap R h 5) (pe : Cap R E 5) (pg : Cap R G 5) :
    ∀ c d z X : ℤ, 0 < c → 0 < d → c^3 ≤ G*d → X^2 ≤ E*c^2 → z^2=c*d+n →
      2*a*b*h*z = (b-a)*X^2 - 2*a*h*X - n*(a*b+n)*(b-a) - a*h^2 →
      a*n*(c+d) = 2*a*z*X + X^2 + a^2*n-n^2 → c ≤ R^degree := by
  let A := b-a
  let B := -2*a*h
  let C := -n*(a*b+n)*(b-a)-a*h^2
  let D := 2*a*b*h
  let S := -n*h*(2*a+b)
  let Q := a^2*n-n^2
  have hb : 0 < b := ha.trans hab
  have hA : 0 < A := sub_pos.mpr hab
  have hD : D ≠ 0 := by unfold D; positivity
  have hS : 2*a*n*B - n*D = 2*a*S := by unfold B D S; ring
  have p2 := Cap.lit (x:=2) pa.base (by decide)
  have pA : Cap R A 51 := pb.sub pa
  have pB : Cap R B 10 := (p2.neg.mul pa).mul ph
  have pC : Cap R C 108 :=
    ((pn.neg.mul ((pa.mul pb).add pn)).mul pA).sub (pa.mul (ph.pow 2))
  have pD : Cap R D 60 := ((p2.mul pa).mul pb).mul ph
  have pS : Cap R S 57 := (pn.neg.mul ph).mul ((p2.mul pa).add pb)
  have pQ : Cap R Q 10 := ((pa.pow 2).mul pn).sub (pn.pow 2)
  intro c d z X hc hd hgap hX hz hz' hs
  apply controlled hn ha hg hA.ne' hD hS pa pn pe pg pA pB pC pD pS pQ c d z X hc hd hgap hX hz
  · unfold D A B C
    linarith only [hz']
  · unfold Q
    linarith only [hs]

end Dn.Fixed
end

/-! Source module Dn.Fixed -/
section
/-! A uniform polynomial cost for the cubic window of Theorem 7. -/

namespace Dn.Fixed
set_option maxHeartbeats 1500000

/-- The factor K in the cubic bound can grow with the tuple. -/
theorem growth {n K : ℤ} {q : Quad} (hn : ¬ Square n) (hk : 0 < K)
    (hq : Valid n q) (hd : q.d ≤ K^2*q.c^3) :
    q.c ≤ (max (max 3000 |n|) K)^degree := by
  let R := max (max 3000 |n|) K
  let G := 3000*|n|^4
  let E := 18*|n|^2*K^2
  let H := |n| + 38*|n|^2*K
  have hn0 := abs_pos.mpr (nonsquare_ne_zero hn)
  have hg : 1 ≤ G := by have : 0 < G := (by unfold G; positivity); omega
  have hr : 3000 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have pn : Cap R n 1 := Cap.var hr ((le_max_right _ _).trans (le_max_left _ _))
  have pk : Cap R K 1 := Cap.var hr (by rw [abs_of_pos hk]; exact le_max_right _ _)
  have pg : Cap R G 5 := (Cap.lit hr (x:=3000) (by decide)).mul (pn.mag.pow 4)
  have pe : Cap R E 5 := ((Cap.lit hr (x:=18) (by decide)).mul (pn.mag.pow 2)).mul (pk.pow 2)
  have pH : Cap R H 5 :=
    pn.mag.add (((Cap.lit hr (x:=38) (by decide)).mul (pn.mag.pow 2)).mul pk)
  obtain ⟨a,b,c,d⟩ := q
  change d ≤ K^2*c^3 at hd
  change c ≤ R^degree
  rcases le_or_gt c (R^93) with h|h
  · exact h.trans (pow_le_pow_right₀ pn.large (by decide))
  have hcn : 2*|n| < c :=
    (((Cap.lit hr (x:=2) (by decide)).mul pn.mag).weaken (j:=93) (by decide)).upper.trans_lt h
  have hcg : 2000*|n|^5 < c :=
    (((Cap.lit hr (x:=2000) (by decide)).mul (pn.mag.pow 5)).weaken
      (j:=93) (by decide)).upper.trans_lt h
  have ha : 0 < a := hq.pos
  have hab : a < b := hq.ab
  have hbc : b < c := hq.bc
  have hcd : c < d := hq.cd
  have hc : 0 < c := by omega
  have hgap : a^2*c^3 ≤ G*d := cubic_gap hn hq hcg
  have hA : a^2 ≤ G*K^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hc 3)
    linarith only [hgap,mul_le_mul_of_nonneg_left hd (show 0 ≤ G by omega)]
  have pa : Cap R a 4 := (pg.mul (pk.pow 2)).sq_le hA (by decide)
  have hgap' : c^3 ≤ G*d := by
    have ha2 : 1 ≤ a^2 := by nlinarith only [ha]
    linarith only [hgap,mul_le_mul_of_nonneg_right ha2 (pow_pos hc 3).le]
  obtain ⟨s,hs⟩ := hq.sac
  obtain ⟨t,X,z,h₀,h₁,hX,hz,hz',hh⟩ := Gap.cubic_data hn hk hq hcn.le hd
  have pt : Cap R t 5 := pH.abs_le h₁
  have hb : b ≤ R^50 := second hn ha h₀ hg pn pa pt pe pg b c d X z s (ha.trans hab)
    hbc hcd hcn.le hgap' hX hz hs hz' hh h
  have pb : Cap R b 50 := Cap.bounded hr (ha.trans hab).le hb
  exact small hn ha hab h₀ (by omega) pn pa pb pt pe pg c d z X hc (hc.trans hcd)
    hgap' hX hz hz' hh

end Dn.Fixed
end

/-! Source module Dn.AboveThree -/
section
namespace Dn

theorem cubic_estimate {n : ℤ} (hn : ¬Square n) : CubicEstimate n Fixed.degree :=
  fun _ _ hk hv hd => Fixed.growth hn hk hv hd

theorem finite_above_three {n : ℤ} (hn : ¬Square n) {M : ℝ} (hm : M ≤ 3+1/325) :
    {p : Quad | Valid n p ∧ (p.d:ℝ) ≤ (p.c:ℝ)^M}.Finite :=
  exponent_range Fixed.degree_pos (cubic_estimate hn) (by norm_num [Fixed.degree] at hm ⊢; exact hm)

end Dn
end

/-! Source module Dn.Higher -/
section
/-! All regular triples, and all triples with unbounded smallest entry,
are settled for every fixed exponent. Only a fixed smallest entry on
the nonregular part above exponent 11/3 needs further analysis. -/
namespace Dn
open Set

theorem bound_smallest {n : ℤ} (hn : ¬Square n) (M : ℕ) :
    ∃ A : ℤ, ∀ p ∈ slice n M, p.a ≤ A := by
  obtain ⟨A,hA⟩ := Growing.growing_any hn M
    (fun {_ _ _} hr hk hl => Growing.common_even hn hr hk hl) (Growing.mixed_any hn)
  obtain ⟨B,hB⟩ := ((finite_regular hn M).image Quad.a).bddAbove
  refine ⟨max A B,fun p hp => ?_⟩
  by_cases h : Regular n p
  · exact (hB ⟨p,⟨hp,h⟩,rfl⟩).trans (le_max_right _ _)
  exact (hA p hp h).trans (le_max_left _ _)

theorem bound_smallest_real {n : ℤ} (hn : ¬Square n) (M : ℝ) :
    ∃ A : ℤ, ∀ p : Quad, Valid n p → (p.d:ℝ) ≤ (p.c:ℝ)^M → p.a ≤ A := by
  obtain ⟨m,hm⟩ := exists_nat_gt M
  obtain ⟨A,hA⟩ := bound_smallest hn m
  refine ⟨A,fun p hv hd => hA p ⟨hv,?_⟩⟩
  have hc : (1:ℝ) ≤ p.c := by exact_mod_cast (show 1 ≤ p.c by have := hv.c_three; omega)
  have he := hd.trans (Real.rpow_le_rpow_of_exponent_le hc hm.le)
  rw [Real.rpow_natCast] at he
  exact_mod_cast he

def FixedSlices (n : ℤ) : Prop :=
  ∀ M : ℕ, 4 ≤ M → ∀ a : ℤ, 0 < a →
    {p ∈ slice n M | ¬Regular n p ∧ p.a = a ∧ p.c^11 < p.d^3}.Finite

theorem slices_of_fixed {n : ℤ} (hn : ¬Square n) (h : FixedSlices n) : FiniteSlices n := by
  intro M
  rcases le_or_gt M 3 with hm|hm
  · exact finite_exponent_le_three hn hm
  obtain ⟨A,hA⟩ := bound_smallest hn M
  have hi := (finite_Icc (1:ℤ) A).biUnion (t := fun a =>
    {p ∈ slice n M | ¬Regular n p ∧ p.a = a ∧ p.c^11 < p.d^3}) (fun a ha => h M hm a ha.1)
  apply ((finite_pow_eleven hn).union ((finite_regular hn M).union hi)).subset
  intro p hp
  rcases le_or_gt (p.d^3) (p.c^11) with hle|hgt
  · exact Or.inl ⟨hp.1,hle⟩
  right
  by_cases hr : Regular n p
  · exact Or.inl ⟨hp,hr⟩
  right
  simp only [Set.mem_iUnion]
  exact ⟨p.a, ⟨hp.1.pos,hA p hp⟩,hp,hr,rfl,hgt⟩

end Dn
end

/-! Source module Dn.FixedAll -/
section
/-! Fixed smallest entry in Theorem 7. A single bound on the second
entry leaves a finite union of the fixed-pair cases. -/
namespace Dn
open Growing Set
set_option maxHeartbeats 1500000

theorem fixed_slice_of_affine {n a : ℤ} (hn : ¬Square n) (ha : 0 < a) (M : ℕ)
    (he : AffineEnd n a (M+2)) :
    {p ∈ slice n M | ¬Regular n p ∧ p.a = a ∧ p.c^11 < p.d^3}.Finite := by
  obtain ⟨T,B,hT,hB⟩ := central_of_end hn ha M he
  obtain ⟨C,hC⟩ := middle_odd hn ha M
  let L := max (max B C) (max (4*|n|) (max ((fixedCost n M)^(M+1))
    (max (descentThreshold n T (M+1)) (4*|n^(2*(M+2)+1)|))))
  have hf := (finite_Icc (a+1) L).biUnion (t:=fun b =>
    {p ∈ slice n M | p.a=a ∧ p.b=b ∧ p.c^11 < p.d^3})
    (fun b hb => PairRun.pair_finite hn ha (show a < b from hb.1) M)
  apply hf.subset
  rintro ⟨a',b,c,d⟩ ⟨⟨hv,hu⟩,hi,ha',hd⟩
  change a'=a at ha'
  subst a'
  change d ≤ c^M at hu
  change c^11 < d^3 at hd
  have hab : a < b := hv.ab
  have hbc : b < c := hv.bc
  have hcd : c < d := hv.cd
  simp only [Set.mem_iUnion]
  refine ⟨b,⟨hab,?_⟩,⟨hv,hu⟩,rfl,rfl,hd⟩
  apply le_of_not_gt
  intro hl
  simp only [L,max_lt_iff] at hl
  obtain ⟨⟨hB',hC'⟩,hn',hcost,hbound,hpow⟩ := hl
  obtain ⟨r,hr0,hr⟩ := Growing.root hv.sab
  obtain ⟨s,hs0,hs⟩ := Growing.root hv.sac
  obtain ⟨t,ht0,ht⟩ := Growing.root hv.sbc
  obtain ⟨x,hx0,hx⟩ := Growing.root hv.sad
  obtain ⟨y,hy0,hy⟩ := Growing.root hv.sbd
  obtain ⟨z,hz0,hz⟩ := Growing.root hv.scd
  have hirr : c ≠ a+b+2*r := fun h => hi ⟨r,hr0,hr,h⟩
  obtain ⟨w,f,i,w',e,j,J,hfix,hmid,hJ,hw,hdiv⟩ := fixed_pair hn hT ha hab hbc
    (hn'.trans hbc) hcd hu (hcost.trans hbc) hbound (hpow.trans hbc)
    hs0 ht0 hx0 hy0 hz0 hs ht hx hy hz
  have no : ¬OddReduction n b c t d y z w' e j (M+2) :=
    fun h => hC hC' hab hbc hcd hs0 ht0 hr0 hs ht hr hirr hfix h hJ hw hdiv
  have red := hmid.shape.resolve_right no
  exact hB hB' hab hbc hcd hs0 ht0 hr0 hs ht hr hirr hfix red.1 red.2
    hJ hw hdiv hx hy hz hd

end Dn
end

/-! Source module Dn.AffineEndPoly -/
section
/-!
Central affine case. The even Pell reversal as a polynomial recurrence,
with its congruence to first order in the scaled third entry.
-/
noncomputable section
namespace Dn.Affine
open Polynomial
set_option maxHeartbeats 1500000

def Z {R : Type} [CommRing R] (x p w h : R) : ℕ → R
  | 0 => w
  | 1 => w+x*(p*w+h)
  | j+2 => 2*(1+x*p)*Z x p w h (j+1)-Z x p w h j

theorem eval_Z (s : ℚ) (x p w h : ℚ[X]) (k : ℕ) :
    eval s (Z x p w h k) = Z (eval s x) (eval s p) (eval s w) (eval s h) k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [Z]
  | more k ih jh => rw [Z,Z]; simp only [eval_sub,eval_mul,eval_ofNat,eval_add,eval_one,ih,jh]

theorem expand_Z {R : Type} [CommRing R] (x p w h : R) (k : ℕ) :
    ∃ q, Z x p w h k = w + x*((k:R)^2*p*w+k*h)+x^2*q := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨0,by simp [Z]⟩
  | one => exact ⟨0,by simp [Z]⟩
  | more k ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    refine ⟨2*v-u+2*p*(((k:R)+1)^2*p*w+(k+1:R)*h+x*v),?_⟩
    rw [Z,hv,hu]
    push_cast
    ring

def sc (n a : ℚ) : ℚ[X] := C (2/(a*n))*(X^2-C n)
def mid (n a α β : ℚ) : ℚ[X] := C (1/(α*a))*(X-C (β+α*n))
def initial (n a j : ℚ) : ℚ[X] := X+C (j*n/2)*sc n a
def haProd (u v : ℚ) : ℚ[X] := C u*X+C v*X^2
def hbProd (n a α β γ : ℚ) : ℚ[X] :=
  C γ*(mid n a α β*X+C (n/(2*a))*(X+C β))

def left (n a j u v : ℚ) (k : ℕ) : ℚ[X] :=
  Z (sc n a) (C a) (initial n a j) (haProd u v) k
def right (n a α β γ : ℚ) (l : ℕ) : ℚ[X] :=
  Z (sc n a) (mid n a α β) X (hbProd n a α β γ) l

def Form (a β j u v : ℚ) : Prop :=
  (j=0 ∧ v=0 ∧ u^2=β^2) ∨ (j^2=1 ∧ ∃ η : ℚ, η^2=1 ∧ u=η*a ∧ v=η*j)

variable {n a α β γ j u v : ℚ} {k l : ℕ}

theorem deg_sc (hn : n ≠ 0) (ha : 0 < a) : (sc n a).natDegree=2 := by
  rw [sc,natDegree_C_mul (by positivity),natDegree_sub_eq_left_of_natDegree_lt
    (by rw [natDegree_C,natDegree_X_pow];decide),natDegree_X_pow]
theorem deg_mid (n β : ℚ) (ha : 0 < a) (hα : 0 < α) : (mid n a α β).natDegree=1 := by
  rw [mid,natDegree_C_mul (by positivity),natDegree_X_sub_C]

theorem deg_le {x p w h : ℚ[X]} {i d : ℕ}
    (hd : (1+x*p).natDegree ≤ d) (hw : w.natDegree ≤ i)
    (h1 : (w+x*(p*w+h)).natDegree ≤ d+i) (k : ℕ) :
    (Z x p w h k).natDegree ≤ d*k+i := by
  induction k using Nat.twoStepInduction with
  | zero => simpa [Z] using hw
  | one => simpa [Z] using h1
  | more k ih jh =>
    rw [Z]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      rw [show (2:ℚ[X])=C 2 by rw [map_ofNat],natDegree_C_mul (by norm_num)]
      rw [Nat.mul_add] at jh
      rw [Nat.mul_add]
      omega
    · rw [Nat.mul_add]; omega

theorem deg_lower {x p w h : ℚ[X]} {d : ℕ} (hd0 : 0 < d)
    (hd : (1+x*p).natDegree = d) (hw : w.natDegree < d)
    (h1 : d ≤ (w+x*(p*w+h)).natDegree) (k : ℕ) :
    d*k ≤ (Z x p w h k).natDegree := by
  have H (r : ℕ) : (Z x p w h r).natDegree < (Z x p w h (r+1)).natDegree ∧
      d*(r+1) ≤ (Z x p w h (r+1)).natDegree := by
    induction r with
    | zero => simp only [Z,Nat.zero_add,Nat.mul_one]; exact ⟨hw.trans_le h1,h1⟩
    | succ r ih =>
      have hz : Z x p w h (r+1) ≠ 0 := by
        intro hz
        have h := ih.1
        rw [hz,natDegree_zero] at h
        omega
      have hq : (2*(1+x*p)).natDegree=d := by
        rw [show (2:ℚ[X])=C 2 by rw [map_ofNat],natDegree_C_mul (by norm_num),hd]
      have hq0 : 2*(1+x*p) ≠ 0 := by intro he; rw [he,natDegree_zero] at hq; omega
      have ht : (2*(1+x*p)*Z x p w h (r+1)).natDegree=d+(Z x p w h (r+1)).natDegree := by
        rw [natDegree_mul hq0 hz,hq]
      have hu : (Z x p w h (r+2)).natDegree=d+(Z x p w h (r+1)).natDegree := by
        rw [Z,natDegree_sub_eq_left_of_natDegree_lt (by rw [ht]; omega),ht]
      rw [hu,Nat.mul_succ d (r+1)]
      omega
  cases k with
  | zero => simp
  | succ k => exact (H k).2

end Dn.Affine
end
end

/-! Source module Dn.AffineEndDegree -/
section
/-! Comparing the two propagation lengths by polynomial degree. -/
noncomputable section
namespace Dn.Affine
open Polynomial
set_option maxHeartbeats 1300000
variable {n a α β γ j u v : ℚ} {k l : ℕ}

theorem deg_right (hn : n ≠ 0) (ha : 0 < a) (hα : 0 < α) (hγ : γ^2=1)
    (β : ℚ) (l : ℕ) : 3*l ≤ (right n a α β γ l).natDegree := by
  have hc := deg_sc hn ha
  have hb := deg_mid n β ha hα
  have hc0 := ne_zero_of_natDegree_gt (show 0 < (sc n a).natDegree by omega)
  have hb0 := ne_zero_of_natDegree_gt (show 0 < (mid n a α β).natDegree by omega)
  have hh : 1 ≤ (mid n a α β * X + hbProd n a α β γ).natDegree := by
    let B := mid n a α β
    let p : ℚ[X] := C (n/(2*a))*(X+C β)
    have hP : p.natDegree=1 := by unfold p; rw [natDegree_C_mul (by positivity),natDegree_X_add_C]
    have h₁ : (B*X).natDegree=2 := by rw [natDegree_mul hb0 X_ne_zero,hb,natDegree_X]
    have h : mid n a α β * X + hbProd n a α β γ = B*X + C γ*(B*X+p) := rfl
    rw [h]
    rcases sq_eq_one_iff.mp hγ with hγ|hγ
    · rw [hγ,map_one,one_mul,show B*X+(B*X+p)=C 2*(B*X)+p by rw [map_ofNat]; ring]
      have ht : (C 2*(B*X)).natDegree=2 := by rw [natDegree_C_mul (by norm_num),h₁]
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega),ht]
      decide
    · rw [hγ,map_neg,map_one,neg_one_mul,show B*X + -(B*X+p)= -p by ring,natDegree_neg,hP]
  apply deg_lower (by decide : 0 < 3) _ (by rw [natDegree_X]; decide) _ l
  · have hm : (sc n a*mid n a α β).natDegree=3 := by rw [natDegree_mul hc0 hb0,hc,hb]
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_one,hm]; decide),hm]
  · have hm : 3 ≤ (sc n a*(mid n a α β * X + hbProd n a α β γ)).natDegree := by
      rw [natDegree_mul hc0 (ne_zero_of_natDegree_gt (show 0 <
        (mid n a α β * X + hbProd n a α β γ).natDegree by omega)),hc]
      omega
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_X]; omega)]
    exact hm

theorem deg_initial (hn : n ≠ 0) (ha : 0 < a) (j : ℚ) : (initial n a j).natDegree ≤ 2 := by
  unfold initial
  refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_X]; decide) ?_)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,deg_sc hn ha]

theorem deg_left (hn : n ≠ 0) (ha : 0 < a) (j u v : ℚ) (k : ℕ) :
    (left n a j u v k).natDegree ≤ 2*k+2 := by
  have hw := deg_initial hn ha j
  have hc := deg_sc hn ha
  have hp := natDegree_C a
  have hh : (haProd u v).natDegree ≤ 2 := by
    unfold haProd
    refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
    · rw [natDegree_C,natDegree_X]; decide
    · rw [natDegree_C,natDegree_X_pow]
  apply deg_le _ hw _ k
  · refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
    rw [hc,hp]
  · have h₀ := (natDegree_add_le (C a*initial n a j) (haProd u v)).trans
      (max_le ((natDegree_mul_le).trans (by rw [hp,zero_add]; exact hw)) hh)
    refine (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans ?_))
    rw [hc]
    omega

theorem deg_unshifted (hn : n ≠ 0) (ha : 0 < a) (u : ℚ) (k : ℕ) :
    (left n a 0 u 0 k).natDegree ≤ 2*k+1 := by
  have hw : (initial n a 0).natDegree ≤ 1 := by simp [initial]
  have hc := deg_sc hn ha
  have hp := natDegree_C a
  have hh : (haProd u 0).natDegree ≤ 1 := by
    simp only [haProd,map_zero,zero_mul,add_zero]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,natDegree_X]
  apply deg_le _ hw _ k
  · refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
    rw [hc,hp]
  · have h₀ := (natDegree_add_le (C a*initial n a 0) (haProd u 0)).trans
      (max_le ((natDegree_mul_le).trans (by rw [hp,zero_add]; exact hw)) hh)
    refine (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans ?_))
    rw [hc]
    omega

theorem deg_short (hn : n ≠ 0) (ha : 0 < a) (j : ℚ) (hk : 0 < k) :
    (left n a j (-a) (-j) k).natDegree ≤ 2*k := by
  have hc := deg_sc hn ha
  have h₁ : left n a j (-a) (-j) 1 = initial n a (-j) := by
    apply Polynomial.funext
    intro x
    simp only [left,Z,initial,sc,haProd,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_pow]
    field_simp
    ring
  have ht (r : ℕ) : (left n a j (-a) (-j) r).natDegree ≤ 2*(max r 1) := by
    induction r using Nat.twoStepInduction with
    | zero => exact deg_initial hn ha j
    | one => rw [h₁]; exact deg_initial hn ha (-j)
    | more r ih jh =>
      have hq : (2*(1+sc n a*C a)).natDegree ≤ 2 := by
        refine natDegree_mul_le.trans ?_
        rw [natDegree_ofNat,zero_add]
        refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
        rw [hc,natDegree_C]
      unfold left at *
      rw [Z]
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_) <;> omega
  simpa only [max_eq_left (show 1 ≤ k by omega)] using ht k

end Dn.Affine
end
end

/-! Source module Dn.AffineEndCoeff -/
section
/-! Dividing the common polynomial relation by the scaled c once, then
reducing it modulo that quadratic, leaves two linear coefficients. -/
noncomputable section
namespace Dn.Affine
open Polynomial
set_option maxHeartbeats 2300000
variable {n a α β γ j u v : ℚ} {k l : ℕ}

def remOne (n a α β γ u : ℚ) (k l : ℕ) :=
  2*α*a*((k:ℚ)^2*a+k*u) + 2*((l:ℚ)^2+γ*l)*(β+α*n) - γ*l*α*n

def remZero (a α β γ j v : ℚ) (k l : ℕ) :=
  α*a*(j+2*k*v) - 2*((l:ℚ)^2+γ*l) - γ*l*α*β

def diff (n a α β γ j u v : ℚ) (k l : ℕ) : ℚ[X] :=
  C (j*n/2) + ((k:ℚ[X])^2*C a*initial n a j + (k:ℚ[X])*haProd u v)
    - ((l:ℚ[X])^2*mid n a α β*X + (l:ℚ[X])*hbProd n a α β γ)

theorem diff_dvd (hn : n ≠ 0) (ha : 0 < a)
    (he : left n a j u v k = right n a α β γ l) :
    sc n a ∣ diff n a α β γ j u v k l := by
  obtain ⟨q,hq⟩ := expand_Z (sc n a) (C a) (initial n a j) (haProd u v) k
  obtain ⟨r,hr⟩ := expand_Z (sc n a) (mid n a α β) X (hbProd n a α β γ) l
  unfold left right at he
  rw [hq,hr] at he
  refine ⟨r-q,?_⟩
  apply mul_left_cancel₀ (ne_zero_of_natDegree_gt
    (show 0 < (sc n a).natDegree by rw [deg_sc hn ha];decide))
  unfold diff
  unfold initial at he ⊢
  linear_combination he

theorem rem_identity (hn : n ≠ 0) (ha : 0 < a) (hα : 0 < α) (β γ j u v : ℚ) (k l : ℕ) :
    C (2*α*a) * diff n a α β γ j u v k l =
      (C (remOne n a α β γ u k l) * X + C (n*remZero a α β γ j v k l)) +
      sc n a * C (2*α*a*((k:ℚ)^2*a*(j*n/2)+k*v*(a*n/2))-((l:ℚ)^2+γ*l)*a*n) := by
  apply Polynomial.funext
  intro x
  simp only [diff,initial,sc,mid,haProd,hbProd,eval_mul,eval_add,eval_sub,eval_C,eval_X,
    eval_pow,eval_natCast,remOne,remZero]
  field_simp
  ring

theorem rem_eq (hn : n ≠ 0) (ha : 0 < a) (hα : 0 < α)
    (he : left n a j u v k = right n a α β γ l) :
    remOne n a α β γ u k l = 0 ∧ remZero a α β γ j v k l = 0 := by
  let A := remOne n a α β γ u k l
  let B := remZero a α β γ j v k l
  have hd : sc n a ∣ C A * X + C (n*B) := by
    have hh := dvd_mul_of_dvd_right (diff_dvd hn ha he) (C (2*α*a))
    rw [rem_identity hn ha hα] at hh
    exact (dvd_add_left (dvd_mul_right _ _)).mp hh
  have hz : C A * X + C (n*B) = 0 := by
    by_contra h
    have hh := natDegree_le_of_dvd hd h
    rw [deg_sc hn ha] at hh
    have hd' : (C A*X+C (n*B)).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
      · rw [natDegree_C,natDegree_X]
      · rw [natDegree_C];decide
    omega
  have hb : n*B = 0 := by simpa using congrArg (eval 0) hz
  have ha' : A = 0 := by simpa [hb] using congrArg (eval 1) hz
  exact ⟨ha',(mul_eq_zero.mp hb).resolve_left hn⟩

theorem coeff_eq (hn : n ≠ 0) (ha : 0 < a) (hα : 0 < α) (hγ : γ^2=1)
    (he : left n a j u v k = right n a α β γ l) :
    let A := (k:ℚ)^2*a+k*u
    let B := j+2*k*v
    let L := γ*l
    2*α*a*A + 2*L*(L+1)*β + L*(2*L+1)*α*n = 0 ∧
    α*a*B - 2*L*(L+1) - L*α*β = 0 := by
  obtain ⟨h₁,h₂⟩ := rem_eq hn ha hα he
  unfold remOne at h₁
  unfold remZero at h₂
  dsimp only
  constructor
  · linear_combination h₁ + 2*(l:ℚ)^2*(β+α*n)*hγ
  · linear_combination h₂ - 2*(l:ℚ)^2*hγ

end Dn.Affine
end
end

/-! Source module Dn.AffineLast -/
section
/-! The terminal affine comparison of Section 6. The actual degree
inequalities suffice without any further estimates of leading coefficients. -/
namespace Dn.AffineLast
set_option maxHeartbeats 1600000
variable {n a α β k l A B v ε w : ℚ}

private lemma even_end (hk : 1 ≤ k) (hl : l ≤ -1 ∨ l = 1 ∨ 2 ≤ l)
    (hkl : |l| ≤ k) (hw : |l| * |w| = |l+1|)
    (he : 2*k^2+2*k*w+3*l+2=0) : False := by
  have hk0 : 0 < k := by linarith
  have hh := mul_le_mul_of_nonneg_left (neg_le_abs w) hk0.le
  rcases hl with h|h
  · rw [abs_of_nonpos (show l ≤ 0 by linarith),abs_of_nonpos (show l+1 ≤ 0 by linarith)] at hw
    rw [abs_of_nonpos (show l ≤ 0 by linarith)] at hkl
    have hu : k*|w| ≤ k-1 := by
      apply le_of_mul_le_mul_left _ (show 0 < -l by linarith)
      linarith only [congrArg (fun q : ℚ => k*q) hw,hkl]
    linarith only [he,hh,hu,hkl,sq_nonneg (4*k-5)]
  · have hl1 : 1 ≤ l := by rcases h with h|h <;> linarith
    rw [abs_of_nonneg (show 0 ≤ l by linarith),abs_of_nonneg (show 0 ≤ l+1 by linarith)] at hw
    have hu : |w| ≤ 2 := by
      apply le_of_mul_le_mul_left _ (show 0 < l by linarith)
      linarith only [hw,hl1]
    linarith only [he,hh,mul_le_mul_of_nonneg_left hu hk0.le,hl1,sq_nonneg (k-1)]

private lemma odd_bound {C : ℚ} (hl : l ≤ -1 ∨ 2 ≤ l)
    (hc : 2*|l| ≤ C) :
    0 < (l^2+2)*C^2-6*l*(l+1)*C+6*l^3+3*l^2 := by
  have h1 : 0 ≤ (l^2+2)*(C-2*|l|)^2 := by positivity
  have h2 : 0 ≤ (4*(l^2+2)*|l|-6*l*(l+1))*(C-2*|l|) := by
    refine mul_nonneg ?_ (sub_nonneg.mpr hc)
    rcases hl with h|h
    · rw [abs_of_nonpos (show l ≤ 0 by linarith)]
      have hp : 0 ≤ 2*l^2+3*l+7 := by nlinarith only [sq_nonneg (4*l+3)]
      linarith only [mul_nonneg (show 0 ≤ -l by linarith) hp]
    · rw [abs_of_nonneg (show 0 ≤ l by linarith)]
      have hp : 0 ≤ 2*l^2-3*l+1 := by nlinarith only [h]
      linarith only [mul_nonneg (show 0 ≤ l by linarith) hp]
  rcases hl with h|h
  · rw [abs_of_nonpos (show l ≤ 0 by linarith)] at h1 h2
    have hp : 0 < 4*l^2+18*l+23 := by nlinarith only [sq_nonneg (4*l+9)]
    linarith only [h1,h2,mul_pos (sq_pos_of_ne_zero (show l ≠ 0 by linarith)) hp]
  · rw [abs_of_nonneg (show 0 ≤ l by linarith)] at h1 h2
    have hp : 0 < 4*l^2-6*l-1 := by nlinarith only [h]
    linarith only [h1,h2,mul_pos (sq_pos_of_ne_zero (show l ≠ 0 by linarith)) hp]

private lemma odd_end (hl : l ≤ -1 ∨ l = 1 ∨ 2 ≤ l) (hε : ε^2=1)
    (hv : v^2 ≠ 1) (hb : B+l^2*v+ε*l*(l+1)=0)
    (he : (l^2+2)*B^2+6*ε*l*(l+1)*B+6*l^3+3*l^2=0)
    (hsize : 2*|l| ≤ |B|) : False := by
  by_cases hl1 : l=1
  · subst l
    apply hv
    linear_combination he/3 + (v-B-2*ε)*hb+4*hε
  have hl' : l ≤ -1 ∨ 2 ≤ l := by rcases hl with h|h|h <;> tauto
  have hpos := odd_bound hl' hsize
  rw [sq_abs] at hpos
  have heps : |ε|=1 := by nlinarith only [hε,sq_abs ε,abs_nonneg ε]
  have hneg := neg_le_abs (ε*B)
  rw [abs_mul,heps] at hneg
  have hprod : 0 ≤ l*(l+1) := by rcases hl' with h|h <;> nlinarith
  linarith only [he,hpos,mul_le_mul_of_nonneg_left hneg hprod]

theorem terminal {n a α β k l A B : ℚ}
    (hn : n ≠ 0) (ha : 0 < a) (hα : 0 < α) (hβ : β^2=a^2+n)
    (hab : n*α^2+4*α*β+4=0) (hk : 1 ≤ k) (hl : l ≤ -1 ∨ l = 1 ∨ 2 ≤ l)
    (h1 : 2*α*a*A+2*l*(l+1)*β+l*(2*l+1)*α*n=0)
    (h2 : α*a*B-2*l*(l+1)-l*α*β=0)
    (hshape : (B=0 ∧ ∃ u : ℚ, u^2=β^2 ∧ A=k^2*a+k*u ∧ |l| ≤ k) ∨
      (4*A=a*(B^2-1) ∧ 2*|l| ≤ |B|)) : False := by
  let ε := -(α*β+2)/(a*α)
  let v := β/a
  let P := A/a
  have he : α*(β+ε*a)+2=0 := by
    unfold ε
    field_simp
    ring
  have hε : ε^2=1 := by
    apply mul_left_cancel₀ (show (a*α)^2 ≠ 0 by positivity)
    linear_combination (a*α*ε-α*β-2)*he+α^2*hβ+hab
  have hv : v^2 ≠ 1 := by
    intro h
    unfold v at h
    rw [div_pow,div_eq_iff (by positivity)] at h
    exact hn (by linarith only [h,hβ])
  have ha1 : 2*P+l^2*v^2-ε*l*(l+1)*v-l*(2*l+1)=0 := by
    apply mul_left_cancel₀ (show a^2*α ≠ 0 by positivity)
    have hP : a*P=A := by unfold P; field_simp
    have hv' : a*v=β := by unfold v; field_simp
    rw [mul_zero]
    conv_lhs => rw [show a^2*α*(2*P+l^2*v^2-ε*l*(l+1)*v-l*(2*l+1))=
      2*α*a*(a*P)+α*l^2*(a*v)^2-α*ε*a*l*(l+1)*(a*v)-α*l*(2*l+1)*a^2 by ring,hP,hv']
    linear_combination h1 - l*(l+1)*β*he + l*(2*l+1)*α*hβ
  have ha2 : B+l^2*v+ε*l*(l+1)=0 := by
    apply mul_left_cancel₀ (show a*α ≠ 0 by positivity)
    have hv' : a*v=β := by unfold v; field_simp
    linear_combination h2+l*(l+1)*he+α*l^2*hv'
  rcases hshape with ⟨hb,u,hu,hu',hkl⟩|⟨hA,hsize⟩
  · let w := u/a
    have hl0 : l ≠ 0 := by rcases hl with h|h|h <;> linarith
    have h0 : l*v+ε*(l+1)=0 := by
      apply mul_left_cancel₀ hl0
      linear_combination ha2-hb
    have hw : w^2=v^2 := by unfold w v; rw [div_pow,div_pow,hu]
    have hw' : |l| *|w|=|l+1| := by
      have hh : (l*w)^2=(l+1)^2 := by
        rw [mul_pow,hw,←mul_pow,eq_neg_of_add_eq_zero_left h0,neg_sq,mul_pow,hε,one_mul]
      rw [←abs_mul]
      nlinarith only [hh,sq_abs (l*w),sq_abs (l+1),abs_nonneg (l*w),abs_nonneg (l+1)]
    have hP : P=k^2+k*w := by unfold P w; rw [hu']; field_simp
    apply even_end hk hl hkl hw'
    linear_combination ha1-(l*v-2*ε*(l+1))*h0-2*(l+1)^2*hε-2*hP
  · have hP : 4*P=B^2-1 := by unfold P; field_simp; linear_combination hA
    apply odd_end hl hε hv ha2 _ hsize
    linear_combination 2*l^2*ha1-2*(l^2*v-B-2*ε*l*(l+1))*ha2-
      4*l^2*(l+1)^2*hε-l^2*hP

end Dn.AffineLast
end

/-! Source module Dn.AffineEndDistinct -/
section
/-! Distinctness and uniform exclusion of common values for large s. -/
noncomputable section
namespace Dn.Affine
open Polynomial Filter Set
set_option maxHeartbeats 1300000
variable {n a α β γ j u v : ℚ} {k l : ℕ}

theorem distinct (hn : n ≠ 0) (ha : 0 < a) (hα : 0 < α) (hβ : β^2=a^2+n)
    (hab : n*α^2+4*α*β+4=0) (hk : 0<k) (hl : 0<l)
    (hγ : γ^2=1) (hj : Form a β j u v) :
    left n a j u v k ≠ right n a α β γ l := by
  intro he
  obtain ⟨h₁,h₂⟩ := coeff_eq hn ha hα hγ he
  have hd := deg_right hn ha hα hγ β l
  rw [←he] at hd
  have hl' : γ*l ≤ -1 ∨ γ*l = 1 ∨ 2 ≤ γ*l := by
    rcases sq_eq_one_iff.mp hγ with h|h
    · rw [h,one_mul]
      rcases eq_or_lt_of_le (show 1 ≤ l by omega) with hh|hh
      · right; left; exact_mod_cast hh.symm
      · right; right; exact_mod_cast (show 2 ≤ l by omega)
    · left
      rw [h,neg_one_mul,neg_le_neg_iff]
      exact_mod_cast (show 1 ≤ l by omega)
  apply Dn.AffineLast.terminal (k:=(k:ℚ)) hn ha hα hβ hab (by exact_mod_cast (show 1 ≤ k by omega)) hl' h₁ h₂
  have hgs : |γ| = 1 := by rcases sq_eq_one_iff.mp hγ with h|h <;> simp [h]
  rw [abs_mul γ,hgs,one_mul,abs_of_nonneg (Nat.cast_nonneg l)]
  rcases hj with ⟨rfl,rfl,hu⟩|⟨hj,η,hη,rfl,rfl⟩
  · have hh := hd.trans (deg_unshifted hn ha u k)
    exact Or.inl ⟨by ring,u,hu,rfl,by exact_mod_cast (show l ≤ k by omega)⟩
  · right
    have hj' : |j|=1 := by rcases sq_eq_one_iff.mp hj with h|h <;> simp [h]
    have hform : j+2*(k:ℚ)*(η*j)=j*(1+2*k*η) := by ring
    rw [hform,mul_pow,hj,abs_mul j,hj']
    constructor
    · linear_combination -4*a*(k:ℚ)^2*hη
    · rcases sq_eq_one_iff.mp hη with hη|hη
      · have hh := hd.trans (deg_left hn ha j _ _ k)
        rw [hη,mul_one,one_mul,abs_of_pos (by positivity)]
        exact_mod_cast (show 2*l ≤ 1+2*k by omega)
      · rw [hη,neg_one_mul,neg_one_mul] at hd
        have hh := hd.trans (deg_short hn ha j hk)
        have hk' : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        have hh' : 2*(l:ℚ)+1 ≤ 2*k := by exact_mod_cast (show 2*l+1 ≤ 2*k by omega)
        rw [hη,one_mul,abs_of_neg (by linarith only [hk'] : 1+2*(k:ℚ)*(-1)<0)]
        linarith only [hh']

theorem eventually_ne (hn : n ≠ 0) (ha : 0 < a) (hα : 0 < α) (hβ : β^2=a^2+n)
    (hab : n*α^2+4*α*β+4=0) (m : ℕ) :
    ∀ᶠ s : ℚ in atTop, ∀ {k l : ℕ} {j u v γ : ℚ}, 0 < k → k ≤ m → 0 < l → l ≤ m →
      γ^2=1 → Form a β j u v →
      eval s (left n a j u v k) ≠ eval s (right n a α β γ l) := by
  let I := Icc 1 m
  let J : Set ℚ := {0,1,-1}
  let U : Set ℚ := {β,-β,a,-a}
  let G : Set ℚ := {1,-1}
  have hi : I.Finite := finite_Icc _ _
  have hj : J.Finite := by simp [J]
  have hu : U.Finite := (((finite_singleton (-a)).insert a).insert (-β)).insert β
  have hg : G.Finite := by simp [G]
  have h : ∀ᶠ s : ℚ in atTop, ∀ k ∈ I, ∀ l ∈ I, ∀ j ∈ J, ∀ u ∈ U, ∀ v ∈ J, ∀ γ ∈ G,
      γ^2=1 → Form a β j u v →
      eval s (left n a j u v k) ≠ eval s (right n a α β γ l) := by
    refine (eventually_all_finite hi).2 fun k hk =>
      (eventually_all_finite hi).2 fun l hl =>
      (eventually_all_finite hj).2 fun j _ =>
      (eventually_all_finite hu).2 fun u _ =>
      (eventually_all_finite hj).2 fun v _ =>
      (eventually_all_finite hg).2 fun γ _ => ?_
    by_cases hγ : γ^2=1
    · by_cases hf : Form a β j u v
      · have hd := distinct hn ha hα hβ hab hk.1 hl.1 hγ hf
        obtain ⟨R,hR⟩ := (finite_setOf_isRoot (sub_ne_zero.mpr hd)).bddAbove
        filter_upwards [eventually_gt_atTop R] with s hs
        intro _ _ he
        exact hs.not_le (hR (show IsRoot (left n a j u v k-right n a α β γ l) s
          by rw [IsRoot,eval_sub,he,sub_self]))
      · exact Eventually.of_forall fun _ _ hf' => False.elim (hf hf')
    · exact Eventually.of_forall fun _ hγ' => False.elim (hγ hγ')
  filter_upwards [h] with s hs
  intro k l j u v γ hk hkm hl hlm hγ hf
  have hG : γ ∈ G := by simpa [G] using sq_eq_one_iff.mp hγ
  have hmem : j ∈ J ∧ u ∈ U ∧ v ∈ J := by
    rcases hf with ⟨rfl,rfl,hu⟩|⟨hj,η,hη,rfl,rfl⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with h|h <;> simp [J,U,h]
    · rcases sq_eq_one_iff.mp hj with h|h <;>
        rcases sq_eq_one_iff.mp hη with h'|h' <;> simp [J,U,h,h']
  exact hs k ⟨hk,hkm⟩ l ⟨hl,hlm⟩ j hmem.1 u hmem.2.1 v hmem.2.2 γ hG hγ hf

end Dn.Affine
end
end

/-! Source module Dn.AffineEndEval -/
section
/-! Explicit normalization of the two seeds and evaluation of the two
polynomials at a solution on the affine locus. -/
noncomputable section
namespace Dn.Affine
open Polynomial
set_option maxHeartbeats 1300000
variable {n a b c α β r s t w w' f e u v R J : ℚ}

private theorem sign_of_sq {x y : ℚ} (h : x^2=y^2) :
    ∃ ε : ℚ, ε^2=1 ∧ x=ε*y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact ⟨1,by norm_num,by simpa using h⟩
  · exact ⟨-1,by norm_num,by simpa using h⟩

theorem normalize (hR : R ≠ 0) (hc : 0 < c) (hβ : β^2=a^2+n)
    (hs : s^2=a*c+n) (hr : r^2=a*b+n)
    (hw : w^2=c*f+n*R^2) (hw' : w'^2=c*e+n*R^2)
    (hu : u^2=a*f+n*R^2) (hv : v^2=b*e+n*R^2)
    (hj : w=w'+J*c) (he : e=R^2*a) (hJ : J=0 ∨ J^2=R^2) :
    ∃ T γ j U V : ℚ, γ^2=1 ∧ Form a β j U V ∧ T*w'=s ∧ T*v=γ*r ∧
      T*w=s+j*c ∧ T*u=U+V*s := by
  have hw₂ : w'^2=(R*s)^2 := by rw [hw',he,mul_pow,hs]; ring
  have hv₂ : v^2=(R*r)^2 := by rw [hv,he,mul_pow,hr]; ring
  obtain ⟨ε,hε,hε'⟩ := sign_of_sq hw₂
  obtain ⟨δ,hδ,hδ'⟩ := sign_of_sq hv₂
  let T := ε/R
  let j := T*J
  have ht : T^2*R^2=1 := by unfold T; rw [div_pow,hε]; field_simp
  have hz : T*w'=s := by unfold T; rw [hε']; field_simp;linear_combination R*s*hε
  have hv' : T*v=ε*δ*r := by unfold T;rw [hδ']; field_simp;ring
  have hj' : T*w=s+j*c := by rw [hj,mul_add,hz,mul_assoc T J c]
  have hγ : (ε*δ)^2=1 := by rw [mul_pow,hε,hδ,one_mul]
  have hf : T^2*f=a+2*j*s+j^2*c := by
    apply mul_left_cancel₀ hc.ne'
    have h₀ : (s+j*c)^2=T^2*w^2 := by rw [←hj',mul_pow]
    linear_combination -h₀-T^2*hw+hs-n*ht
  have hu' : (T*u)^2=a*(a+2*j*s+j^2*c)+n := by
    linear_combination T^2*hu+a*hf+n*ht
  rcases hJ with hJ|hJ
  · have hj0 : j=0 := by unfold j;rw [hJ,mul_zero]
    refine ⟨T,ε*δ,j,T*u,0,hγ,Or.inl ⟨hj0,rfl,?_⟩,hz,hv',hj',by ring⟩
    rw [hu',hj0,hβ]
    ring
  · have hj2 : j^2=1 := by unfold j; rw [mul_pow,hJ,ht]
    have hu₂ : (T*u)^2=(a+j*s)^2 := by
      linear_combination hu' - j^2*hs - n*hj2
    obtain ⟨η,hη,hη'⟩ := sign_of_sq hu₂
    exact ⟨T,ε*δ,j,η*a,η*j,hγ,Or.inr ⟨hj2,η,hη,rfl,rfl⟩,hz,hv',hj',
      by rw [hη'];ring⟩

theorem eval_scaled (hn : n ≠ 0) (ha : 0 < a) (hs : s^2=a*c+n) :
    eval s (sc n a) = 2*c/n := by
  simp only [sc,eval_mul,eval_C,eval_sub,eval_pow,eval_X,hs]
  field_simp
  ring

theorem eval_mid (ha : 0 < a) (hα : 0 < α) (hr : r^2=a*b+n)
    (haff : s=α*r^2+β) : eval s (mid n a α β)=b := by
  simp only [mid,eval_mul,eval_C,eval_sub,eval_X,haff,hr]
  field_simp
  ring

theorem eval_left (hn : n ≠ 0) (ha : 0 < a) (hs : s^2=a*c+n)
    {T j U V : ℚ} (hw : T*w=s+j*c) (hu : T*u=U+V*s) (k : ℕ) :
    eval s (left n a j U V k) = Z (2*c/n) a (T*w) (T*s*u) k := by
  have hi : eval s (initial n a j) = T*w := by
    rw [initial,eval_add,eval_X,eval_mul,eval_C,eval_scaled hn ha hs,hw]
    field_simp; ring
  have hh : eval s (haProd U V) = T*s*u := by
    simp only [haProd,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    linear_combination -s*hu
  rw [left,eval_Z,hi,hh,eval_scaled hn ha hs,eval_C]

theorem eval_right (hn : n ≠ 0) (ha : 0 < a) (hα : 0 < α)
    (hs : s^2=a*c+n) (hr : r^2=a*b+n) (haff : s=α*r^2+β)
    (ht : a*t=r*(s-α*n/2)) {T γ : ℚ}
    (hw : T*w'=s) (hv : T*v=γ*r) (l : ℕ) :
    eval s (right n a α β γ l) = Z (2*c/n) b (T*w') (T*t*v) l := by
  have hm := eval_mid ha hα hr haff
  have hh : eval s (hbProd n a α β γ) = T*t*v := by
    rw [hbProd,eval_mul,eval_C,eval_add,eval_mul,hm,eval_X,eval_mul,eval_C,eval_add,eval_X,eval_C]
    rw [mul_right_comm T t v,hv]
    field_simp
    linear_combination -γ*(2*r*ht+2*s*hr+n*haff)
  rw [right,eval_Z,eval_scaled hn ha hs,hm,eval_X,hh,hw]

end Dn.Affine
end
end

/-! Source module Dn.CentralPower -/
section
/-! Reversal of the scaled integral Pell reduction as a scalar recurrence. -/
namespace Dn.Affine
open Descent.Pell Growing
set_option maxHeartbeats 1300000
variable {n p c s x z w u : ℤ} {k m : ℕ}

private theorem reverse_run (hn : n ≠ 0) (hs : s^2=p*c+n) (u w : ℤ) (T : ℚ) (k : ℕ) :
    (n:ℚ)^k * Z (2*c/(n:ℚ)) p (T*w) (T*s*u) k =
      T*(run n p c s (u,w) k).2 := by
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  induction k using Nat.twoStepInduction with
  | zero => simp [run,Z]
  | one =>
    simp only [run,Z,step]
    push_cast
    field_simp
    ring
  | more k ih jh =>
    have h : (run n p c s (u,w) (k+2)).2 =
        2*(n+2*c*p)*(run n p c s (u,w) (k+1)).2-n^2*(run n p c s (u,w) k).2 := by
      rw [run,run]
      dsimp only [step]
      linear_combination 4*p*c*(run n p c s (u,w) k).2*hs
    rw [h,Z]
    push_cast
    rw [show T * (2 * ((n:ℚ) + 2*c*p) * (run n p c s (u,w) (k+1)).2 -
        (n:ℚ)^2*(run n p c s (u,w) k).2) =
        2 * ((n:ℚ) + 2*c*p)*(T*(run n p c s (u,w) (k+1)).2) -
        (n:ℚ)^2*(T*(run n p c s (u,w) k).2) by ring, ←jh, ←ih, pow_add, pow_succ]
    field_simp
    ring

theorem reverse_even (hn : n ≠ 0) (hs : s^2=p*c+n) (hk : k ≤ m)
    (hw : w=n^(m-k)*W p c s x z (2*k))
    (hu : u=n^(m-k)*U p c s x z (2*k)) (T : ℚ) :
    Z (2*c/(n:ℚ)) p (T*w) (T*s*u) k = T*(n:ℚ)^m*z := by
  have hi := congrArg Prod.snd (inverse_run hs (x,z) k)
  rw [←reduce_even hs] at hi
  change (run n p c s (U p c s x z (2*k),W p c s x z (2*k)) k).2 = n^(2*k)*z at hi
  have hh := reverse_run hn hs (U p c s x z (2*k)) (W p c s x z (2*k)) (T*n^(m-k)) k
  rw [hi] at hh
  push_cast at hh
  rw [show (n:ℚ)^(2*k)=(n:ℚ)^k*n^k by rw [←pow_add,two_mul]] at hh
  apply mul_left_cancel₀ (pow_ne_zero k (show (n:ℚ) ≠ 0 by exact_mod_cast hn))
  rw [hw,hu]
  push_cast
  rw [←mul_assoc, ←mul_assoc (T*s),mul_right_comm T (s:ℚ) ((n:ℚ)^(m-k)),hh,
    show (n:ℚ)^m=(n:ℚ)^(m-k)*n^k by rw [←pow_add,Nat.sub_add_cancel hk]]
  ring

end Dn.Affine
end

/-! Source module Dn.AffineEnd -/
section
/-!
The separated central case closes by polynomial comparison. For fixed
affine parameters, the two expressions for z range over finite families
of polynomials in s. Their difference is nonzero by the degree and
coefficient constraints, so a common value forces s (and hence b) bounded.
-/
namespace Dn.Growing
open Filter
set_option maxHeartbeats 1500000

theorem affine_end {n a : ℤ} (hn : n ≠ 0) (ha : 0 < a) (m : ℕ) : AffineEnd n a m := by
  intro α β hα hβ hab
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have ha' : (0:ℚ) < a := by exact_mod_cast ha
  obtain ⟨S,hS⟩ := eventually_atTop.1 (Dn.Affine.eventually_ne hn' ha' hα hβ hab m)
  obtain ⟨B,hB⟩ := exists_int_gt S
  refine ⟨B^2+|n|,?_⟩
  intro b c r s t d x y z w w' e f i j J hb hbc hs0 hs ht hr haff ht'
    hw hw' hi hj hwj he hJ
  have hc : 0 < c := by linarith only [hb,hbc,sq_nonneg B,abs_nonneg n]
  have hs' : B < s := by
    by_contra! h
    linarith only [pow_le_pow_left₀ hs0 h 2,hb,hbc,hs,neg_le_abs n,
      le_mul_of_one_le_left hc.le (show 1 ≤ a by omega)]
  have hsS := hB.trans (show (B:ℚ) < s by exact_mod_cast hs')
  obtain ⟨k,u,hk,hkm,hu,_,_,hwk,huk⟩ := hi
  obtain ⟨l,v,hl,hlm,hv,_,_,hwl,hvl⟩ := hj
  have hpow : n^(2*m+1)=n*(n^m)^2 := by rw [pow_succ,←pow_mul,Nat.mul_comm m,mul_comm]
  rw [hpow] at hw hw' hu hv
  have hsq : (s:ℚ)^2=(a:ℚ)*c+n := by exact_mod_cast hs
  have hrq : (r:ℚ)^2=(a:ℚ)*b+n := by exact_mod_cast hr
  obtain ⟨T,γ,J',U',V',hγ,hform,h₁,h₂,h₃,h₄⟩ :=
    Dn.Affine.normalize (w:=(w:ℚ)) (w':=(w':ℚ)) (e:=(e:ℚ)) (f:=(f:ℚ))
      (u:=(u:ℚ)) (v:=(v:ℚ)) (J:=(J:ℚ)) (pow_ne_zero m hn') (by exact_mod_cast hc)
      hβ hsq hrq (by exact_mod_cast hw) (by exact_mod_cast hw') (by exact_mod_cast hu)
      (by exact_mod_cast hv) (by exact_mod_cast hwj) (by exact_mod_cast he) (by exact_mod_cast hJ)
  apply hS s hsS.le hk (by omega) hl (by omega) hγ hform
  rw [Dn.Affine.eval_left hn' ha' hsq h₃ h₄,
    Dn.Affine.eval_right hn' ha' hα hsq hrq haff ht' h₁ h₂,
    Dn.Affine.reverse_even hn hs (show k≤m by omega) hwk huk T,
    Dn.Affine.reverse_even hn ht (show l≤m by omega) hwl hvl T]

end Dn.Growing
end

/-! Source module Dn.TheoremSeven -/
section
/-! Theorem 7 for every real exponent. These declarations require only
that the integer shift is not an integer square. -/
namespace Dn

theorem fixed_slices {n : ℤ} (hn : ¬Square n) : FixedSlices n :=
  fun M _ _a ha => fixed_slice_of_affine hn ha M
    (Growing.affine_end (nonsquare_ne_zero hn) ha _)

theorem finite_slices {n : ℤ} (hn : ¬Square n) : FiniteSlices n :=
  slices_of_fixed hn (fixed_slices hn)

theorem theorem_seven {n : ℤ} (hn : ¬Square n) (M : ℝ) :
    {p : Quad | Valid n p ∧ (p.d:ℝ) ≤ (p.c:ℝ)^M}.Finite :=
  real_slices (finite_slices hn) M

theorem escape {n : ℤ} (hn : ¬Square n) {s : ℕ → Quad}
    (hv : ∀ i, Valid n (s i))
    (hc : Filter.Tendsto (fun i => (s i).c) Filter.atTop Filter.atTop) :
    Escape n s :=
  escape_of_finiteSlices (finite_slices hn) hv hc

theorem bounded_of_upper {n : ℤ} (hn : ¬Square n) (hu : PolyUpper n) :
    BoundedCount n :=
  finish_direct (nonsquare_ne_zero hn) (finite_slices hn) hu

end Dn
end

/-! Source module Dn.ThirdFinish -/
section
/-! Section 3 for all quadruples, including those outside the large
window in the explicit approximation estimate. -/

namespace Dn
open Set

/-- Absorb the finite polynomial window into the constant. -/
theorem third_uniform {n : ℤ} (hn : ¬Square n) :
    ∃ C : ℤ, 0 < C ∧ ∀ p : Quad, Valid n p → p.c ≤ (C*p.b)^360 := by
  obtain ⟨B,hB⟩ := (((finite_slices hn) 360).image Quad.c).bddAbove
  let C := max B (max 3000 |n|)
  have hC : 3000 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C,by omega,?_⟩
  intro p hp
  have hb : 1 ≤ p.b := hp.pos.trans hp.ab
  have hc : C ≤ C*p.b := le_mul_of_one_le_right (by omega) hb
  rcases le_or_gt p.d (p.c^360) with hd|hd
  · have hh : p.c ≤ B := hB ⟨p,⟨hp,hd⟩,rfl⟩
    have hu := pow_le_pow_right₀ (show 1 ≤ C*p.b by omega) (by decide : (1:ℕ) ≤ 360)
    rw [pow_one] at hu
    exact ((hh.trans (le_max_left _ _)).trans hc).trans hu
  · exact (third_explicit hn p hp hd).trans
      (pow_le_pow_left₀ (mul_nonneg (by omega) (by omega))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by omega)) _)

/-- Bounding b suffices without any condition on d. -/
theorem finite_bounded_second {n : ℤ} (hn : ¬Square n) (B : ℤ) :
    {p : Quad | Valid n p ∧ p.b ≤ B}.Finite := by
  obtain ⟨C,hC,h⟩ := third_uniform hn
  apply (finite_bounded_third (nonsquare_ne_zero hn) ((C*B)^360).toNat).subset
  rintro p ⟨hp,hb⟩
  have hp0 := hp.pos.trans hp.ab
  refine ⟨hp,?_⟩
  have he := (h p hp).trans (pow_le_pow_left₀ (mul_pos hC hp0).le
    (mul_le_mul_of_nonneg_left hb hC.le) 360)
  exact he.trans (Int.self_le_toNat _)

theorem finite_first_two {n : ℤ} (hn : ¬Square n) (a b : ℤ) :
    {p : Quad | Valid n p ∧ p.a=a ∧ p.b=b}.Finite := by
  apply (finite_bounded_second hn b).subset
  exact fun _ hp => ⟨hp.1,hp.2.2.le⟩

/-- The two prescribed entries may occupy arbitrary positions. -/
theorem finite_fixed_pair {n : ℤ} (hn : ¬Square n) {a b : ℤ} (hab : a ≠ b) :
    {p : Quad | Valid n p ∧ a ∈ [p.a,p.b,p.c,p.d] ∧ b ∈ [p.a,p.b,p.c,p.d]}.Finite := by
  apply (finite_bounded_second hn (max a b)).subset
  rintro p ⟨hp,h1,h2⟩
  refine ⟨hp,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h1 h2
  have := hp.bc
  have := hp.cd
  omega

end Dn
end

/-! Source module Dn.SecondLevels -/
section
/-! Initial logarithmic levels for the second proof. The second and
third coordinates are positive before any boundary argument. -/

noncomputable section
namespace Dn.Second
open Direction Set Filter Topology

def H (s : ℕ → Quad) (i : ℕ) := Real.log (s i).c

structure Limits (s : ℕ → Quad) (p : Point) : Prop where
  a : Level (H s) (fun i => (s i).a) p.x
  b : Level (H s) (fun i => (s i).b) p.y
  c : Level (H s) (fun i => (s i).c) p.z

theorem height_top {n : ℤ} {s : ℕ → Quad} (h : Escape n s) :
    Tendsto (H s) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_intCast_atTop_atTop.comp h.c_top)

variable {n : ℤ} {s : ℕ → Quad} {p : Point}

/-- The chosen height determines the last coordinate. -/
theorem Limits.last (h : Escape n s) (l : Limits s p) : p.z = 1 := by
  apply tendsto_nhds_unique l.c.2
  apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
  filter_upwards [(height_top h).eventually (eventually_gt_atTop 0)] with i hi
  exact (div_self hi.ne').symm

/-- The order on the original entries remains weakly ordered in the limit. -/
theorem Limits.ordered (h : Escape n s) (l : Limits s p) : 0 ≤ p.x ∧ p.x ≤ p.y ∧ p.y ≤ 1 := by
  have hh := height_top h
  have hxy : p.x ≤ p.y := by
    apply le_of_tendsto_of_tendsto l.a.2 l.b.2
    filter_upwards [hh.eventually (eventually_gt_atTop 0)] with i hi
    apply div_le_div_of_nonneg_right _ hi.le
    exact Real.log_le_log (by exact_mod_cast (h.valid i).pos) (by exact_mod_cast (h.valid i).ab.le)
  have hyz : p.y ≤ p.z := by
    apply le_of_tendsto_of_tendsto l.b.2 l.c.2
    filter_upwards [hh.eventually (eventually_gt_atTop 0)] with i hi
    apply div_le_div_of_nonneg_right _ hi.le
    exact Real.log_le_log (by exact_mod_cast ((h.valid i).pos.trans (h.valid i).ab))
      (by exact_mod_cast (h.valid i).bc.le)
  exact ⟨l.a.nonneg hh,hxy,hyz.trans (l.last h).le⟩

/-- Effective separation of the second initial level from zero. -/
theorem Limits.second_lower (hn : ¬Square n) (h : Escape n s) (l : Limits s p) :
    1 ≤ 360*p.y := by
  obtain ⟨C,hC,hbound⟩ := third_uniform hn
  have hC0 : (0:ℝ) < C := by exact_mod_cast hC
  have ht := height_top h
  have hsmall := (tendsto_const_nhds (x:=Real.log C)).div_atTop ht
  have hu := (hsmall.add l.b.2).const_mul (360:ℝ)
  rw [zero_add] at hu
  rw [← l.last h]
  apply le_of_tendsto_of_tendsto l.c.2 hu
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  have hv := h.valid i
  have ha : (0:ℝ) < (s i).b := by exact_mod_cast (hv.pos.trans hv.ab)
  have hc : (0:ℝ) < (s i).c := by exact_mod_cast ((hv.pos.trans hv.ab).trans hv.bc)
  have hb : ((s i).c:ℝ) ≤ ((C:ℝ)*(s i).b)^360 := by exact_mod_cast hbound _ hv
  have hh := Real.log_le_log hc hb
  rw [Real.log_pow,Real.log_mul hC0.ne' ha.ne'] at hh
  push_cast at hh
  have he := div_le_div_of_nonneg_right hh hi.le
  rwa [mul_div_assoc,add_div] at he

theorem Limits.second_pos (hn : ¬Square n) (h : Escape n s) (l : Limits s p) :
    0 < p.y := by linarith only [l.second_lower hn h]

theorem Limits.middle_grows (hn : ¬Square n) (h : Escape n s) (l : Limits s p) :
    Tendsto (fun i => ((s i).b:ℝ)) atTop atTop :=
  l.b.grows (height_top h) (l.second_pos hn h)

end Dn.Second
end
end

/-! Source module Dn.Independence -/
section
/-!
The omitted-column argument of §8 in a differential field. Induct on the
size of a family. A dependence at the next size can be normalized by a
nonzero coordinate. Differentiating gives a homogeneous system one size
smaller, so the normalized coefficients are constants. Cramer's rule
then contradicts separation of the monomial orders at some place.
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

structure Place (δ : K → K) where
  ord : K → ℤ
  mul : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → ord (a*b) = ord a + ord b
  const : ∀ {a : K}, a ≠ 0 → δ a = 0 → ord a = 0

def Controlled (A : ℕ → ι → K) {δ : K → K} (w : Place δ) (L : ℤ) (N : ℕ) : Prop :=
  ∀ (n : ℕ), n < N → ∀ p : Fin n → ι, (firstRows A p).det ≠ 0 →
    |w.ord (firstRows A p).det| ≤ L

def Separated (A : ℕ → ι → K) (M : ι → K) (δ : K → K) (N : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∃ (w : Place δ) (L : ℤ),
    Controlled A w L N ∧ 2*L < |w.ord (M i) - w.ord (M j)|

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
      field_simp
      ring
    · simp [firstRows,Function.update_apply,hli,Matrix.updateCol_apply]
  rw [he,det_updateCol_sum,smul_eq_mul]
  unfold c
  field_simp

theorem independent (A : ℕ → ι → K) (M f : ι → K) (δ : K → K) (b : ℕ → K)
    (h0 : δ 0 = 0) (ha : ∀ a b, δ (a+b) = δ a + δ b)
    (hm : ∀ a b, δ (a*b) = δ a*b + a*δ b)
    (hf : ∀ j, f j ≠ 0) (hM : ∀ j, M j ≠ 0) (hb : ∀ i, b i ≠ 0)
    (scale : ∀ i j, b i * δ^[i] (f j) = M j * A i j)
    {N : ℕ} (sep : Separated A M δ N) {n : ℕ} (hn : n ≤ N)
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
    have hnz := mul_ne_zero (mul_ne_zero hi (hM (u i))) hdet
    have hnz' : (firstRows A (Function.update u i (p j))).det ≠ 0 := by
      intro ht
      rw [ht,mul_zero] at he
      exact hnz he.symm
    obtain ⟨w,L,hw,hsep⟩ := sep (u i) (p j) (hp.ne (j.succAbove_ne i))
    have hu := hw n hn u hdet
    have ht := hw n hn _ hnz'
    have hh := congrArg w.ord he
    rw [w.mul (hM _) hnz', w.mul (mul_ne_zero hi (hM _)) hdet, w.mul hi (hM _),
      w.const hi (hconst i)] at hh
    rw [abs_le] at hu ht
    exact hsep.not_le (abs_le.mpr (by constructor <;> linarith))

end Dn.Curve
end
end

/-! Source module Dn.IndependentDirect -/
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

/-! Source module Dn.Dirichlet -/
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
    · linear_combination Int.ediv_add_emod y M - Int.ediv_add_emod x M
    · have h₁ := Int.ediv_add_emod (x%M) E
      have h₂ := Int.ediv_add_emod (y%M) E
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

/-! Source module Dn.Sylvester -/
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
    simp [row, deficit, Fin.isLt]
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

/-- An intersection bound at an arbitrary point with the height calculation
kept entirely on the original resultant. -/
theorem order_at_point [Nontrivial S] (f : R →+* S) (u v : S)
    {P Q : (R[X])[X]} {a b m n : ℕ} (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ n)
    (ha : a ≤ m) (hb : b ≤ n) (hP : HasOrder X a (translate f u v P))
    (hQ : HasOrder X b (translate f u v Q)) :
    (X-C u) ^ (a*b) ∣ (resultant P Q m n).map f := by
  have h := power_dvd_resultant ha hb hP hQ
  rw [resultant_translate f u v hp hq] at h
  have h' := (compRingHom (X-C u)).map_dvd h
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
    simp [row, deficit, Fin.isLt]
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
  have h' := (compRingHom (X-C u)).map_dvd he
  simp only [coe_compRingHom_apply, pow_comp, X_comp, comp_assoc, add_comp,
    C_comp, sub_add_cancel, comp_X] at h'
  exact h'

end Dn.Sylvester
end
end

/-! Source module Dn.Resultant -/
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
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i _
    simp only [matrix, Matrix.of_apply, Fin.coe_castAdd, i.isLt, if_true]
    exact (N.partial_l1_le _ _).trans (N.l1_X_pow_mul_le _ _)
  · rw [show N.l1 Q ^ m = ∏ _i : Fin m, N.l1 Q by simp]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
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
  have hne : P.derivative ≠ 0 := fun h0 => hd (natDegree_eq_zero_of_derivative_eq_zero h0)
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

/-! Source module Dn.RootBound -/
section
/-!
Large real roots of high multiplicity. For the univariate lower bounds
in section 8 we can avoid integration on the circle. Dividing by a linear
factor with a large real root contracts each coefficient in sup norm.
The loss of one unit in the base is immaterial as |x| tends to infinity.
-/
noncomputable section
namespace Dn
open Polynomial

theorem linear_factor_contraction {x B : ℝ} (hx : 1 < |x|) {Q : ℝ[X]}
    (h : ∀ i, |((X - C x) * Q).coeff i| ≤ B) :
    ∀ i, |Q.coeff i| ≤ B / (|x| - 1) := by
  have hd : 0 < |x| - 1 := by linarith
  intro i
  induction i with
  | zero =>
    have h₀ := h 0
    rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, abs_neg, abs_mul] at h₀
    rw [le_div_iff₀ hd]
    nlinarith [abs_nonneg (Q.coeff 0)]
  | succ i ih =>
    have hs := h (i+1)
    rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, abs_sub_comm] at hs
    have hi := (abs_sub_abs_le_abs_sub _ _).trans hs
    rw [abs_mul] at hi
    have id : B / (|x| - 1) * (|x| - 1) = B := div_mul_cancel₀ _ hd.ne'
    apply le_of_mul_le_mul_left _ (show 0 < |x| by linarith)
    linarith

theorem leading_bound_of_root_power {x B : ℝ} (hx : 1 < |x|) {r : ℕ} {P : ℝ[X]}
    (hd : (X - C x) ^ r ∣ P) (h : ∀ i, |P.coeff i| ≤ B) :
    |P.leadingCoeff| * (|x| - 1) ^ r ≤ B := by
  induction r generalizing P B with
  | zero =>
    rw [pow_zero, mul_one]
    exact h P.natDegree
  | succ r ih =>
    obtain ⟨Q, rfl⟩ := hd
    rw [pow_succ', mul_assoc] at h ⊢
    have h' := ih (P := (X - C x) ^ r * Q) (dvd_mul_right _ _)
      (linear_factor_contraction hx h)
    rw [leadingCoeff_mul, (monic_X_sub_C x).leadingCoeff, one_mul, pow_succ, ← mul_assoc]
    exact (le_div_iff₀ (by linarith : 0 < |x| - 1)).mp h'

theorem root_power_height {x B : ℝ} (hx : 1 < |x|) {r : ℕ} {P : ℤ[X]} (hp : P ≠ 0)
    (hd : (X - C x) ^ r ∣ P.map (Int.castRingHom ℝ))
    (h : ∀ i, |(P.coeff i : ℝ)| ≤ B) :
    (|x| - 1) ^ r ≤ B := by
  have hlead : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hn : (Int.castRingHom ℝ) P.leadingCoeff ≠ 0 := by
    change (P.leadingCoeff : ℝ) ≠ 0
    exact_mod_cast hlead
  have he := leading_bound_of_root_power hx hd (B := B) (fun i => by
    rw [coeff_map]
    exact h i)
  rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hn] at he
  have h1 : (1:ℝ) ≤ |(Int.castRingHom ℝ) P.leadingCoeff| := by
    change (1:ℝ) ≤ |(P.leadingCoeff : ℝ)|
    exact_mod_cast Int.one_le_abs hlead
  exact (le_mul_of_one_le_left (pow_nonneg (sub_nonneg.mpr hx.le) _) h1).trans he

end Dn
end
end

/-! Source module Dn.Graph -/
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

theorem coeff_le_l1 (T : ℤ[X]) (i : ℕ) :
    |(T.coeff i : ℝ)| ≤ (Size.int.l1 T : ℝ) := by
  rw [← Int.cast_abs, ← Int.cast_natAbs]
  apply Nat.cast_le.mpr
  by_cases h : T.coeff i = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun j => (T.coeff j).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_support_iff.mpr h)

end Sylvester
open Sylvester

theorem coprime_at_nonzero {t : ℝ[X]} {x : ℝ} (ht : t.eval x ≠ 0) :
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
    (M : Matrix ι ι ℝ[X]) (e : ι → ℝ[X]) (x : ℝ) (r : ℕ)
    (j : ι) (hj : (e j).eval x ≠ 0)
    (hr : ∀ i, (X - C x)^r ∣ ∑ k, M i k * e k) :
    (X - C x)^r ∣ M.det :=
  (coprime_at_nonzero hj).pow_left.dvd_of_dvd_mul_right
    (dvd_det_mul_of_mulVec M e _ hr j)

/-- Coefficient change from integers and substitution of a polynomial graph. -/
def graphHom (v : ℝ[X]) : (ℤ[X])[X] →+* ℝ[X] :=
  eval₂RingHom (mapRingHom (Int.castRingHom ℝ)) v

/-- Finite version of the final contradiction of Theorem 8.
The determinant is taken over integers *before* evaluating on the graph.
The degree parameters can include padding, even when W has degree zero.
A nonzero resultant is incompatible with the indicated small heights. -/
theorem graph_height {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ℤ[X])[X]) (W : Matrix ι ι (ℤ[X])[X])
    (v : ℝ[X]) (e : ι → ℝ[X]) (j : ι)
    {x : ℝ} (hx : 1 < |x|) {r m n : ℕ}
    (hm : F.natDegree ≤ m) (hn : W.det.natDegree ≤ n) (hpos : 0 < n+m)
    (hne : resultant F W.det m n ≠ 0)
    (hj : (e j).eval x ≠ 0)
    (hF : (X - C x)^r ∣ graphHom v F)
    (hW : ∀ i, (X - C x)^r ∣ ∑ k, graphHom v (W i k) * e k) :
    (|x|-1)^r ≤ (Size.int.poly.l1 F : ℝ)^n * (Size.int.poly.l1 W.det : ℝ)^m := by
  have hdet : (X - C x)^r ∣ graphHom v W.det := by
    rw [RingHom.map_det]
    exact order_original_det _ e x r j hj hW
  have hd := dvd_resultant_of_eval (mapRingHom (Int.castRingHom ℝ)) v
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

/-! Source module Dn.SmallCurve -/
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

def Vanishes (P : (ℤ[X])[X]) (x y : ℝ) (r : ℕ) : Prop :=
  ∀ i j : ℕ, i + j < r →
    ((translate (Int.castRingHom ℝ) x y P).coeff j).coeff i = 0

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

theorem leading_order {P : (ℤ[X])[X]} {x y : ℝ} {r : ℕ}
    (h : Vanishes P x y r) :
    (X-C x)^(r-P.natDegree) ∣ P.leadingCoeff.map (Int.castRingHom ℝ) := by
  have hh := hasOrder_iff_coeff.mpr h P.natDegree
  unfold translate at hh
  rw [top_shift _ _ natDegree_map_le, coeff_map, coeff_natDegree] at hh
  change X ^ (r-P.natDegree) ∣
    (P.leadingCoeff.map (Int.castRingHom ℝ)).comp (X+C x) at hh
  have ht := (compRingHom (X-C x)).map_dvd hh
  simpa only [coe_compRingHom_apply, pow_comp, X_comp, comp_assoc, add_comp,
    C_comp, sub_add_cancel, comp_X] using ht

theorem height_le_of_order {P : (ℤ[X])[X]} {x y : ℝ} {r : ℕ}
    (hx : 1 < |x|) (hp : Irreducible P) (h : Vanishes P x y r) :
    (|x|-1) ^ (r-P.natDegree) ≤ (bheight P : ℝ) := by
  apply (root_power_height hx (leadingCoeff_ne_zero.mpr hp.ne_zero)
    (leading_order h) (coeff_le_l1 _)).trans
  exact Nat.cast_le.mpr (leading_height_le P)

/-- The determinant and its norm are taken over the integers. Only the
order calculation moves the point to the origin and extends scalars. -/
theorem derivative_height {P : (ℤ[X])[X]} {x y : ℝ} {r : ℕ}
    (hx : 1 < |x|) (hp : Irreducible P)
    (hr : 0 < r) (hd : r ≤ P.natDegree) (h : Vanishes P x y r) :
    (|x|-1)^(r*(r-1)) ≤ (bheight P : ℝ)^(P.natDegree-1) *
      (P.natDegree * (bheight P : ℝ))^P.natDegree := by
  have hn := resultant_derivative_ne_zero hp (by omega)
  have ho := order_at_point_deriv (Int.castRingHom ℝ) x y le_rfl hd h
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

private theorem scale_lt {B x : ℝ} {D k j : ℕ} (hB : 2 ≤ B)
    (hx : B^(32*D^2) < |x|-1) (hk : k ≠ 0) (hj : j ≤ 32*D^2*k) :
    B^j < (|x|-1)^k := by
  apply lt_of_le_of_lt (pow_le_pow_right₀ (by linarith : 1 ≤ B) hj)
  rw [pow_mul]
  exact pow_lt_pow_left₀ hx (pow_nonneg (by linarith) _) hk

theorem small_factor_simple {P : (ℤ[X])[X]} {x y B : ℝ} {D r : ℕ}
    (hD : 1 ≤ D) (hB : 2 ≤ B) (hx : B^(32*D^2) < |x|-1)
    (hp : Irreducible P) (hr : 0 < r) (ho : Vanishes P x y r)
    (hd : P.natDegree ≤ D*r) (hh : (bheight P : ℝ) ≤ B^(D*r)) :
    r = 1 ∧ 0 < P.natDegree := by
  have hx' : 1 < |x| := by
    have : 0 ≤ B^(32*D^2) := pow_nonneg (by linarith) _
    linarith
  have hhalf : r < 2 * P.natDegree := by
    by_contra! hsmall
    have h1 : D*r ≤ 32*D^2*(r-P.natDegree) := by
      calc
        D*r ≤ D*(2*(r-P.natDegree)) := Nat.mul_le_mul_left _ (by omega)
        _ = (2*D)*(r-P.natDegree) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)
    exact (scale_lt hB hx (by omega) h1).not_le ((height_le_of_order hx' hp ho).trans hh)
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
  exact (scale_lt hB hx (Nat.mul_ne_zero (by omega) (by omega)) h2).not_le
    (hl.trans (numerical_upper hB (by positivity) hh hd))


theorem Vanishes.at_center {P : (ℤ[X])[X]} {x y : ℝ} {r : ℕ}
    (ho : Vanishes P x y r) (hr : 0 < r) : (graphHom (C y) P).eval x = 0 := by
  have hh := ho 0 0 hr
  rw [translate, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_comp,
    eval_add, eval_X, eval_C, zero_add, eval_map] at hh
  let ψ := mapRingHom (Int.castRingHom ℝ)
  let χ := compRingHom (X+C x)
  change eval 0 (eval₂ (χ.comp ψ) (C y) P) = 0 at hh
  rw [← eval₂_map] at hh
  have he : χ (C y) = C y := C_comp
  rw [← he, eval₂_at_apply] at hh
  simp only [χ, coe_compRingHom_apply, eval_comp, eval_add, eval_X, eval_C, zero_add] at hh
  change eval x (eval₂ ψ (C y) P) = 0
  rw [eval₂_eq_eval_map]
  exact hh

theorem smooth_factor {P : (ℤ[X])[X]} {x y B : ℝ} {D : ℕ}
    (hB : 2 ≤ B) (hx : B^(32*D^2) < |x|-1)
    (hp : Irreducible P) (ho : Vanishes P x y 1)
    (hpos : 0 < P.natDegree) (hd : P.natDegree ≤ D) (hh : (bheight P : ℝ) ≤ B^D) :
    (graphHom (C y) P.derivative).eval x ≠ 0 := by
  intro he
  have h0 : X-C x ∣ graphHom (C y) P := dvd_iff_isRoot.mpr (ho.at_center (by decide))
  have h1 : X-C x ∣ graphHom (C y) P.derivative := dvd_iff_isRoot.mpr he
  have hv := dvd_resultant_of_eval (mapRingHom (Int.castRingHom ℝ)) (C y)
    (X-C x) (P := P) (Q := P.derivative) le_rfl (natDegree_derivative_le P) (by omega) h0 h1
  have h2 := resultant_derivative_ne_zero hp hpos.ne'
  have hx' : 1 < |x| := by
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
  exact hx.not_le (((hl.trans up).trans hh').trans (pow_le_pow_right₀ (by linarith) (by
    simp only [one_pow, mul_one]
    exact Nat.mul_le_mul_right _ (by decide))))

/-- Weighted factor selection. The costs t measure height in units of log B.
The strict budget permits zero-order factors and arbitrary repetitions.
Both parts of the translated graph test are conclusions. -/
theorem select_smooth {ι : Type*} [Fintype ι] (P : ι → (ℤ[X])[X])
    (t r : ι → ℕ) {x y B : ℝ} {D : ℕ}
    (hD : 1 ≤ D) (hB : 2 ≤ B) (hx : B^(32*D^2) < |x|-1)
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

/-! Source module Dn.Dominant -/
section
/-! A separation criterion for bivariate polynomials over the integers.
We store the exponent in the inner variable first. Both the coefficient
height and the values at real points use this same finite support. -/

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
    (bheight F : ℝ) = ∑ p ∈ bsupport F, |((F.coeff p.2).coeff p.1 : ℝ)| := by
  rw [sum_bsupport]
  change ((∑ j ∈ F.support, ∑ i ∈ (F.coeff j).support,
    ((F.coeff j).coeff i).natAbs : ℕ) : ℝ) = _
  simp only [Nat.cast_sum, Int.cast_natAbs, Int.cast_abs]

theorem graph_eval_sum (F : (ℤ[X])[X]) (u v : ℝ) :
    (graphHom (C v) F).eval u =
      ∑ p ∈ bsupport F, ((F.coeff p.2).coeff p.1 : ℝ) * (u^p.1*v^p.2) := by
  rw [sum_bsupport]
  change (evalRingHom u) (eval₂ (mapRingHom (Int.castRingHom ℝ)) (C v) F) = _
  rw [eval₂_eq_sum, Polynomial.sum_def, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow]
  change ((F.coeff j).map (Int.castRingHom ℝ)).eval u * (eval u (C v))^j = _
  rw [eval_C,eval_map,eval₂_eq_sum,Polynomial.sum_def,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_assoc _ _ _

/-- A single monomial exceeding all others by a factor at least the coefficient
height prevents cancellation regardless of coordinate and coefficient signs. -/
theorem dominant_pair_le {F : (ℤ[X])[X]} {u v B : ℝ} {i j : ℕ}
    (hB : (bheight F : ℝ) ≤ B) (hu : u ≠ 0) (hv : v ≠ 0)
    (hi : (F.coeff j).coeff i ≠ 0)
    (hd : ∀ k l : ℕ, (F.coeff l).coeff k ≠ 0 → (k,l) ≠ (i,j) →
      B * (|u|^k*|v|^l) ≤ |u|^i*|v|^j) :
    (graphHom (C v) F).eval u ≠ 0 := by
  intro h
  let c (p : ℕ × ℕ) : ℝ := ((F.coeff p.2).coeff p.1 : ℝ)
  let t (p : ℕ × ℕ) : ℝ := c p * (u^p.1 * v^p.2)
  let D := (bsupport F).erase (i,j)
  let W := |u|^i * |v|^j
  have hw : 0 < W := mul_pos (pow_pos (abs_pos.mpr hu) _) (pow_pos (abs_pos.mpr hv) _)
  have hm : (i,j) ∈ bsupport F := mem_bsupport.mpr hi
  rw [graph_eval_sum] at h
  change ∑ p ∈ bsupport F, t p = 0 at h
  rw [← sum_erase_add _ _ hm] at h
  have ht : (∑ p ∈ D, t p) = -t (i,j) := eq_neg_of_add_eq_zero_left h
  have hab (p : ℕ × ℕ) : |t p| = |c p| * (|u|^p.1 * |v|^p.2) := by
    simp only [t,abs_mul,abs_pow]
  have hc : 1 ≤ |c (i,j)| := by
    change 1 ≤ |((F.coeff j).coeff i : ℝ)|
    exact_mod_cast Int.one_le_abs hi
  have hrest : (∑ p ∈ D, |c p|) < (bheight F : ℝ) := by
    rw [bheight_sum]
    change (∑ p ∈ D, |c p|) < ∑ p ∈ bsupport F, |c p|
    rw [← sum_erase_add _ _ hm]
    exact lt_add_of_pos_right _ (zero_lt_one.trans_le hc)
  have hpos : 0 ≤ B := le_trans (by positivity) hB
  have bad : B * W < B * W := by
    calc
      B * W ≤ B * |t (i,j)| := by
        rw [hab]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw.le hc) hpos
      _ = B * |∑ p ∈ D, t p| := by rw [ht,abs_neg]
      _ ≤ B * ∑ p ∈ D, |t p| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hpos
      _ ≤ (∑ p ∈ D, |c p|) * W := by
        rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hne,hp'⟩ := Finset.mem_erase.mp hp
        rw [hab,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hd _ _ (mem_bsupport.mp hp') hne) (abs_nonneg _)
      _ < B * W := mul_lt_mul_of_pos_right (hrest.trans_le hB) hw
  exact lt_irrefl _ bad

/-- A single monomial exceeding all others by a factor above the coefficient
height prevents cancellation regardless of coordinate and coefficient signs. -/
theorem dominant_pair {F : (ℤ[X])[X]} {u v B : ℝ} {i j : ℕ}
    (hB : (bheight F : ℝ) < B) (hu : u ≠ 0) (hv : v ≠ 0)
    (hi : (F.coeff j).coeff i ≠ 0)
    (hd : ∀ k l : ℕ, (F.coeff l).coeff k ≠ 0 → (k,l) ≠ (i,j) →
      B * (|u|^k*|v|^l) ≤ |u|^i*|v|^j) :
    (graphHom (C v) F).eval u ≠ 0 := by
  exact dominant_pair_le hB.le hu hv hi hd

/-- For any given supported monomial, cancellation needs a different one of
comparable magnitude. The comparison factor can be the exact height. -/
theorem cancellation_pair {F : (ℤ[X])[X]} {u v : ℝ} {i j : ℕ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hi : (F.coeff j).coeff i ≠ 0)
    (hz : (graphHom (C v) F).eval u = 0) :
    ∃ k l : ℕ, (F.coeff l).coeff k ≠ 0 ∧ (k,l) ≠ (i,j) ∧
      |u|^i*|v|^j < (bheight F : ℝ) * (|u|^k*|v|^l) := by
  by_contra hn
  apply dominant_pair_le le_rfl hu hv hi _ hz
  exact fun k l hkl hnkl => le_of_not_gt fun h => hn ⟨k,l,hkl,hnkl,h⟩

end Dn
end
end

/-! Source module Dn.Roots -/
section
/-! Section 8, the arithmetic at the two Pell centers. An explicit
threshold suffices for every fixed nonzero integer n, even if ab+n=0. -/

namespace Dn
open Filter

set_option maxHeartbeats 800000

/-- Two integer squares at a fixed nonzero distance are both bounded.
Taking absolute values before factoring also covers negative roots. -/
theorem square_distance {x y n : ℤ} (hn : n ≠ 0) (h : x^2-y^2=n) :
    x^2 ≤ n^2 := by
  have he : (|x|-|y|)*(|x|+|y|)=n := by
    rw [mul_comm,← sq_sub_sq,sq_abs,sq_abs,h]
  have hne : |x|-|y| ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at he
    exact hn he.symm
  have hle : |x| ≤ |n| := by
    have hu := mul_le_mul_of_nonneg_right (Int.one_le_abs hne)
      (add_nonneg (abs_nonneg x) (abs_nonneg y))
    rw [← he,abs_mul,abs_of_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y))]
    linarith only [hu,abs_nonneg y]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2

theorem two_square_bound {a b n : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hn : n ≠ 0) (hs : Square (a*b+n)) (h : Square (a*b)) : b ≤ n^2 := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := hs
  have h1 := square_distance (neg_ne_zero.mpr hn)
    (show x^2-y^2= -n by linarith only [hx,hy])
  rw [hx,neg_sq] at h1
  exact le_trans (le_mul_of_one_le_left hb.le (show 1 ≤ a by omega)) h1

/-- If the first two entries have square product, comparison of the
other two roots bounds the third entry explicitly. -/
theorem bound_of_first_product_square {a b c n : ℤ} (hn : n ≠ 0)
    (ha : 0 < a) (hab : a < b)
    (hsab : Square (a*b+n)) (hsac : Square (a*c+n))
    (hsbc : Square (b*c+n)) (hs : Square (a*b)) :
    c ≤ n^4+|n| := by
  have hb : 0 < b := ha.trans hab
  have hu := two_square_bound ha hb hn hsab hs
  obtain ⟨r,hr⟩ := hs
  obtain ⟨s,hs⟩ := hsac
  obtain ⟨t,ht⟩ := hsbc
  have he : (a*t)^2-(r*s)^2=a*n*(a-b) := by
    rw [mul_pow,mul_pow,hr,hs,ht]
    ring
  have hdist := square_distance (mul_ne_zero (mul_ne_zero ha.ne' hn)
    (sub_ne_zero.mpr hab.ne)) he
  rw [mul_pow,ht,mul_pow,mul_pow] at hdist
  have htc : b*c+n ≤ n^2*(a-b)^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos ha 2)
    linarith only [hdist]
  have hdiff : (a-b)^2 ≤ b^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (show |a-b| ≤ b by rw [abs_le]; omega) 2
    rwa [sq_abs] at h
  apply le_of_mul_le_mul_left _ hb
  linarith only [htc,mul_le_mul_of_nonneg_left hdiff (sq_nonneg n),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ n^2*b by positivity),
    mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) (abs_nonneg n),neg_le_abs n]

/-- First nonsquareness assertion of Theorem 8, with a threshold
depending only on n. -/
theorem pell_nonsquares {n : ℤ} {q : Quad} (hn : n ≠ 0) (hq : Valid n q)
    (hc : n^4+|n| < q.c) :
    ¬Square (q.a*q.b) ∧ ¬Square (q.a*q.c) ∧ ¬Square (q.b*q.c) := by
  have hn2 : n^2 ≤ n^4 := by
    have h := pow_le_pow_right₀ (Int.one_le_abs hn) (show 2 ≤ 4 by decide)
    rw [sq_abs,← abs_pow,abs_of_nonneg (show 0 ≤ n^4 by positivity)] at h
    exact h
  have hc' : n^2 < q.c := by linarith only [hn2,hc,abs_nonneg n]
  have hcp : 0 < q.c := by have := hq.c_three; omega
  exact ⟨fun h => (not_le.mpr hc) (bound_of_first_product_square hn hq.pos hq.ab
      hq.sab hq.sac hq.sbc h),
    fun h => (not_le.mpr hc') (two_square_bound hq.pos hcp hn hq.sac h),
    fun h => (not_le.mpr hc') (two_square_bound (hq.pos.trans hq.ab) hcp hn hq.sbc h)⟩

theorem Escape.eventually_nonsquares {n : ℤ} {s : ℕ → Quad}
    (h : Escape n s) (hn : n ≠ 0) :
    ∀ᶠ i in atTop, ¬Square ((s i).a*(s i).b) ∧ ¬Square ((s i).a*(s i).c) ∧
                   ¬Square ((s i).b*(s i).c) := by
  filter_upwards [h.c_top.eventually (eventually_gt_atTop (n^4+|n|))] with i hi
  exact pell_nonsquares hn (h.valid i) hi


theorem square_iff_rat {n : ℤ} : Square n ↔ IsSquare (n:ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,by rw [← sq,hx]⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,by rw [sq,← hx]⟩

/-- Independence of the two square classes over the rational numbers. -/
theorem pell_square_classes {n : ℤ} {q : Quad} (hn : n ≠ 0) (hq : Valid n q)
    (hc : n^4+|n| < q.c) :
    let R : ℚ := ↑(q.a*q.c)
    let S : ℚ := ↑(q.b*q.c)
    ¬IsSquare R ∧ ¬IsSquare S ∧ ¬IsSquare (R*S) := by
  obtain ⟨hab,hac,hbc⟩ := pell_nonsquares hn hq hc
  refine ⟨mt square_iff_rat.mpr hac, mt square_iff_rat.mpr hbc,?_⟩
  rintro ⟨x,hx⟩
  apply hab
  rw [square_iff_rat]
  have hc0 : (q.c:ℚ) ≠ 0 := by
    exact_mod_cast (show q.c ≠ 0 by have := hq.c_three; omega)
  refine ⟨x/q.c,?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hc0 hc0),← hx]
  push_cast
  ring

namespace Biquadratic

variable {R S : ℚ} {x y : ℝ}

theorem lin {a b : ℚ} (hR : ¬ IsSquare R) (hx : x^2=(R:ℝ))
    (h : (a:ℝ)+b*x=0) : a=0 ∧ b=0 := by
  by_cases hb : b=0
  · rw [hb,Rat.cast_zero,zero_mul,add_zero] at h
    exact ⟨by exact_mod_cast h,hb⟩
  exfalso
  have hc : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have he : x= ((-a/b:ℚ):ℝ) := by
    rw [Rat.cast_div,Rat.cast_neg,eq_div_iff hc]
    linarith only [h]
  apply hR
  refine ⟨-a/b,?_⟩
  rw [← sq]
  rw [he] at hx
  exact_mod_cast hx.symm

theorem no_affine {a b : ℚ} (hR : ¬ IsSquare R) (hS : ¬ IsSquare S)
    (hRS : ¬ IsSquare (R*S)) (hx : x^2=(R:ℝ)) (hy : y^2=(S:ℝ))
    (h : y=(a:ℝ)+b*x) : False := by
  have he : ((a^2+b^2*R-S:ℚ):ℝ)+((2*a*b:ℚ):ℝ)*x=0 := by
    rw [h] at hy
    push_cast
    linear_combination hy - (b:ℝ)^2*hx
  obtain ⟨h1,h2⟩ := lin hR hx he
  rcases mul_eq_zero.mp h2 with ha|hb
  · have ha' := (mul_eq_zero.mp ha).resolve_left (by norm_num)
    rw [ha'] at h1
    exact hRS ⟨b*R,by linear_combination -R*h1⟩
  · rw [hb] at h1
    exact hS ⟨a,by linarith only [h1]⟩

theorem independent {a b c d : ℚ} (hR : ¬ IsSquare R) (hS : ¬ IsSquare S)
    (hRS : ¬ IsSquare (R*S)) (hx : x^2=(R:ℝ)) (hy : y^2=(S:ℝ))
    (h : (a:ℝ)+b*x+(c+d*x)*y=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  by_cases he : c^2-d^2*R=0
  · have hd : d=0 := by
      by_contra hd
      apply hR
      refine ⟨c/d,?_⟩
      rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hd hd)]
      linarith only [he]
    rw [hd] at he
    have hc : c=0 := by nlinarith only [he]
    rw [hc,hd] at h
    simp only [Rat.cast_zero,zero_mul,add_zero] at h
    exact ⟨(lin hR hx h).1,(lin hR hx h).2,hc,hd⟩
  · exfalso
    apply no_affine (a := (b*d*R-a*c)/(c^2-d^2*R))
      (b := (a*d-b*c)/(c^2-d^2*R)) hR hS hRS hx hy
    have hne : (c:ℝ)^2-d^2*R ≠ 0 := by exact_mod_cast he
    push_cast
    field_simp
    linear_combination ((c:ℝ)-d*x)*h + ((b:ℝ)*d+d^2*y)*hx

/-- Rational expressions reduced in the basis 1, x, y, xy. -/
def Reduced (R S : ℚ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b c d : ℚ, ∀ x y : ℝ, x^2=(R:ℝ) → y^2=(S:ℝ) →
    f x y = (a:ℝ)+b*x+(c+d*x)*y

namespace Reduced
variable {f g : ℝ → ℝ → ℝ}

theorem const (a : ℚ) : Reduced R S (fun _ _ => a) :=
  ⟨a,0,0,0,by intros; simp⟩

theorem left (a b : ℚ) : Reduced R S (fun x _ => a+b*x) :=
  ⟨a,b,0,0,by intros; simp⟩

theorem right (a b : ℚ) : Reduced R S (fun _ y => a+b*y) :=
  ⟨a,0,b,0,by intros; simp⟩

theorem add (hf : Reduced R S f) (hg : Reduced R S g) :
    Reduced R S (fun x y => f x y + g x y) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  obtain ⟨A,B,C,D,H⟩ := hg
  refine ⟨a+A,b+B,c+C,d+D,?_⟩
  intro x y hx hy
  dsimp only
  rw [h x y hx hy,H x y hx hy]
  push_cast
  ring

theorem mul (hf : Reduced R S f) (hg : Reduced R S g) :
    Reduced R S (fun x y => f x y * g x y) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  obtain ⟨A,B,C,D,H⟩ := hg
  refine ⟨a*A+b*B*R+(c*C+d*D*R)*S,a*B+b*A+(c*D+d*C)*S,
    a*C+c*A+(b*D+d*B)*R,a*D+d*A+b*C+c*B,?_⟩
  intro x y hx hy
  dsimp only
  rw [h x y hx hy,H x y hx hy]
  push_cast
  rw [← hx,← hy]
  ring

theorem pow (hf : Reduced R S f) (i : ℕ) :
    Reduced R S (fun x y => (f x y)^i) := by
  induction i with
  | zero => simpa only [pow_zero,Rat.cast_one] using (const (R:=R) (S:=S) 1)
  | succ i ih => simpa only [pow_succ] using ih.mul hf

theorem transfer (hf : Reduced R S f) (hR : ¬ IsSquare R) (hS : ¬ IsSquare S)
    (hRS : ¬ IsSquare (R*S)) (hx : x^2=(R:ℝ)) (hy : y^2=(S:ℝ))
    (h : f x y=0) {x' y' : ℝ} (hx' : x'^2=(R:ℝ)) (hy' : y'^2=(S:ℝ)) :
    f x' y'=0 := by
  obtain ⟨a,b,c,d,hf⟩ := hf
  rw [hf x y hx hy] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := independent hR hS hRS hx hy h
  rw [hf x' y' hx' hy']
  simp

open Polynomial

theorem polynomial (hf : Reduced R S f) (P : ℤ[X]) :
    Reduced R S (fun x y => eval₂ (Int.castRingHom ℝ) (f x y) P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | monomial n a =>
    simp only [eval₂_monomial,Int.coe_castRingHom]
    simpa only [Rat.cast_intCast] using (const (R:=R) (S:=S) (a:ℚ)).mul (hf.pow n)

end Reduced

open Polynomial

/-- A fixed integer polynomial vanishing at a monomial of the two Pell
parameters vanishes at all four independent inversions. Natural exponents
suffice because the initial choice of signs may itself be inverted. -/
theorem inverse_roots {a b c d : ℚ} (hR : ¬ IsSquare R) (hS : ¬ IsSquare S)
    (hRS : ¬ IsSquare (R*S)) (hx : x^2=(R:ℝ)) (hy : y^2=(S:ℝ))
    (hu : ((a:ℝ)+b*x)*((a:ℝ)-b*x)=1) (hv : ((c:ℝ)+d*y)*((c:ℝ)-d*y)=1)
    (i j : ℕ) (P : ℤ[X])
    (h : eval₂ (Int.castRingHom ℝ) (((a:ℝ)+b*x)^i*((c:ℝ)+d*y)^j) P = 0)
    {u v : ℝ} (hu' : u=a+b*x ∨ u=((a:ℝ)+b*x)⁻¹)
    (hv' : v=c+d*y ∨ v=((c:ℝ)+d*y)⁻¹) :
    eval₂ (Int.castRingHom ℝ) (u^i*v^j) P = 0 := by
  obtain ⟨X₁,h1,rfl⟩ : ∃ t : ℝ, t^2=(R:ℝ) ∧ u=a+b*t := by
    rcases hu' with hu'|hu'
    · exact ⟨x,hx,hu'⟩
    · refine ⟨-x,by rw [neg_sq,hx],?_⟩
      rw [hu',mul_neg,← sub_eq_add_neg]
      exact inv_eq_of_mul_eq_one_right hu
  obtain ⟨Y₁,h2,rfl⟩ : ∃ t : ℝ, t^2=(S:ℝ) ∧ v=c+d*t := by
    rcases hv' with hv'|hv'
    · exact ⟨y,hy,hv'⟩
    · refine ⟨-y,by rw [neg_sq,hy],?_⟩
      rw [hv',mul_neg,← sub_eq_add_neg]
      exact inv_eq_of_mul_eq_one_right hv
  exact ((((Reduced.left a b).pow i).mul ((Reduced.right c d).pow j)).polynomial P).transfer
    hR hS hRS hx hy h h1 h2

end Biquadratic
end Dn

namespace Dn.Biquadratic
open Polynomial
set_option maxHeartbeats 1000000

private theorem signed_power {a b : ℚ} {x : ℝ} (p : ℤ)
    (hu : ((a:ℝ)+b*x)*((a:ℝ)-b*x)=1) :
    ∃ B : ℚ, ((a:ℝ)+B*x)*((a:ℝ)-B*x)=1 ∧
      ((a:ℝ)+b*x)^p=((a:ℝ)+B*x)^p.natAbs ∧
      (a+b*x=a+B*x ∨ a+b*x=((a:ℝ)+B*x)⁻¹) := by
  cases p with
  | ofNat i =>
    refine ⟨b,hu,?_,Or.inl rfl⟩
    change ((a:ℝ)+b*x)^(i:ℤ)=((a:ℝ)+b*x)^i
    rw [zpow_natCast]
  | negSucc i =>
    refine ⟨-b,?_,?_,Or.inr ?_⟩
    · rw [Rat.cast_neg,neg_mul,← sub_eq_add_neg,sub_neg_eq_add,mul_comm,hu]
    · rw [zpow_negSucc,Int.natAbs_negSucc,Rat.cast_neg,neg_mul,← sub_eq_add_neg,
        ← inv_eq_of_mul_eq_one_right hu,inv_pow]
    · rw [Rat.cast_neg,neg_mul,← sub_eq_add_neg,← inv_eq_of_mul_eq_one_right hu,inv_inv]

theorem signed_roots {a b c d R S : ℚ} {x y : ℝ}
    (hR : ¬ IsSquare R) (hS : ¬ IsSquare S)
    (hRS : ¬ IsSquare (R*S)) (hx : x^2=(R:ℝ)) (hy : y^2=(S:ℝ))
    (hu : ((a:ℝ)+b*x)*((a:ℝ)-b*x)=1) (hv : ((c:ℝ)+d*y)*((c:ℝ)-d*y)=1)
    (i j : ℤ) (P : ℤ[X])
    (h : eval₂ (Int.castRingHom ℝ) (((a:ℝ)+b*x)^i*((c:ℝ)+d*y)^j) P = 0) :
    eval₂ (Int.castRingHom ℝ)
      (((a:ℝ)+b*x)^i.natAbs*((c:ℝ)+d*y)^j.natAbs) P = 0 := by
  obtain ⟨B,hB,he,hu'⟩ := signed_power i hu
  obtain ⟨D,hD,hf,hv'⟩ := signed_power j hv
  rw [he,hf] at h
  exact inverse_roots hR hS hRS hx hy hB hD i.natAbs j.natAbs P h hu' hv'

private theorem pell_form {n m s : ℤ} {x : ℝ} (hn : n ≠ 0)
    (hs : s^2=m+n) (hx : x^2=(m:ℝ)) :
    ∃ a b : ℚ, ((s:ℝ)+x)^2/n = a+b*x ∧
      ((a:ℝ)+b*x)*((a:ℝ)-b*x)=1 := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hs' : (s:ℝ)^2=m+n := by exact_mod_cast hs
  refine ⟨(2*(m:ℚ)+n)/n,2*(s:ℚ)/n,?_,?_⟩
  · push_cast
    field_simp
    linarith only [hx,hs']
  · push_cast
    field_simp
    rw [← sq_sub_sq,mul_pow,mul_pow,hs',hx]
    ring

/-- Section 8, the binomial-curve exclusion step. A polynomial over ℤ
annihilating the signed monomial also annihilates its large conjugate.
Here x and y denote the actual square roots of ac and bc. -/
theorem pell_large_conjugate {n s t : ℤ} {q : Quad} {x y : ℝ}
    (hn : n ≠ 0) (hq : Valid n q) (hc : n^4+|n| < q.c)
    (hs : s^2=q.a*q.c+n) (ht : t^2=q.b*q.c+n)
    (hx : x^2=↑(q.a*q.c)) (hy : y^2=↑(q.b*q.c))
    (i j : ℤ) (P : ℤ[X])
    (h : eval₂ (Int.castRingHom ℝ) ((((s:ℝ)+x)^2/n)^i*(((t:ℝ)+y)^2/n)^j) P = 0) :
    eval₂ (Int.castRingHom ℝ)
      ((((s:ℝ)+x)^2/n)^i.natAbs*(((t:ℝ)+y)^2/n)^j.natAbs) P = 0 := by
  obtain ⟨hR,hS,hRS⟩ := pell_square_classes hn hq hc
  obtain ⟨a,b,he,hu⟩ := pell_form hn hs hx
  obtain ⟨c,d,hf,hv⟩ := pell_form hn ht hy
  rw [he,hf] at h ⊢
  exact signed_roots hR hS hRS (by rw [Rat.cast_intCast]; exact hx)
    (by rw [Rat.cast_intCast]; exact hy) hu hv i j P h

end Dn.Biquadratic

namespace Dn.Biquadratic

/-- At the positive branches both Pell parameters exceed one in modulus,
with an explicit lower bound independent of the smaller entry p. -/
theorem parameter_lower {p c n s : ℤ} {x : ℝ} (hp : 0 < p) (hn : n ≠ 0)
    (hc : |n| < c) (hs : 0 ≤ s) (hx : 0 ≤ x) (hx' : x^2=↑(p*c)) :
    let u := ((s:ℝ)+x)^2/n
    (c:ℝ) ≤ |(n:ℝ)| * |u| ∧ 1 < |u| := by
  intro u
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hnc : |(n:ℝ)| < c := by exact_mod_cast hc
  have he : |(n:ℝ)| * |u|=((s:ℝ)+x)^2 := by
    rw [← abs_mul]
    unfold u
    rw [mul_div_cancel₀ _ hn0,abs_of_nonneg (sq_nonneg _)]
  have h1 : (c:ℝ) ≤ |(n:ℝ)| * |u| := by
    rw [he]
    have hc' : 0 ≤ c := le_trans (abs_nonneg _) hc.le
    have hh : c ≤ p*c := le_mul_of_one_le_left hc' (by omega)
    have h2 : (c:ℝ) ≤ x^2 := by rw [hx']; exact_mod_cast hh
    exact h2.trans (pow_le_pow_left₀ hx (le_add_of_nonneg_left (by exact_mod_cast hs)) 2)
  exact ⟨h1,lt_of_mul_lt_mul_left (by rw [mul_one]; exact hnc.trans_le h1) (abs_nonneg _)⟩

end Dn.Biquadratic
end

/-! Source module Dn.Pell -/
section
/-! Integral Pell numerators, their norms and the two terms in the
local eigencomponent expansion of §8. -/
noncomputable section
namespace Dn.Pell
open Polynomial Sylvester

def A (n : ℤ) := C 2 * (X : ℤ[X]) + C n
def B (n : ℤ) := (X : ℤ[X]) * (X + C n)

/-- Pair (n^i C_i, n^i D_i), computed in ℤ[R]. -/
def num (n : ℤ) : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1,0)
  | i+1 =>
    let w := num n i
    (A n * w.1 + C 2 * B n * w.2, C 2 * w.1 + A n * w.2)

theorem expand_num (n : ℤ) (i : ℕ) {K : Type*} [CommRing K] (f : ℤ →+* K)
    (R T : K) (h : T^2 = R*(R+f n)) :
    eval₂ f R (num n i).1 + T * eval₂ f R (num n i).2 =
      (2*R + f n + 2*T)^i := by
  induction i with
  | zero => simp [num]
  | succ i ih =>
    rw [pow_succ,← ih]
    simp only [num, A, B, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, show f 2 = 2 by simp]
    linear_combination -2 * eval₂ f R (num n i).2 * h

theorem norm_identity (n : ℤ) (i : ℕ) :
    (num n i).1^2 - B n * (num n i).2^2 = (C n)^(2*i) := by
  induction i with
  | zero => simp [num]
  | succ i ih =>
    rw [Nat.mul_succ, pow_add, ← ih]
    simp only [num,A,B, show (C (2:ℤ)) = 2 by simp]
    ring

private theorem l1_C (n : ℤ) : Size.int.l1 (C n) = n.natAbs := by
  rw [← monomial_zero_left, Size.l1_monomial]
  rfl

private theorem l1_X : Size.int.l1 X = 1 := by
  rw [← monomial_one_one_eq_X, Size.l1_monomial]
  rfl

theorem exp_height (n : ℤ) (i : ℕ) :
    Size.int.l1 (num n i).1 ≤ (4+3*n.natAbs)^i ∧
    Size.int.l1 (num n i).2 ≤ (4+3*n.natAbs)^i := by
  have ha : Size.int.l1 (A n) ≤ 2+n.natAbs := by
    apply (Size.int.l1_add _ _).trans
    apply Nat.add_le_add _ (l1_C n).le
    apply (Size.int.l1_mul _ _).trans
    rw [l1_C,l1_X,mul_one]
    decide
  have hb : Size.int.l1 (B n) ≤ 1+n.natAbs := by
    apply (Size.int.l1_mul _ _).trans
    rw [l1_X,one_mul]
    exact (Size.int.l1_add _ _).trans (by rw [l1_X,l1_C])
  have ht : Size.int.l1 (C 2) = 2 := l1_C _
  induction i with
  | zero => exact ⟨le_of_eq Size.int.poly.one, by simp [num,Size.l1]⟩
  | succ i ih =>
    let w := (4+3*n.natAbs)^i
    rw [pow_succ]
    simp only [num]
    constructor
    · apply (Size.int.l1_add _ _).trans
      apply le_trans (b := (2+n.natAbs)*w + 2*(1+n.natAbs)*w)
      · exact Nat.add_le_add ((Size.int.l1_mul _ _).trans (Nat.mul_le_mul ha ih.1))
          ((Size.int.l1_mul _ _).trans (Nat.mul_le_mul
            ((Size.int.l1_mul _ _).trans (Nat.mul_le_mul ht.le hb)) ih.2))
      · unfold w; exact le_of_eq (by ring)
    · apply (Size.int.l1_add _ _).trans
      apply le_trans (b := 2*w + (2+n.natAbs)*w)
      · exact Nat.add_le_add ((Size.int.l1_mul _ _).trans (Nat.mul_le_mul ht.le ih.1))
          ((Size.int.l1_mul _ _).trans (Nat.mul_le_mul ha ih.2))
      · change _ ≤ w * (4+3*n.natAbs)
        nlinarith [Nat.zero_le (n.natAbs*w)]

/-- The diagonalization used when the three shifts stay fixed. -/
theorem two_terms {n : ℤ} {R T u Z Y : ℝ} (i : ℕ)
    (hn : (n : ℝ) ≠ 0) (ht : T^2 = R*(R+n))
    (hu : 2*R+n+2*T = n*u) (hv : 2*R+n-2*T = n*u⁻¹) :
    (Z * eval₂ (Int.castRingHom ℝ) R (num n i).1 -
      Y * T * eval₂ (Int.castRingHom ℝ) R (num n i).2) / (n:ℝ)^i =
    (Z-Y)/2 * u^i + (Z+Y)/2 * (u⁻¹)^i := by
  have h := expand_num n i (Int.castRingHom ℝ) R T ht
  have h' := expand_num n i (Int.castRingHom ℝ) R (-T) (by rw [neg_sq]; exact ht)
  change 2*R+(Int.castRingHom ℝ) n+2*T = (n:ℝ)*u at hu
  change 2*R+(Int.castRingHom ℝ) n-2*T = (n:ℝ)*u⁻¹ at hv
  rw [hu,mul_pow] at h
  rw [mul_neg,← sub_eq_add_neg,hv,mul_pow] at h'
  rw [div_eq_iff (pow_ne_zero i hn)]
  linear_combination (Z-Y)/2 * h + (Z+Y)/2 * h'

theorem paired_product {Z Y d c a : ℝ} (hz : Z^2=d+c) (hy : Y^2=d+a) :
    ((Z-Y)/2)*((Z+Y)/2) = (c-a)/4 := by
  linear_combination hz/4 - hy/4

end Dn.Pell
end
end

/-! Source module Dn.Scales -/
section
/-!
A finite-inequality formulation of the two-scale choice in §8.
The accuracy parameter L is arbitrary. It controls both separation
from the exponents and the contribution of the full denominator.
-/
noncomputable section
namespace Dn.First
open Filter

def center (n R : ℤ) := (Real.sqrt ((R+n : ℤ) : ℝ) + Real.sqrt R)^2 / (n:ℝ)

theorem conjugates {n R : ℤ} (hn : n ≠ 0) (hr : 0 ≤ R) (hs : 0 ≤ R+n) :
    let T := Real.sqrt R * Real.sqrt ((R+n : ℤ) : ℝ)
    T^2 = (R : ℝ)*(R + (n:ℝ)) ∧
    2*(R : ℝ)+n+2*T = n*center n R ∧
    2*(R : ℝ)+n-2*T = n*(center n R)⁻¹ := by
  let T := Real.sqrt R * Real.sqrt ((R+n : ℤ) : ℝ)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have he := Real.sq_sqrt (show (0:ℝ) ≤ R by exact_mod_cast hr)
  have hf := Real.sq_sqrt (show (0:ℝ) ≤ ((R+n : ℤ) : ℝ) by exact_mod_cast hs)
  have ht : T^2 = (R : ℝ)*(R + (n:ℝ)) := by
    unfold T
    rw [mul_pow,he,hf,Int.cast_add]
  have hu : 2*(R : ℝ)+n+2*T = n*center n R := by
    unfold center T
    rw [mul_div_cancel₀ _ hn']
    rw [Int.cast_add] at hf ⊢
    nlinarith only [he,hf]
  have h : (2*(R : ℝ)+n-2*T)*center n R = (n:ℝ) := by
    apply mul_right_cancel₀ hn'
    rw [mul_assoc, mul_comm (center n R), ← hu]
    linear_combination -4 * ht
  have hx : center n R ≠ 0 := fun h0 => hn' (by rw [h0,mul_zero] at h; exact h.symm)
  exact ⟨ht,hu,by rw [← div_eq_mul_inv]; exact (eq_div_iff hx).mpr h⟩

theorem center_bounds {n R c : ℤ} (hn : n ≠ 0) (hc : 16 ≤ c)
    (hnc : |n|^2 ≤ c) (hl : c ≤ R) (hu : R ≤ c^2) :
    (c:ℝ) ≤ |center n R|^2 ∧ |center n R|^2 ≤ (c:ℝ)^6 := by
  have hn1 := Int.one_le_abs hn
  have hn2 : |n| ≤ R := by nlinarith only [hn1,hnc,hl]
  have hp := abs_le.mp hn2
  have hnr : 1 ≤ |(n:ℝ)| := by exact_mod_cast hn1
  have hnn : |(n:ℝ)|^2 ≤ c := by exact_mod_cast hnc
  have hcr : (16:ℝ) ≤ c := by exact_mod_cast hc
  have hlr : (c:ℝ) ≤ R := by exact_mod_cast hl
  have hur : (R:ℝ) ≤ (c:ℝ)^2 := by exact_mod_cast hu
  have hr : (0:ℝ) ≤ R := by linarith
  have hs : (0:ℝ) ≤ (R:ℝ)+n := by exact_mod_cast (show 0 ≤ R+n by omega)
  have hsm : (n:ℝ) ≤ R := by exact_mod_cast hp.2
  have he := Real.sq_sqrt hr
  have hf := Real.sq_sqrt hs
  have ha := Real.sqrt_nonneg (R:ℝ)
  have hb := Real.sqrt_nonneg ((R:ℝ)+n)
  let m := (Real.sqrt ((R:ℝ)+n) + Real.sqrt R)^2
  have hm : (c:ℝ) ≤ m := by unfold m; nlinarith only [he,hlr,mul_nonneg ha hb,sq_nonneg (Real.sqrt ((R:ℝ)+n))]
  have hm' : m ≤ (c:ℝ)^3 := by
    unfold m
    nlinarith only [hf,he,hsm,hur,sq_nonneg (Real.sqrt ((R:ℝ)+n) - Real.sqrt R),
      mul_le_mul_of_nonneg_right hcr (sq_nonneg (c:ℝ))]
  have hpos : (0:ℝ) < c := by linarith
  unfold center
  rw [Int.cast_add,abs_div,abs_of_nonneg (sq_nonneg _)]
  change (c:ℝ) ≤ (m / |(n:ℝ)|)^2 ∧ (m / |(n:ℝ)|)^2 ≤ (c:ℝ)^6
  constructor
  · rw [div_pow,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hnn hpos.le).trans (by rw [← sq]; gcongr)
  · have hmp := hpos.le.trans hm
    have hu' := (div_le_self hmp hnr).trans hm'
    exact (pow_le_pow_left₀ (by positivity) hu' 2).trans_eq (by ring)

structure Near (c d : ℤ) (x : ℝ) (i : ℕ) : Prop where
  lower : (|x|^2)^i ≤ (d:ℝ)
  upper : (d:ℝ) < (|x|^2)^(i+1)
  lo : c^i ≤ d
  hi : d < c^(6*(i+1))

theorem index_exists {c d : ℤ} {x : ℝ} (hc : 1 < c) (hd : c < d)
    (h : (c:ℝ) ≤ |x|^2 ∧ |x|^2 ≤ (c:ℝ)^6) : ∃ i, Near c d x i := by
  have hc' : (1:ℝ) < c := by exact_mod_cast hc
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (hc.trans hd).le
  obtain ⟨i,hl,hu⟩ := exists_nat_pow_near hd' (hc'.trans_le h.1)
  refine ⟨i,hl,hu,?_,?_⟩
  · exact_mod_cast (pow_le_pow_left₀ (by linarith : 0 ≤ (c:ℝ)) h.1 i).trans hl
  · rw [pow_mul]
    exact_mod_cast hu.trans_le (pow_le_pow_left₀ (sq_nonneg _) h.2 (i+1))

end Dn.First

namespace Dn.First
open Filter

def denBase (n : ℤ) (p : Quad) (q i j : ℕ) :=
  |n|^(q*(i+j)) * (p.a*p.b*p.c)^q

def denStep (n : ℤ) (p : Quad) :=
  4*(p.a*p.c)*(p.a*p.c+n)*(p.b*p.c)*(p.b*p.c+n)

theorem step_bound {n : ℤ} {p : Quad} (hv : Valid n p) (hc : 16 ≤ p.c) (hn : |n| < p.c) :
    0 < denStep n p ∧ denStep n p ≤ p.c^9 := by
  have ha := hv.pos
  have hb := hv.ab
  have hbc := hv.bc
  have hpn := abs_lt.mp hn
  have hl : p.c ≤ p.a*p.c := by nlinarith
  have hl' : p.c ≤ p.b*p.c := by nlinarith
  have hu : p.a*p.c ≤ p.c^2 := by nlinarith
  have hu' : p.b*p.c ≤ p.c^2 := by nlinarith
  have ht : p.a*p.c+n ≤ 2*p.c^2 := by nlinarith
  have ht' : p.b*p.c+n ≤ 2*p.c^2 := by nlinarith
  have hp : 0 < p.a*p.c+n := by omega
  have hp' : 0 < p.b*p.c+n := by omega
  have hx : 0 < p.c := by omega
  have hy : 0 < p.b := by omega
  unfold denStep
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 4*p.c^2*(2*p.c^2)*p.c^2*(2*p.c^2) := by gcongr
    _ = 16*p.c^8 := by ring
    _ ≤ p.c*p.c^8 := by gcongr
    _ = p.c^9 := by ring

/-- No relative-growth restriction between the two scales. -/
theorem first_denominator {n : ℤ} {p : Quad} (hn : n ≠ 0) (hv : Valid n p)
    {q L i j t : ℕ} (ht : 6*q*L ≤ t)
    (hi : i+j ≤ 480*L*t)
    (hc : |n|^(960*q*L^2) ≤ p.c) :
    (denBase n p q i j)^L ≤ p.c^t := by
  have hp := hv.pos
  have hab := hv.ab
  have hbc := hv.bc
  have hb : 0 < p.b := by omega
  have h1 := hv.c_three
  have hcp : 0 < p.c := by omega
  have hn1 := Int.one_le_abs hn
  have ha : p.a*p.b*p.c ≤ p.c^3 := by
    calc
      _ ≤ p.c*p.c*p.c := by gcongr; omega
      _ = p.c^3 := by ring
  have hE : q*(i+j)*L ≤ 960*q*L^2*(t-3*q*L) := by
    have hu : t ≤ 2*(t-3*q*L) := by
      have hh : 6*q*L = 2*(3*q*L) := by ring
      omega
    calc
      _ ≤ q*(480*L*(2*(t-3*q*L)))*L := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_left _ (hi.trans (Nat.mul_le_mul_left _ hu))
      _ = _ := by ring
  unfold denBase
  rw [mul_pow,← pow_mul,← pow_mul]
  calc
    _ ≤ (|n|^(960*q*L^2))^(t-3*q*L) * (p.c^3)^(q*L) := by
      rw [← pow_mul]
      exact mul_le_mul (pow_le_pow_right₀ hn1 hE)
        (pow_le_pow_left₀ (by positivity) ha _) (by positivity) (by positivity)
    _ ≤ p.c^(t-3*q*L) * (p.c^3)^(q*L) := by gcongr
    _ = p.c^t := by
      rw [← pow_mul,← pow_add,← mul_assoc]
      have hh : 6*q*L = 2*(3*q*L) := by ring
      rw [Nat.sub_add_cancel (by omega : 3*q*L ≤ t)]

structure Scales (n : ℤ) (p : Quad) (q L i j K : ℕ) : Prop where
  left : Near p.c p.d (center n (p.a*p.c)) i
  right : Near p.c p.d (center n (p.b*p.c)) j
  large : L < K
  gap : L*K < min i j
  span : i+j ≤ 480*L*(K/10)
  den : (denBase n p q i j)^L ≤ p.c^(K/10)
  step : 0 < denStep n p ∧ denStep n p ≤ p.c^9

theorem scales_exist {n : ℤ} (hn : n ≠ 0) {s : ℕ → Quad} (hs : Escape n s)
    (q L : ℕ) (hL : 0 < L) :
    ∀ᶠ b in atTop, ∃ i j K, Scales n (s b) q L i j K := by
  let T := 6*q*L+L+1
  let M := 6*(20*L*T+1)
  filter_upwards [hs.c_top.eventually (eventually_ge_atTop (16 : ℤ)),
    hs.c_top.eventually (eventually_gt_atTop |n|),
    hs.c_top.eventually (eventually_ge_atTop (|n|^2)),
    hs.c_top.eventually (eventually_ge_atTop (|n|^(960*q*L^2))),
    hs.ratio_top.eventually (eventually_gt_atTop (M:ℝ))] with b hc hnc hn2 hpow hd
  let p := s b
  have hv : Valid n p := hs.valid b
  change 16 ≤ p.c at hc
  have ha := hv.pos
  have hb := hv.ab
  have hbc := hv.bc
  have hc' : 1 < p.c := by omega
  obtain ⟨i,hi⟩ := index_exists hc' hv.cd
    (center_bounds (R:=p.a*p.c) hn hc hn2 (by nlinarith) (by nlinarith))
  obtain ⟨j,hj⟩ := index_exists hc' hv.cd
    (center_bounds (R:=p.b*p.c) hn hc hn2 (by nlinarith) (by nlinarith))
  have hl : p.c^M < p.d := (ratio_lt_iff hv M).mp hd
  have bound (a : ℕ) (h : p.c^a ≤ p.d) : a ≤ 6*(min i j+1) := by
    have e := (pow_le_pow_iff_right₀ hc').mp (h.trans hi.hi.le)
    have f := (pow_le_pow_iff_right₀ hc').mp (h.trans hj.hi.le)
    omega
  have hM := bound M hl.le
  let t := min i j / (20*L)
  have hlo : T ≤ t := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 20*L)).mpr
    rw [mul_comm]
    unfold M at hM
    omega
  have ht : 6*q*L ≤ t := by unfold T at hlo; omega
  have hlarge : L < t := by unfold T at hlo; omega
  have hu : min i j < 20*L*(t+1) := Nat.lt_mul_div_succ _ (by positivity)
  have hsep : 20*L*t ≤ min i j := Nat.mul_div_le _ _
  have hij : i+j ≤ 480*L*t := by
    have he := bound i hi.lo
    have hf := bound j hj.lo
    have hlt : L ≤ L*t := Nat.le_mul_of_pos_right L (by omega)
    rw [mul_add,mul_one,mul_assoc] at hu
    rw [mul_assoc]
    omega
  refine ⟨i,j,10*t,hi,hj,by omega,?_,?_,?_,step_bound hv hc hnc⟩
  · have hh : 20*L*t = 2*(L*(10*t)) := by ring
    have hp : 0 < L*(10*t) := Nat.mul_pos hL (by omega)
    omega
  · rw [Nat.mul_div_cancel_left _ (by decide : 0 < 10)]
    exact hij
  · rw [Nat.mul_div_cancel_left _ (by decide : 0 < 10)]
    exact first_denominator hn hv ht hij hpow

end Dn.First
end
end

/-! Source module Dn.Conjugation -/
section
/-! Independent conjugation at the two Pell centers of Section 8.

The outer polynomial variable is the second coordinate. Thus the
value of F at (u,v) is (graphHom (C v) F).eval u. -/

namespace Dn.Biquadratic
open Polynomial
set_option maxHeartbeats 1000000

theorem graph_monomial (u v : ℝ) (i : ℕ) (A : ℤ[X]) :
    (graphHom (C v) (monomial i A)).eval u =
      eval₂ (Int.castRingHom ℝ) u A * v^i := by
  change eval u (eval₂ (mapRingHom (Int.castRingHom ℝ)) (C v) (monomial i A)) = _
  rw [eval₂_monomial,eval_mul,eval_pow,eval_C]
  exact congrArg (· * v^i) (eval_map (p:=A) (Int.castRingHom ℝ) u)

/-- Integer bivariate evaluation reduces in the same four-dimensional
rational basis, independently of the sign choice for either radical. -/
theorem Reduced.graph {R S : ℚ} {f g : ℝ → ℝ → ℝ}
    (hf : Reduced R S f) (hg : Reduced R S g) (F : (ℤ[X])[X]) :
    Reduced R S (fun x y => (graphHom (C (g x y)) F).eval (f x y)) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,eval_add]; exact hp.add hq
  | monomial n a => simp only [graph_monomial]; exact (hf.polynomial a).mul (hg.pow n)

/-- Both centers can be inverted independently. -/
theorem graph_inversions {R S a b c d : ℚ} {x y : ℝ}
    (hR : ¬ IsSquare R) (hS : ¬ IsSquare S)
    (hRS : ¬ IsSquare (R*S)) (hx : x^2=(R:ℝ)) (hy : y^2=(S:ℝ))
    (hu : ((a:ℝ)+b*x)*((a:ℝ)-b*x)=1) (hv : ((c:ℝ)+d*y)*((c:ℝ)-d*y)=1)
    (F : (ℤ[X])[X]) (h : (graphHom (C (c+d*y)) F).eval (a+b*x) = 0)
    {u v : ℝ} (hu' : u=a+b*x ∨ u=((a:ℝ)+b*x)⁻¹)
    (hv' : v=c+d*y ∨ v=((c:ℝ)+d*y)⁻¹) :
    (graphHom (C v) F).eval u = 0 := by
  obtain ⟨x',hx',rfl⟩ : ∃ t : ℝ, t^2=(R:ℝ) ∧ u=a+b*t := by
    rcases hu' with hu'|hu'
    · exact ⟨x,hx,hu'⟩
    · refine ⟨-x,by rw [neg_sq,hx],?_⟩
      rw [hu',mul_neg,← sub_eq_add_neg]
      exact inv_eq_of_mul_eq_one_right hu
  obtain ⟨y',hy',rfl⟩ : ∃ t : ℝ, t^2=(S:ℝ) ∧ v=c+d*t := by
    rcases hv' with hv'|hv'
    · exact ⟨y,hy,hv'⟩
    · refine ⟨-y,by rw [neg_sq,hy],?_⟩
      rw [hv',mul_neg,← sub_eq_add_neg]
      exact inv_eq_of_mul_eq_one_right hv
  exact ((Reduced.left a b).graph (Reduced.right c d) F).transfer hR hS hRS hx hy h hx' hy'

end Dn.Biquadratic

namespace Dn.First
open Polynomial Biquadratic
set_option maxHeartbeats 1000000

/-- Write a center and its inverse as the two signs of a rational
affine expression in the square root of the radicand. -/
theorem center_affine {n R : ℤ} (hn : n ≠ 0) (hr : 0 ≤ R) (hs : Square (R+n)) :
    ∃ a b : ℚ, center n R = (a:ℝ) + b*Real.sqrt R ∧
      ((a:ℝ) + b*Real.sqrt R)*((a:ℝ)-b*Real.sqrt R)=1 := by
  obtain ⟨z,hz⟩ := hs
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hsqrt : Real.sqrt ((R+n : ℤ) : ℝ) = ((|z|:ℤ):ℝ) := by
    rw [← hz,Int.cast_pow,Real.sqrt_sq_eq_abs,Int.cast_abs]
  have hx := Real.sq_sqrt (show (0:ℝ) ≤ R by exact_mod_cast hr)
  have hy : ((|z|:ℤ):ℝ)^2=(R:ℝ)+n := by
    exact_mod_cast (show |z|^2=R+n by rw [sq_abs,hz])
  rw [Int.cast_abs] at hy
  refine ⟨(2*(R:ℚ)+n)/n,2*((|z|:ℤ):ℚ)/n,?_,?_⟩
  · unfold center
    rw [hsqrt]
    simp only [Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,Rat.cast_ofNat]
    field_simp
    linarith only [hx,hy]
  · simp only [Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,Rat.cast_ofNat]
    field_simp
    rw [← sq_sub_sq,mul_pow,mul_pow,hy,hx]
    ring

/-- A zero at the actual Pell centers implies a zero at each independent
choice of signs, including the two separate inversions. -/
theorem center_inversions {n : ℤ} {q : Quad} (hq : Valid n q)
    (hn : n ≠ 0) (hc : n^4+|n| < q.c) (F : (ℤ[X])[X]) :
    let u := center n (q.a*q.c)
    let v := center n (q.b*q.c)
    (graphHom (C v) F).eval u = 0 →
    ∀ x y : ℝ, (x=u ∨ x=u⁻¹) → (y=v ∨ y=v⁻¹) → (graphHom (C y) F).eval x=0 := by
  have hc' : 0 ≤ q.c := by have := hq.c_three; omega
  have hr := mul_nonneg hq.pos.le hc'
  have hs := mul_nonneg (hq.pos.trans hq.ab).le hc'
  obtain ⟨hR,hS,hRS⟩ := pell_square_classes hn hq hc
  obtain ⟨a,b,he,hu⟩ := center_affine hn hr hq.sac
  obtain ⟨c,d,hf,hv⟩ := center_affine hn hs hq.sbc
  dsimp only
  rw [he,hf]
  intro h x y hx hy
  exact graph_inversions hR hS hRS
    (by rw [Rat.cast_intCast]; exact Real.sq_sqrt (by exact_mod_cast hr))
    (by rw [Rat.cast_intCast]; exact Real.sq_sqrt (by exact_mod_cast hs))
    hu hv F h hx hy

theorem center_inv_right {n : ℤ} {q : Quad} (hq : Valid n q)
    (hn : n ≠ 0) (hc : n^4+|n| < q.c) (F : (ℤ[X])[X]) :
    let u := center n (q.a*q.c)
    let v := center n (q.b*q.c)
    (graphHom (C v) F).eval u = 0 → (graphHom (C v⁻¹) F).eval u = 0 :=
  fun h => center_inversions hq hn hc F h _ _ (Or.inl rfl) (Or.inr rfl)

theorem center_inv_left {n : ℤ} {q : Quad} (hq : Valid n q)
    (hn : n ≠ 0) (hc : n^4+|n| < q.c) (F : (ℤ[X])[X]) :
    let u := center n (q.a*q.c)
    let v := center n (q.b*q.c)
    (graphHom (C v) F).eval u = 0 → (graphHom (C v) F).eval u⁻¹ = 0 :=
  fun h => center_inversions hq hn hc F h _ _ (Or.inr rfl) (Or.inl rfl)

theorem center_inv_both {n : ℤ} {q : Quad} (hq : Valid n q)
    (hn : n ≠ 0) (hc : n^4+|n| < q.c) (F : (ℤ[X])[X]) :
    let u := center n (q.a*q.c)
    let v := center n (q.b*q.c)
    (graphHom (C v) F).eval u = 0 → (graphHom (C v⁻¹) F).eval u⁻¹ = 0 :=
  fun h => center_inversions hq hn hc F h _ _ (Or.inr rfl) (Or.inr rfl)

end Dn.First
end

/-! Source module Dn.Lift -/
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
  obtain ⟨q,hq⟩ := binomExpansion F v (t^k*C a)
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

theorem graphHom_as_eval (v : ℝ[X]) (F : (ℤ[X])[X]) :
    graphHom v F = (F.map (mapRingHom (Int.castRingHom ℝ))).eval v :=
  eval₂_eq_eval_map _

/-- Polynomial graph through the given center to any requested finite order. -/
theorem graph_lift (F : (ℤ[X])[X]) {x y : ℝ}
    (hz : (graphHom (C y) F).eval x = 0)
    (hd : (graphHom (C y) F.derivative).eval x ≠ 0) (r : ℕ) :
    ∃ v : ℝ[X], v.eval x = y ∧ (X-C x)^r ∣ graphHom v F := by
  by_cases hr : r = 0
  · exact ⟨C y, eval_C, by simp [hr]⟩
  rw [graphHom_as_eval] at hz
  rw [graphHom_as_eval, ← derivative_map] at hd
  obtain ⟨v,hv,_,hdiv⟩ := hensel_graph hz hd (show 0 < r by omega)
  exact ⟨v,hv,by rw [graphHom_as_eval]; exact hdiv⟩

/-- Two jets through the same smooth center agree to the requested order. -/
theorem graph_lift_unique {F : (ℤ[X])[X]} {x y : ℝ} {v w : ℝ[X]} {r : ℕ}
    (hd : (graphHom (C y) F.derivative).eval x ≠ 0)
    (hv : v.eval x = y) (hw : w.eval x = y)
    (hp : (X-C x)^r ∣ graphHom v F) (hq : (X-C x)^r ∣ graphHom w F) :
    (X-C x)^r ∣ w - v := by
  let G := F.map (mapRingHom (Int.castRingHom ℝ))
  rw [graphHom_as_eval, ← derivative_map] at hd
  rw [graphHom_as_eval] at hp hq
  have hn : (G.derivative.eval v).eval x ≠ 0 := by rw [eval_on_graph hv]; exact hd
  obtain ⟨q, he⟩ := binomExpansion G v (w-v)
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
theorem smooth_at_large_center {F : (ℤ[X])[X]} {x y : ℝ}
    (hp : Irreducible F) (hd : F.natDegree ≠ 0) (hx : 1 < |x|)
    (hsize : (Size.int.poly.l1 F : ℝ)^(F.natDegree-1) *
      ((F.natDegree : ℝ) * Size.int.poly.l1 F)^F.natDegree < |x|-1)
    (hz : (graphHom (C y) F).eval x = 0) :
    (graphHom (C y) F.derivative).eval x ≠ 0 := by
  intro hz'
  have hn := resultant_derivative_ne_zero hp hd
  have hdiv := dvd_resultant_of_eval (mapRingHom (Int.castRingHom ℝ)) (C y)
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

theorem graph_subst_translation (F : (ℤ[X])[X]) (x y : ℝ) (v : ℝ[X]) :
    (graphHom v F).comp (X+C x) =
    (translate (Int.castRingHom ℝ) x y F).eval (v.comp (X+C x)-C y) := by
  rw [translate, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel, eval_map]
  let ψ := mapRingHom (Int.castRingHom ℝ)
  let χ := compRingHom (X+C x)
  rw [graphHom_as_eval]
  change χ ((F.map ψ).eval v) = eval₂ (χ.comp ψ) (χ v) F
  rw [← eval₂_map, eval₂_at_apply]

/-- Pulling a high total order back along any graph through the center
preserves the lower bound. This applies to every finite lift. -/
theorem graph_order {F : (ℤ[X])[X]} {x y : ℝ} {v : ℝ[X]} {r : ℕ}
    (ho : ∀ i j : ℕ, i + j < r →
      ((translate (Int.castRingHom ℝ) x y F).coeff j).coeff i = 0)
    (hv : v.eval x = y) : (X-C x)^r ∣ graphHom v F := by
  have hh : X ∣ v.comp (X+C x) - C y := by
    simpa [C_0] using
      (dvd_iff_isRoot.mpr (show IsRoot (v.comp (X+C x) - C y) (0:ℝ) by
        simp [IsRoot.def, eval_comp, hv]))
  have he := (hasOrder_iff_coeff.mpr ho).eval_dvd hh
  rw [← graph_subst_translation] at he
  have h' := (compRingHom (X-C x)).map_dvd he
  simpa only [coe_compRingHom_apply, pow_comp, X_comp, comp_assoc, add_comp,
    C_comp, sub_add_cancel, comp_X] using h'

/-- Orders are lost by at most the number of differentiations. -/
theorem graph_order_derivative {F : (ℤ[X])[X]} {x y : ℝ} {v : ℝ[X]} {r : ℕ}
    (ho : ∀ i j : ℕ, i + j < r →
      ((translate (Int.castRingHom ℝ) x y F).coeff j).coeff i = 0)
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

theorem graph_monomial (v : ℝ[X]) (a : ℤ[X]) (n : ℕ) :
    graphHom v (monomial n a) = a.map (Int.castRingHom ℝ) * v^n :=
  eval₂_monomial _ _

/-- Chain rule with the numerators still over the integers. -/
theorem chain (v : ℝ[X]) (P : R₂) :
    (graphHom v P).derivative =
      graphHom v (dx P) + graphHom v P.derivative * v.derivative := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, derivative_add, dx_add, hp, hq]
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
def M (v : ℝ[X]) (a b : ℕ) := X^a * v^b

/-- Cleared numerator recurrence in Section 8. -/
def cleared (F L : R₂) (a b : ℕ) : ℕ → R₂
  | 0 => L
  | s+1 =>
    B F * delta F (cleared F L a b s) +
    (B F * Q F a b - (2*s) * delta F (B F)) * cleared F L a b s

theorem graph_x (v : ℝ[X]) : graphHom v (C X) = X := by
  rw [graphHom, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_X]

theorem graph_y (v : ℝ[X]) : graphHom v X = v := eval₂_X _ _

theorem delta_error (v : ℝ[X]) (F P : R₂) :
    graphHom v (B F) * (graphHom v P).derivative - graphHom v (delta F P) =
      (graphHom v F).derivative * (X*v*graphHom v P.derivative) := by
  simp only [B, delta, chain, map_mul, map_sub, graph_x, graph_y]
  ring

private theorem deriv_power (p : ℝ[X]) (n : ℕ) :
    p * (p^n).derivative = n * p^n * p.derivative := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, map_add, C_eq_natCast, map_one, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem monomial_error (v : ℝ[X]) (F : R₂) (a b : ℕ) :
    graphHom v (B F) * (M v a b).derivative - M v a b * graphHom v (Q F a b) =
      (graphHom v F).derivative * ((b : ℝ[X])*X*M v a b) := by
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
private theorem product_step (D W M P q dp db : ℝ[X]) (k : ℕ) :
    D^(k+2)*W.derivative - M * (D*dp + (D*q - k*db)*P) =
    D^2 * (D^k*W - M*P).derivative - k*D*D.derivative*(D^k*W - M*P) +
    D*(D*M.derivative - M*q)*P +
    M*D*(D*P.derivative - dp) -
    k*M*(D*D.derivative - db)*P := by
  rw [derivative_sub, derivative_mul, derivative_mul, pow_add]
  linear_combination -(D*W) * deriv_power D k

private theorem delta_div {F : R₂} {v : ℝ[X]} {t : ℝ[X]} {r : ℕ}
    (ho : t^r ∣ graphHom v F) (P : R₂) :
    t^(r-1) ∣ graphHom v (B F) * (graphHom v P).derivative - graphHom v (delta F P) := by
  rw [delta_error]
  exact dvd_mul_of_dvd_left (pow_sub_one_dvd_derivative_of_pow_dvd ho) _

/-- Cleared derivative on a finite graph. This is the order-r version of
the rational-function identity in §8. Every polynomial in 'cleared' has
integer coefficients, even before restriction to the graph. -/
theorem derivative_cleared {F : R₂} {v : ℝ[X]} {t : ℝ[X]} {r : ℕ}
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

def combination (v : ℝ[X]) (L : Fin N → R₂) (a b : Fin N → ℕ)
    (e : Fin N → ℝ) : ℝ[X] :=
  ∑ j, C (e j) * (M v (a j) (b j) * graphHom v (L j))

private theorem iter_deriv_combination (v : ℝ[X]) (L : Fin N → R₂)
    (a b : Fin N → ℕ) (e : Fin N → ℝ) (s : ℕ) :
    derivative^[s] (combination v L a b e) =
      ∑ j, C (e j) * derivative^[s] (M v (a j) (b j) * graphHom v (L j)) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]
    simp only [derivative_C_mul, Function.iterate_succ_apply']

theorem row_vanishing {F : R₂} {v t : ℝ[X]} {q r : ℕ}
    (ho : t^q ∣ graphHom v F) {L : Fin N → R₂} {a b : Fin N → ℕ} {e : Fin N → ℝ}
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
theorem wronskian_height {F : R₂} {v : ℝ[X]} {x : ℝ} {q r : ℕ}
    (hp : Irreducible F) (hd : 0 < F.natDegree) (hx : 1 < |x|) (hy : v.eval x ≠ 0)
    (ho : (X-C x)^q ∣ graphHom v F) {L : Fin N → R₂} {a b : Fin N → ℕ} {e : Fin N → ℝ}
    (hcomb : (X-C x)^q ∣ combination v L a b e) (j : Fin N) (hj : e j ≠ 0)
    (hr : r+N ≤ q+1) (hne : ¬ F ∣ (W F L a b).det) :
    (|x|-1)^r ≤ (Size.int.poly.l1 F : ℝ)^(W F L a b).det.natDegree *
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
def translatedSum (x y : ℝ) (L : Fin N → R₂) (a b : Fin N → ℕ)
    (e : Fin N → ℝ) : (ℝ[X])[X] :=
  ∑ j, C (C (e j)) * ((C (X+C x))^(a j) * (X+C (C y))^(b j) *
    translate (Int.castRingHom ℝ) x y (L j))

theorem combination_subst (v : ℝ[X]) (x y : ℝ) (L : Fin N → R₂)
    (a b : Fin N → ℕ) (e : Fin N → ℝ) :
    (combination v L a b e).comp (X+C x) =
    (translatedSum x y L a b e).eval (v.comp (X+C x)-C y) := by
  simp only [combination, M, translatedSum, Polynomial.sum_comp, eval_finset_sum,
    mul_comp, pow_comp, C_comp, X_comp, graph_subst_translation _ x y,
    eval_mul, eval_C, eval_pow, eval_add, eval_X, sub_add_cancel]

theorem combination_order {x y : ℝ} {v : ℝ[X]} {r : ℕ} {L : Fin N → R₂}
    {a b : Fin N → ℕ} {e : Fin N → ℝ}
    (ho : HasOrder X r (translatedSum x y L a b e)) (hv : v.eval x = y) :
    (X-C x)^r ∣ combination v L a b e := by
  have hh : X ∣ v.comp (X+C x) - C y := by
    simpa [C_0] using
      (dvd_iff_isRoot.mpr (show IsRoot (v.comp (X+C x) - C y) (0:ℝ) by
        simp [IsRoot.def, eval_comp, hv]))
  have he := ho.eval_dvd hh
  rw [← combination_subst] at he
  have h' := (compRingHom (X-C x)).map_dvd he
  simpa only [coe_compRingHom_apply, pow_comp, X_comp, comp_assoc, add_comp,
    C_comp, sub_add_cancel, comp_X] using h'

/-- Full finite graph calculation from a smooth center and the total order
of the original sum. No graph, derivative identities, integrality, resultant
nonvanishing or resultant norm estimate have to be supplied by the caller. -/
theorem multiplicity_height {F : R₂} {x y : ℝ} {q r : ℕ}
    (hp : Irreducible F) (hd : 0 < F.natDegree) (hx : 1 < |x|) (hy : y ≠ 0)
    (hz : (graphHom (C y) F).eval x = 0)
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    {L : Fin N → R₂} {a b : Fin N → ℕ} {e : Fin N → ℝ}
    (hcomb : HasOrder X q (translatedSum x y L a b e)) (j : Fin N) (hj : e j ≠ 0)
    (hr : r+N ≤ q+1) (hne : ¬ F ∣ (W F L a b).det) :
    (|x|-1)^r ≤ (Size.int.poly.l1 F : ℝ)^(W F L a b).det.natDegree *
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
    rw [dx_monomial, coeff_monomial, coeff_monomial]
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
    rw [sum_insert hi, card_insert_of_not_mem hi, Nat.succ_mul, add_comm (s.card*h)]
    exact ((hp i).add ih).mono (by simp) le_rfl

private theorem product_bound {ι : Type*} (p : ι → R₂) (s : Finset ι)
    (hp : ∀ i, Bound (p i) d h) :
    Bound (∏ i ∈ s, p i) (s.card*d) (h^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nat 1
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_not_mem hi, Nat.succ_mul, add_comm (s.card*d), pow_succ']
    exact (hp i).mul ih

theorem determinant {M : Matrix (Fin N) (Fin N) R₂}
    (hm : ∀ i j, Bound (M i j) d h) :
    Bound M.det (N*d) ((N*h)^N) := by
  have hh : Size.int.poly.l1 M.det ≤ (N*h)^N := by
    apply (Size.int.poly.poly.det_le _).trans
    rw [show (N*h)^N = ∏ _i : Fin N, N*h by simp]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i _
    have hl := Finset.sum_le_sum (s := univ) (fun j _ => (hm i j).size)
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

/-! Source module Dn.Field -/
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
private def kills (A : ℕ → Fin N → K) (m : ℕ) (v : Fin N → K) : Prop :=
  ∀ i < m, ∑ j, A i j * v j = 0

private theorem next_killed (A : ℕ → Fin N → K)
    (hz : (Matrix.of fun (i j : Fin N) => A i.val j).det = 0) :
    ∃ m < N, ∀ v, kills A m v → ∑ j, A m j * v j = 0 := by
  classical
  obtain ⟨c, hc, he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  let s := univ.filter (fun i => c i ≠ 0)
  have he' : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let k := s.max' he'
  have hk : c k ≠ 0 := (mem_filter.mp (s.max'_mem he')).2
  refine ⟨k.val, k.isLt, ?_⟩
  intro v hv
  have hh : ∑ i, c i * (∑ j, A i.val j * v j) = 0 := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul]
    exact mul_eq_zero_of_left (congrFun he j) _
  rw [Finset.sum_eq_single k] at hh
  · exact (mul_eq_zero.mp hh).resolve_left hk
  · intro i _ hne
    by_cases h : c i = 0
    · simp [h]
    have hle : i ≤ k := s.le_max' i (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [hv i.val (Fin.lt_def.mp (lt_of_le_of_ne hle hne)), mul_zero]
  · simp

private theorem constant_vector (D : K →+ K) (hone : D 1 = 0)
    (V : (Fin N → K) → Prop) (scale : ∀ v, V v → ∀ c, V (fun j => v j*c))
    (stable : ∀ v, V v → V (fun j => D (v j)))
    (hne : ∃ v, v ≠ 0 ∧ V v) :
    ∃ v, v ≠ 0 ∧ V v ∧ ∀ j, D (v j) = 0 := by
  classical
  let support (v : Fin N → K) := univ.filter (fun i => v i ≠ 0)
  have hh : ∃ n : ℕ, ∃ v, v ≠ 0 ∧ V v ∧ (support v).card = n := by
    obtain ⟨v,hv,hk⟩ := hne
    exact ⟨_,v,hv,hk,rfl⟩
  obtain ⟨v,hv,hk,hmin⟩ := Nat.find_spec hh
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let u := fun j => v j * (v i)⁻¹
  have hu : u i = 1 := mul_inv_cancel₀ hi
  have hu' := scale v hk (v i)⁻¹
  refine ⟨u, fun h => one_ne_zero (hu.symm.trans (congrFun h i)), hu', ?_⟩
  intro j
  by_contra hn
  let w := fun j => D (u j)
  have hw : w ≠ 0 := fun h => hn (congrFun h j)
  have hs : support w ⊂ support v := by
    refine (ssubset_iff_of_subset ?_).mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩
    · intro l hl
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro hz
      exact (mem_filter.mp hl).2 (by simp [w,u,hz])
    · simp [support,w,hu,hone]
  have hlt : (support w).card < Nat.find hh := (card_lt_card hs).trans_eq hmin
  exact Nat.find_min hh hlt ⟨w,hw,stable u hu',rfl⟩

/-- A differential Wronskian criterion with arbitrary row scaling.
The derivative relation on consecutive rows is enough to propagate
annihilators. A minimal-support annihilator then has constant coefficients
after normalization. -/
theorem differential_rank (A : ℕ → Fin N → K) (D : K →+ K)
    (hleib : ∀ a b, D (a*b) = D a*b+a*D b) {u : K} (hu : u ≠ 0)
    (μ : ℕ → K) (hrec : ∀ i j, u * D (A i j) = A (i+1) j + μ i * A i j)
    (hind : ∀ v : Fin N → K, (∀ j, D (v j) = 0) → (∑ j, A 0 j * v j) = 0 → v = 0) :
    (Matrix.of fun (i j : Fin N) => A i.val j).det ≠ 0 := by
  intro hz
  obtain ⟨m, hm, hnext⟩ := next_killed A hz
  have hone : D 1 = 0 := by
    have hh := hleib 1 1
    rw [one_mul, one_mul, mul_one] at hh
    exact add_left_cancel ((add_zero (D 1)).trans hh).symm
  have scale : ∀ v, kills A m v → ∀ c, kills A m (fun j => v j * c) := by
    intro v hv c i hi
    simp only [← mul_assoc, ← Finset.sum_mul, hv i hi, zero_mul]
  have stable : ∀ v, kills A m v → kills A m (fun j => D (v j)) := by
    intro v hv i hi
    have hs : ∑ j, A (i+1) j * v j = 0 := by
      rcases (Nat.succ_le_of_lt hi).eq_or_lt with he|hl
      · rw [show i+1 = m from he]; exact hnext v hv
      · exact hv _ hl
    have he := congrArg D (hv i hi)
    simp only [map_zero, map_sum, hleib, Finset.sum_add_distrib] at he
    have hD : ∑ j, D (A i j) * v j = 0 := by
      apply mul_left_cancel₀ hu
      rw [mul_zero, Finset.mul_sum]
      simp only [← mul_assoc, hrec, add_mul, Finset.sum_add_distrib, hs, zero_add]
      simp only [mul_assoc, ← Finset.mul_sum, hv i hi, mul_zero]
    rw [hD,zero_add] at he
    exact he
  have hne : ∃ v, v ≠ 0 ∧ kills A m v := by
    obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    exact ⟨v,hv,fun i hi => congrFun he ⟨i,lt_trans hi hm⟩⟩
  obtain ⟨v,hv,hk,hc⟩ := constant_vector D hone _ scale stable hne
  apply hv
  apply hind v hc
  by_cases hm0 : m = 0
  · subst m
    exact hnext v hk
  exact hk _ (by omega)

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

/-- If the restrictions are independent over differential constants,
the arithmetic determinant is nonzero on the curve. -/
theorem not_dvd_of_independent (φ : R₂ →+* K) (D : K →+ K)
    (dm : ∀ a b, D (a*b) = D a*b+a*D b) {F : R₂}
    (dc : ∀ P, D (φ P) * φ (B F) = φ (delta F P))
    (hf : φ F = 0) (hb : φ (B F) ≠ 0)
    (L : Fin N → R₂) (a b : Fin N → ℕ)
    (hind : ∀ v : Fin N → K, (∀ j, D (v j) = 0) →
      (∑ j, φ (C X)^(a j) * φ X^(b j) * φ (L j) * v j) = 0 → v = 0) :
    ¬ F ∣ (W F L a b).det := by
  let A (i : ℕ) (j : Fin N) := D^[i] (φ (C X)^(a j) * φ X^(b j) * φ (L j))
  have hr := differential_rank A D dm one_ne_zero (fun _ => 0) (by
    intro i j
    simp [A, Function.iterate_succ_apply']) hind
  intro hd
  have hh := φ.map_dvd hd
  rw [hf, zero_dvd_iff] at hh
  have he := field_det_identity φ D dm dc L a b
  rw [hh, mul_zero] at he
  exact (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ hb)) hr) he

end Dn.Jet
end
end

/-! Source module Dn.Taylor -/
section
/-! Arithmetic step of §8. All divisibilities are integral, with no
coprimality hypotheses. The analytic bound is a separate input. -/
noncomputable section
namespace Dn.Jets
open Polynomial Sylvester Finset

theorem shift_univariate {P : ℤ[X]} {c x : ℤ} {k : ℕ} (h : X^k ∣ P) (hx : c ∣ x)
    (i : ℕ) : c^(k-i) ∣ (taylor x P).coeff i := by
  rw [taylor_coeff,eval_eq_sum_range]
  apply Finset.dvd_sum
  intro l _
  rw [hasseDeriv_coeff]
  by_cases hl : l+i < k
  · rw [X_pow_dvd_iff.mp h _ hl, mul_zero, zero_mul]
    exact dvd_zero _
  · exact dvd_mul_of_dvd_right
      ((pow_dvd_pow c (show k-i ≤ l by omega)).trans (pow_dvd_pow_of_dvd hx l)) _

/-- Bivariate Taylor coefficient after translating by multiples of c. -/
theorem shift {P : (ℤ[X])[X]} {c x y : ℤ} {K : ℕ}
    (ho : HasOrder X K P) (hx : c ∣ x) (hy : c ∣ y) (i j : ℕ) :
    c^(K-i-j) ∣ ((translate (RingHom.id ℤ) x y P).coeff j).coeff i := by
  let ψ := (compRingHom (X+C x)).comp (mapRingHom (RingHom.id ℤ))
  change c^(K-i-j) ∣ ((taylor (C y) (P.map ψ)).coeff j).coeff i
  rw [taylor_coeff, eval_eq_sum_range, finset_sum_coeff]
  apply Finset.dvd_sum
  intro l _
  rw [hasseDeriv_coeff,coeff_map,← C_pow, coeff_mul_C, ← C_eq_natCast, coeff_C_mul]
  have h1 := shift_univariate (ho (l+j)) hx i
  have he : ψ (P.coeff (l+j)) = taylor x (P.coeff (l+j)) := by
    change ((P.coeff (l+j)).map (RingHom.id ℤ)).comp (X+C x) = _
    rw [Polynomial.map_id, taylor_apply]
  rw [he]
  have hs : K-i-j ≤ K-(l+j)-i+l := by omega
  apply dvd_trans (pow_dvd_pow c hs)
  rw [pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_right h1 _) (pow_dvd_pow_of_dvd hy _)

/-- Finite convolution after clearing the basis-function denominators.
The integer z indexed by a term includes the scaled radical Taylor
coefficient, the unused power of D₁ and any combinatorial weight. -/
theorem common_power {ι : Type*} (s : Finset ι) (P : ι → (ℤ[X])[X])
    (i j : ι → ℕ) (z : ι → ℤ) {c x y : ℤ} {K h : ℕ}
    (ho : ∀ t ∈ s, HasOrder X K (P t)) (hx : c ∣ x) (hy : c ∣ y)
    (hl : ∀ t ∈ s, i t + j t ≤ h) :
    c^(K-h) ∣ ∑ t ∈ s, ((translate (RingHom.id ℤ) x y (P t)).coeff
      (j t)).coeff (i t) * z t := by
  apply Finset.dvd_sum
  intro t ht
  have := hl t ht
  apply dvd_mul_of_dvd_left
  exact dvd_trans (pow_dvd_pow c (by omega : K-h ≤ K-i t-j t))
    (shift (ho t ht) hx hy _ _)

/-- The factor |n|^(q(i+j)) is included in D₀. We allow losses of
floor(K/10) in each of the analytic estimate and the initial multiplier. -/
theorem vanishing {K k h : ℕ} {c D₀ D₁ : ℤ} {L : ℝ}
    (hK : 0 < K) (hk : k ≤ K/100) (hh : h ≤ K/100)
    (hc : 1 < c) (h0 : 0 < D₀) (h1 : 0 < D₁)
    (hb0 : D₀ ≤ c^(K/10)) (hb1 : D₁ ≤ c^9)
    (hbL : |L| ≤ (c : ℝ)^(4*k+K/10))
    (hint : ∃ w : ℤ, (D₀ : ℝ) * (D₁ : ℝ)^h * L = (w : ℝ) ∧ c^(K-2*k-h) ∣ w) :
    L = 0 := by
  obtain ⟨w, hw, hd⟩ := hint
  have hc' : (1:ℝ) < c := by exact_mod_cast hc
  have hp0 : 0 < (D₀ : ℝ) := by exact_mod_cast h0
  have hp1 : 0 < (D₁ : ℝ) := by exact_mod_cast h1
  have hb0' : (D₀ : ℝ) ≤ (c:ℝ)^(K/10) := by exact_mod_cast hb0
  have hb1' : (D₁ : ℝ) ≤ (c:ℝ)^9 := by exact_mod_cast hb1
  by_contra hn
  have hw' : w ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at hw
    exact mul_ne_zero (mul_ne_zero hp0.ne' (pow_ne_zero h hp1.ne')) hn hw
  have hl := Int.le_of_dvd (abs_pos.mpr hw') ((dvd_abs _ _).mpr hd)
  have he : (c:ℝ)^(K-2*k-h) ≤ |(w:ℝ)| := by exact_mod_cast hl
  have hu : |(w:ℝ)| < (c:ℝ)^(K-2*k-h) := by
    rw [← hw,abs_mul,abs_of_pos (mul_pos hp0 (pow_pos hp1 h))]
    calc
      _ ≤ (c:ℝ)^(K/10) * ((c:ℝ)^9)^h * (c:ℝ)^(4*k+K/10) := by gcongr
      _ = (c:ℝ)^(K/10+9*h+(4*k+K/10)) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ < _ := pow_lt_pow_right₀ hc' (by omega)
  exact hu.not_le he

end Dn.Jets
end
end

/-! Source module Dn.Multiplicity -/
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
  e : Fin N → ℝ

namespace Columns
def value (s : Columns) (x y : ℝ) := translatedSum x y s.L s.a s.b s.e
def onGraph (s : Columns) (v : ℝ[X]) := combination v s.L s.a s.b s.e
def det (s : Columns) (F : (ℤ[X])[X]) := (W F s.L s.a s.b).det

theorem discarded (s : Columns) (v t : ℝ[X]) (F : (ℤ[X])[X])
    (hf : t ∣ graphHom v F) (hl : ∀ i, F ∣ s.L i) :
    t ∣ s.onGraph v := by
  unfold onGraph combination
  apply Finset.dvd_sum
  intro i _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (hf.trans ((graphHom v).map_dvd (hl i))) _) _

theorem restrict_sum (s z : Columns) {x y : ℝ} {q : ℕ} (v : ℝ[X]) (hv : v.eval x = y)
    (h : HasOrder X q (s.value x y + z.value x y)) :
    (X-C x)^q ∣ s.onGraph v + z.onGraph v := by
  have hh : X ∣ v.comp (X+C x)-C y := by
    simpa [C_0] using
      (dvd_iff_isRoot.mpr (show IsRoot (v.comp (X+C x)-C y) (0:ℝ) by
        simp [IsRoot.def,eval_comp,hv]))
  have he := h.eval_dvd hh
  rw [eval_add,value,value,← combination_subst,← combination_subst,← add_comp] at he
  have hh' := (compRingHom (X-C x)).map_dvd he
  simpa only [onGraph,coe_compRingHom_apply,pow_comp,X_comp,comp_assoc,
    add_comp,C_comp,sub_add_cancel,comp_X] using hh'

theorem surviving_height (s z : Columns) {F : (ℤ[X])[X]} {x y : ℝ} {q r : ℕ}
    (hp : Irreducible F) (hd : 0 < F.natDegree) (hx : 1 < |x|) (hy : y ≠ 0)
    (hz : (graphHom (C y) F).eval x = 0)
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    (h : HasOrder X q (s.value x y + z.value x y)) (hc : ∀ i, F ∣ z.L i)
    (j : Fin s.N) (hj : s.e j ≠ 0)
    (hr : r+s.N ≤ q+1) (hne : ¬ F ∣ s.det F) :
    (|x|-1)^r ≤ (bheight F : ℝ)^(s.det F).natDegree *
      (bheight (s.det F) : ℝ)^F.natDegree := by
  obtain ⟨v,hv,ho⟩ := graph_lift F hz hs q
  have hsum := restrict_sum s z v hv h
  have hzero := discarded z v _ F ho hc
  have hgood : (X-C x)^q ∣ s.onGraph v := by
    simpa only [add_sub_cancel_right] using dvd_sub hsum hzero
  exact wronskian_height (L := s.L) (a := s.a) (b := s.b) (e := s.e)
    hp hd hx (hv ▸ hy) ho hgood j hj hr hne
end Columns

/-- The arithmetic condition on one normalized Taylor coefficient.
Each term carries an integer after multiplying by D₀ D₁^h. -/
def Cleared (x y D₀ D₁ : ℤ) (K h : ℕ) (L : ℝ) : Prop :=
  ∃ (m : ℕ) (P : Fin m → (ℤ[X])[X]) (i j : Fin m → ℕ) (z : Fin m → ℤ),
    (∀ t, HasOrder X K (P t)) ∧ (∀ t, i t + j t ≤ h) ∧
    (D₀ : ℝ) * (D₁ : ℝ)^h * L =
    ((∑ t, ((translate (RingHom.id ℤ) x y (P t)).coeff
      (j t)).coeff (i t) * z t : ℤ) : ℝ)

/-- The integer and analytic bounds at the center imply genuine total
vanishing. This theorem uses the integral congruences, not vanishing as an input. -/
theorem jets_vanish {c x y D₀ D₁ : ℤ} {K k : ℕ} (g : (ℝ[X])[X])
    (hK : 0 < K) (hk : k ≤ K/100) (hc : 1 < c) (hx : c ∣ x) (hy : c ∣ y)
    (h0 : 0 < D₀) (h1 : 0 < D₁) (hb0 : D₀ ≤ c^(K/10)) (hb1 : D₁ ≤ c^9)
    (hb : ∀ i j : ℕ, i+j ≤ K/100 →
      |(g.coeff j).coeff i| ≤ (c : ℝ)^(4*k+K/10))
    (hclear : ∀ i j : ℕ, i+j ≤ K/100 →
      Cleared x y D₀ D₁ (K-2*k) (i+j) ((g.coeff j).coeff i)) :
    HasOrder X (K/100+1) g := by
  apply hasOrder_iff_coeff.mpr
  intro i j hij
  have hh : i+j ≤ K/100 := by omega
  obtain ⟨m,P,u,v,z,hp,hl,he⟩ := hclear i j hh
  exact Jets.vanishing hK hk hh hc h0 h1 hb0 hb1 (hb i j hh)
    ⟨_,he,Jets.common_power univ P u v z (fun t _ => hp t) hx hy (fun t _ => hl t)⟩

end Dn
end
end

/-! Source module Dn.Elimination -/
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

/-- Joint finite bound used in the last resultant. -/
def expense (N D h k l A : ℕ) : ℕ :=
  h^(N*(k+N*(2*D+4))) * ((N*(cost N D h k A ^ N * l))^N)^D

theorem finite_height (s z : Columns) {F : R₂} {x y : ℝ} {q r D h k l A : ℕ}
    (hp : Irreducible F) (hd : 0 < F.natDegree) (hx : 1 < |x|) (hy : y ≠ 0)
    (hz : (graphHom (C y) F).eval x = 0)
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    (hord : HasOrder X q (s.value x y + z.value x y)) (hc : ∀ i, F ∣ z.L i)
    (j : Fin s.N) (hj : s.e j ≠ 0) (hr : r+s.N ≤ q+1)
    (hb : Bound F D h) (hl : ∀ i, Bound (s.L i) k l) (ha : ∀ i, s.a i + s.b i ≤ A)
    (hh : 1 ≤ h) (hl' : 1 ≤ l)
    (hne : ¬ F ∣ s.det F) :
    (|x|-1)^r ≤ (expense s.N D h k l A : ℝ) := by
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
structure Factors (x y : ℝ) (D B : ℕ) where
  m : ℕ
  P : Fin m → R₂
  t : Fin m → ℕ
  r : Fin m → ℕ
  prime : ∀ i, Irreducible (P i)
  ord : ∀ i, Vanishes (P i) x y (r i)
  inner : ∀ i j, ((P i).coeff j).natDegree ≤ t i
  norm : ∀ i, bheight (P i) ≤ B^(t i)
  budget : ∑ i, ((P i).natDegree + t i) < D * ∑ i, r i

/-- At one of the arithmetic factors, every split into surviving and
discarded columns must either have vanishing determinant on the component
or pay the indicated height cost. -/
theorem multiplicity {x y : ℝ} {D B q : ℕ} (f : Factors x y D B)
    (hD : 1 ≤ D) (hB : 2 ≤ B) (hx : (B : ℝ)^(32*D^2) < |x|-1) (hy : y ≠ 0)
    (g : (ℝ[X])[X]) (hg : HasOrder X q g) :
    ∃ i, f.r i = 1 ∧ Bound (f.P i) D (B^D) ∧
      (graphHom (C y) (f.P i)).eval x = 0 ∧
      (graphHom (C y) (f.P i).derivative).eval x ≠ 0 ∧
      ∀ (s z : Columns) (k l A r : ℕ),
      g = s.value x y + z.value x y → (∀ j, f.P i ∣ z.L j) →
      (∃ j, s.e j ≠ 0) → r+s.N ≤ q+1 → (∀ j, Bound (s.L j) k l) →
      (∀ j, s.a j + s.b j ≤ A) → 1 ≤ l →
      f.P i ∣ s.det (f.P i) ∨ (|x|-1)^r ≤ (expense s.N D (B^D) k l A : ℝ) := by
  have hB' : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hx' : 1 < |x| := by
    have := pow_nonneg (by positivity : 0 ≤ (B:ℝ)) (32*D^2)
    linarith
  obtain ⟨i,hi,ht,hpos,hd,hh,hz,hs⟩ :=
    select_smooth f.P f.t f.r hD hB' hx f.prime f.ord
      (fun i => by exact_mod_cast f.norm i) f.budget
  have hbound : Bound (f.P i) D (B^D) :=
    ⟨hd,fun j => (f.inner i j).trans ht,by exact_mod_cast hh⟩
  refine ⟨i,hi,hbound,hz,hs,?_⟩
  rintro s z k l A r he hc ⟨j,hj⟩ hr hl ha hl'
  by_cases hn : f.P i ∣ s.det (f.P i)
  · exact Or.inl hn
  · rw [he] at hg
    exact Or.inr (finite_height s z (f.prime i) hpos hx' hy hz hs hg hc j hj hr
      hbound hl ha (one_le_pow₀ (by omega)) hl' hn)

end Dn
end
end

/-! Source module Dn.Places -/
section
/-!
Field-theoretic implication in §8. The two places and their geometric
bounds must be supplied. The matrix minors need no order assumptions
beyond those bounds on restrictions of low-degree polynomials.
-/
noncomputable section
namespace Dn.Curve
open Matrix Polynomial Jet
local notation "R₂" => (ℤ[X])[X]
variable {K ι : Type*} [Field K] {δ : K → K}

theorem Place.power (w : Place δ) {u : K} (hu : u ≠ 0) (k : ℕ) :
    w.ord (u^k) = k * w.ord u := by
  induction k with
  | zero =>
    have h := w.mul (one_ne_zero : (1:K) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    omega
  | succ k ih =>
    rw [pow_succ,w.mul (pow_ne_zero _ hu) hu,ih,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

private theorem coordinate_bound {a b c d x y L D : ℤ}
    (hne : a*d-b*c ≠ 0) (hb : |b| ≤ D) (hd : |d| ≤ D)
    (h₁ : |x*a+y*b| ≤ 2*L) (h₂ : |x*c+y*d| ≤ 2*L) :
    |x| ≤ 4*L*D := by
  have hl := le_trans (abs_nonneg _) h₁
  have hp := le_trans (abs_nonneg _) hb
  calc
    |x| ≤ |x*(a*d-b*c)| := by
      rw [abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hne)
    _ = |(x*a+y*b)*d - (x*c+y*d)*b| := by congr 1; ring
    _ ≤ |(x*a+y*b)*d| + |(x*c+y*d)*b| := abs_sub _ _
    _ ≤ 2*L*D + 2*L*D := by rw [abs_mul,abs_mul]; gcongr
    _ = 4*L*D := by ring

theorem two_rows {a b c d x y L D : ℤ}
    (hne : a*d-b*c ≠ 0) (ha : |a| ≤ D) (hb : |b| ≤ D) (hc : |c| ≤ D) (hd : |d| ≤ D)
    (h₁ : |x*a+y*b| ≤ 2*L) (h₂ : |x*c+y*d| ≤ 2*L) :
    |x|+|y| ≤ 8*L*D := by
  have h := coordinate_bound hne hb hd h₁ h₂
  have h' := coordinate_bound (a := b) (c := d) (x := y) (y := x)
    (by intro h0; apply hne; linarith) ha hc (by rwa [add_comm]) (by rwa [add_comm])
  linarith

theorem separate_by_orders (A : ℕ → ι → K) (u v : K) (a b : ι → ℕ)
    (hu : u ≠ 0) (hv : v ≠ 0) (w z : Place δ)
    {D L : ℤ} {N : ℕ} (hw : Controlled A w L N) (hz : Controlled A z L N)
    (h₁ : |w.ord u| ≤ D) (h₂ : |w.ord v| ≤ D)
    (h₃ : |z.ord u| ≤ D) (h₄ : |z.ord v| ≤ D)
    (hne : w.ord u * z.ord v - w.ord v * z.ord u ≠ 0)
    (gap : ∀ i j, i ≠ j → 8*L*D < |(a i:ℤ)-a j| + |(b i:ℤ)-b j|) :
    Separated A (fun j => u^(a j)*v^(b j)) δ N := by
  intro i j hij
  by_cases h : 2*L < |w.ord (u^(a i)*v^(b i))-w.ord (u^(a j)*v^(b j))|
  · exact ⟨w,L,hw,h⟩
  refine ⟨z,L,hz,?_⟩
  by_contra h'
  have he (ω : Place δ) : ω.ord (u^(a i)*v^(b i))-ω.ord (u^(a j)*v^(b j)) =
      ((a i:ℤ)-a j)*ω.ord u + ((b i:ℤ)-b j)*ω.ord v := by
    rw [ω.mul (pow_ne_zero _ hu) (pow_ne_zero _ hv),ω.mul (pow_ne_zero _ hu) (pow_ne_zero _ hv),
      ω.power hu,ω.power hu,ω.power hv,ω.power hv]
    ring
  dsimp only at h'
  rw [he w] at h
  rw [he z] at h'
  exact (gap _ _ hij).not_le (two_rows hne h₁ h₂ h₃ h₄ (le_of_not_gt h) (le_of_not_gt h'))

def degCost (N D k : ℕ) := N*(k+N*(2*D+4))

/-- The order bound on restrictions, only for the finite degree range used. -/
def LocalBound (φ : R₂ →+* K) (w : Place δ) (L : ℤ) (T : ℕ) : Prop :=
  ∀ P : R₂, P.natDegree ≤ T → (∀ j, (P.coeff j).natDegree ≤ T) →
    φ P ≠ 0 → |w.ord (φ P)| ≤ L

def rows (φ : R₂ →+* K) (F : R₂) (s : Columns) (i : ℕ) (j : Fin s.N) :=
  φ (cleared F (s.L j) (s.a j) (s.b j) i)

theorem control_of_degree {φ : R₂ →+* K} {F : R₂} {s : Columns} {w : Place δ}
    {d h k l A : ℕ} {L : ℤ} (hf : Bound F d h) (hs : ∀ j, Bound (s.L j) k l)
    (ha : ∀ j, s.a j + s.b j ≤ A)
    (hw : LocalBound φ w L (degCost s.N d k)) : Controlled (rows φ F s) w L s.N := by
  intro n hn p
  have hb := hf.wronskian (p := s.L ∘ p) (a := s.a ∘ p) (b := s.b ∘ p)
    (fun j => hs (p j)) (fun j => ha (p j))
  have he : (firstRows (rows φ F s) p).det = φ (W F (s.L ∘ p) (s.a ∘ p) (s.b ∘ p)).det := by
    rw [RingHom.map_det]; rfl
  have hu : n*(k+n*(2*d+4)) ≤ degCost s.N d k := by unfold degCost; gcongr
  rw [he]
  exact hw _ (hb.outer.trans hu) (fun j => (hb.inner j).trans hu)

/-- The remaining function-field hypotheses. A geometric proof has to
construct this data from the actual small curve and the Pell center. -/
structure Branch (K : Type*) [Field K] (F : R₂) (s : Columns) (d k : ℕ) where
  φ : R₂ →+* K
  D : K →+ K
  prod : ∀ a b, D (a*b) = D a*b + a*D b
  chain : ∀ P, D (φ P) * φ (B F) = φ (delta F P)
  zero : φ F = 0
  regular : φ (B F) ≠ 0
  live : ∀ j, φ (s.L j) ≠ 0
  w : Place D
  z : Place D
  L : ℤ
  hw : LocalBound φ w L (degCost s.N d k)
  hz : LocalBound φ z L (degCost s.N d k)
  wu : |w.ord (φ (C X))| ≤ d
  wv : |w.ord (φ X)| ≤ d
  zu : |z.ord (φ (C X))| ≤ d
  zv : |z.ord (φ X)| ≤ d
  rank : w.ord (φ (C X)) * z.ord (φ X) - w.ord (φ X) * z.ord (φ (C X)) ≠ 0
  gap : ∀ i j, i ≠ j → 8*L*d < |(s.a i:ℤ)-s.a j| + |(s.b i:ℤ)-s.b j|

theorem Branch.nondivides {F : R₂} {s : Columns} {d h k l A : ℕ}
    (g : Branch K F s d k) (hf : Bound F d h) (hs : ∀ j, Bound (s.L j) k l)
    (ha : ∀ j, s.a j + s.b j ≤ A) : ¬ F ∣ s.det F := by
  have hr := g.regular
  simp only [B, map_mul, ne_eq, mul_eq_zero, not_or] at hr
  have hu := hr.1.1
  have hv := hr.1.2
  let M (j : Fin s.N) := g.φ (C X)^(s.a j) * g.φ X^(s.b j)
  let f (j : Fin s.N) := M j * g.φ (s.L j)
  have hM : ∀ j, M j ≠ 0 := fun _ => mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)
  have hfn : ∀ j, f j ≠ 0 := fun j => mul_ne_zero (hM j) (g.live j)
  have hsep : Separated (rows g.φ F s) M g.D s.N := separate_by_orders _ _ _ _ _ hu hv g.w g.z
    (control_of_degree hf hs ha g.hw) (control_of_degree hf hs ha g.hz)
    g.wu g.wv g.zu g.zv g.rank g.gap
  have hn := independent (rows g.φ F s) M f g.D (fun i => g.φ (B F)^(2*i))
    (map_zero g.D) (map_add g.D) g.prod hfn hM (fun _ => pow_ne_zero _ g.regular)
    (fun i j => field_cleared g.φ g.D g.prod g.chain (s.L j) (s.a j) (s.b j) i)
    hsep le_rfl id Function.injective_id
  intro hd
  have hh := g.φ.map_dvd hd
  rw [g.zero,zero_dvd_iff] at hh
  have he := field_det_identity g.φ g.D g.prod g.chain s.L s.a s.b
  unfold Columns.det at hh
  rw [hh,mul_zero] at he
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ g.regular)) hn he

end Dn.Curve
end
end

/-! Source module Dn.Restriction -/
section
/-!
The arithmetic curve can be treated over the fraction field of its
integer coordinate ring. Its restriction homomorphism has exactly the
principal kernel (F), and smoothness at the given center makes the
clearing factor B nonzero there. A separating family of places supplies
the two rows used in §8.
-/

noncomputable section
namespace Dn.Curve
open Polynomial Jet Sylvester
local notation "R₂" => (ℤ[X])[X]

/-- Restrict integral polynomials to the generic point of an irreducible
arithmetic curve. The kernel statement uses divisibility over the integers. -/
theorem restriction_exists {F : R₂} (hf : Irreducible F) :
    ∃ (K : Type) (_ : Field K) (φ : R₂ →+* K), ∀ P, φ P = 0 ↔ F ∣ P := by
  let I := Ideal.span ({F} : Set R₂)
  letI : I.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  let A := R₂ ⧸ I
  let K := FractionRing A
  refine ⟨K, inferInstance, (algebraMap A K).comp (Ideal.Quotient.mk I), ?_⟩
  intro P
  rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton

/-- Smoothness and invertibility of the two coordinates at one point
ensure that B is nonzero at the generic point. -/
theorem not_dvd_B {F : R₂} {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : (graphHom (C y) F).eval x = 0)
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0) : ¬ F ∣ B F := by
  intro hd
  have he := (evalRingHom x).map_dvd ((graphHom (C y)).map_dvd hd)
  change (graphHom (C y) F).eval x ∣ (graphHom (C y) (B F)).eval x at he
  rw [hz, zero_dvd_iff, B, map_mul, map_mul, graph_x, graph_y,
    eval_mul, eval_mul, eval_X, eval_C] at he
  exact mul_ne_zero (mul_ne_zero hx hy) hs he

theorem smooth_restriction {F : R₂} (hf : Irreducible F)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : (graphHom (C y) F).eval x = 0)
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0) :
    ∃ (K : Type) (_ : Field K) (φ : R₂ →+* K),
      (∀ P, φ P = 0 ↔ F ∣ P) ∧ φ F = 0 ∧ φ (B F) ≠ 0 ∧
      φ (C X) ≠ 0 ∧ φ X ≠ 0 := by
  obtain ⟨K,hK,φ,hker⟩ := restriction_exists hf
  have hb : φ (B F) ≠ 0 := fun h => not_dvd_B hx hy hz hs ((hker _).mp h)
  refine ⟨K,hK,φ,hker,(hker _).mpr dvd_rfl,hb,?_⟩
  simp only [B, map_mul, ne_eq, mul_eq_zero, not_or] at hb
  exact hb.1

variable {K ι : Type*} [Field K] {δ : K → K}

theorem Place.signed_power (w : Place δ) {u : K} (hu : u ≠ 0) (k : ℤ) :
    w.ord (u^k) = k * w.ord u := by
  have h1 := w.mul (one_ne_zero : (1:K) ≠ 0) one_ne_zero
  rw [one_mul] at h1
  have h0 : w.ord 1 = 0 := by omega
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using w.power hu n
  | negSucc n =>
    have he := w.mul (pow_ne_zero (n+1) hu) (inv_ne_zero (pow_ne_zero (n+1) hu))
    rw [mul_inv_cancel₀ (pow_ne_zero _ hu), h0, w.power hu] at he
    rw [zpow_negSucc, Int.negSucc_eq, neg_mul]
    exact eq_neg_of_add_eq_zero_right he.symm

/-- Extract two places by testing the monomial with exponent vector
(v-order, minus u-order) at the first place. -/
theorem independent_places {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (ω : ι → Place δ)
    (detect : ∀ a : K, a ≠ 0 → (∀ i, (ω i).ord a = 0) → δ a = 0)
    (hind : ∀ p q : ℤ, δ (u^p * v^q) = 0 → p = 0 ∧ q = 0) :
    ∃ i j, (ω i).ord u * (ω j).ord v - (ω i).ord v * (ω j).ord u ≠ 0 := by
  have htest (p q : ℤ) (h : ∀ i, p*(ω i).ord u + q*(ω i).ord v = 0) : p = 0 ∧ q = 0 := by
    refine hind p q (detect _ (mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hv)) ?_)
    intro i
    rw [(ω i).mul (zpow_ne_zero _ hu) (zpow_ne_zero _ hv), (ω i).signed_power hu,
      (ω i).signed_power hv]
    exact h i
  have he : ∃ i, (ω i).ord u ≠ 0 := by
    by_contra! h
    exact one_ne_zero (htest 1 0 (fun i => by simp [h i])).1
  obtain ⟨i,hi⟩ := he
  refine ⟨i,?_⟩
  by_contra! h
  have hh := htest ((ω i).ord v) (-(ω i).ord u) (fun j => by
    rw [neg_mul]; linarith [h j])
  exact hi (neg_eq_zero.mp hh.2)

/-- A purely integral criterion for multiplicative independence. For a
relation modulo differential constants, cross-multiply the monomials
and apply the formula for the first derivative, with no division by a
coordinate or any extension of the coefficient field. -/
theorem independent_of_weights {φ : R₂ →+* K} {F : R₂} (hker : ∀ P, φ P = 0 ↔ F ∣ P)
    (hb : φ (B F) ≠ 0) (dm : ∀ a b, δ (a*b) = δ a*b+a*δ b)
    (dc : ∀ P, δ (φ P) * φ (B F) = φ (delta F P))
    (hw : ∀ a b c d : ℕ, F ∣ Q F a b - Q F c d → a = c ∧ b = d)
    (p q : ℤ) (hh : δ (φ (C X)^p * φ X^q) = 0) : p = 0 ∧ q = 0 := by
  simp only [B, map_mul, ne_eq, mul_eq_zero, not_or] at hb
  have hu := hb.1.1
  have hv := hb.1.2
  have splitPow (u : K) (h : u ≠ 0) (n : ℤ) :
      u^n * u^(-n).toNat = u^n.toNat := by
    rw [← zpow_natCast, ← zpow_add₀ h, ← zpow_natCast]
    congr 1
    omega
  let m := φ (C X)^p * φ X^q
  let left := φ (C X)^p.toNat * φ X^q.toNat
  let right := φ (C X)^(-p).toNat * φ X^(-q).toNat
  have he : left = m * right := by
    unfold left m right
    rw [mul_mul_mul_comm (φ (C X)^p), splitPow _ hu p, splitPow _ hv q]
  have hleft : left ≠ 0 := mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)
  have heq : φ (Q F p.toNat q.toNat) = φ (Q F (-p).toNat (-q).toNat) := by
    apply mul_left_cancel₀ hleft
    change left * _ = left * _
    have hl : δ left * φ (B F) = left * φ (Q F p.toNat q.toNat) :=
      field_monomial φ δ dm dc _ _
    have hr : δ right * φ (B F) = right * φ (Q F (-p).toNat (-q).toNat) :=
      field_monomial φ δ dm dc _ _
    rw [← hl, he, dm, show δ m = 0 from hh, zero_mul, zero_add, mul_assoc, hr, mul_assoc m right]
  have he' := hw p.toNat q.toNat (-p).toNat (-q).toNat
    ((hker _).mp (by rw [map_sub, heq, sub_self]))
  omega

/-- Produce a branch from a separating family. The hypotheses on the two
chosen rows, the zero of F, regularity and the survival of columns all
follow from the displayed data. -/
theorem branch_exists {F : R₂} {s : Columns} {d k : ℕ} {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : (graphHom (C y) F).eval x = 0) (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    (φ : R₂ →+* K) (hker : ∀ P, φ P = 0 ↔ F ∣ P)
    (D : K →+ K) (dm : ∀ a b, D (a*b) = D a*b+a*D b)
    (dc : ∀ P, D (φ P) * φ (B F) = φ (delta F P))
    (hw : ∀ a b c d : ℕ, F ∣ Q F a b - Q F c d → a = c ∧ b = d)
    (hlive : ∀ j, ¬ F ∣ s.L j) (ω : ι → Place D)
    (detect : ∀ a : K, a ≠ 0 → (∀ i, (ω i).ord a = 0) → D a = 0)
    (L : ℤ) (hbound : ∀ i, LocalBound φ (ω i) L (degCost s.N d k))
    (hdeg : ∀ i, |(ω i).ord (φ (C X))| ≤ d ∧ |(ω i).ord (φ X)| ≤ d)
    (gap : ∀ i j, i ≠ j → 8*L*d < |(s.a i:ℤ)-s.a j| + |(s.b i:ℤ)-s.b j|) :
    Nonempty (Branch K F s d k) := by
  have hb : φ (B F) ≠ 0 := fun h => not_dvd_B hx hy hz hs ((hker _).mp h)
  have hnn := hb
  simp only [B, map_mul, ne_eq, mul_eq_zero, not_or] at hnn
  obtain ⟨i,j,hij⟩ := independent_places hnn.1.1 hnn.1.2 ω detect
    (independent_of_weights hker hb dm dc hw)
  exact ⟨⟨φ,D,dm,dc,(hker F).mpr dvd_rfl,hb,
    fun j h => hlive j ((hker _).mp h),ω i,ω j,L,hbound i,hbound j,
    (hdeg i).1,(hdeg i).2,(hdeg j).1,(hdeg j).2,hij,gap⟩⟩

end Dn.Curve
end
end

/-! Source module Dn.Weights -/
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

/-- A support triangle gives the injectivity used by the branch argument. -/
theorem weight_injective {F : R₂} {i j u v s t : ℕ}
    (h₀ : (F.coeff j).coeff i ≠ 0)
    (h₁ : (F.coeff v).coeff u ≠ 0)
    (h₂ : (F.coeff t).coeff s ≠ 0)
    (hne : ((u : ℤ)-i)*((t : ℤ)-j) - ((s : ℤ)-i)*((v : ℤ)-j) ≠ 0) :
    ∀ a b c d : ℕ, F ∣ Q F a b - Q F c d → a = c ∧ b = d := by
  intro a b c d hd
  have hf : F ≠ 0 := by intro h; simp [h] at h₀
  obtain ⟨k, hk⟩ := weight_line hf hd
  have e₀ := hk _ _ h₀
  have e₁ := hk _ _ h₁
  have e₂ := hk _ _ h₂
  have ex : (((u : ℤ)-i)*((t : ℤ)-j) - ((s : ℤ)-i)*((v : ℤ)-j)) * ((a : ℤ)-c) = 0 := by
    linear_combination ((u : ℤ)-i) * e₂ - ((s : ℤ)-i) * e₁ + ((s : ℤ)-u) * e₀
  have ey : (((u : ℤ)-i)*((t : ℤ)-j) - ((s : ℤ)-i)*((v : ℤ)-j)) * ((b : ℤ)-d) = 0 := by
    linear_combination ((v : ℤ)-j) * e₂ - ((t : ℤ)-j) * e₁ + ((t : ℤ)-v) * e₀
  have ha := (mul_eq_zero.mp ex).resolve_left hne
  have hb := (mul_eq_zero.mp ey).resolve_left hne
  omega

end Dn.Curve
end
end

/-! Source module Dn.Support -/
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
theorem no_weight_line {F : (ℤ[X])[X]} {u v : ℝ} (hf : F ≠ 0)
    (hu : 1 < |u|) (hv : 1 < |v|)
    (hB : (bheight F : ℝ) < min |u| |v|)
    (hz : (graphHom (C v) F).eval u = 0)
    (hz' : (graphHom (C v⁻¹) F).eval u = 0)
    {p q t : ℤ} (hne : p ≠ 0 ∨ q ≠ 0)
    (hw : ∀ i j : ℕ, (F.coeff j).coeff i ≠ 0 → p*j - q*i = t) : False := by
  have hne' := bsupport_nonempty_iff.mpr hf
  have hu' := abs_pos.mp (zero_lt_one.trans hu)
  have hv' := abs_pos.mp (zero_lt_one.trans hv)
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
    rw [abs_inv]
    exact dom_inv hu hv (min_le_left _ _) (min_le_right _ _) (by omega) (by omega) hdiff

theorem no_binomial {F : (ℤ[X])[X]} {u v : ℝ} (hf : F ≠ 0)
    (hu : 1 < |u|) (hv : 1 < |v|)
    (hB : (bheight F : ℝ) < min |u| |v|)
    (hz : (graphHom (C v) F).eval u = 0)
    (hz' : (graphHom (C v⁻¹) F).eval u = 0) :
    ∀ a b c d : ℕ, F ∣ Q F a b - Q F c d → a = c ∧ b = d := by
  intro a b c d hd
  obtain ⟨t,hw⟩ := weight_line hf hd
  by_contra h
  exact no_weight_line hf hu hv hB hz hz' (by omega) hw

end Dn.Curve

namespace Dn.Curve
open Polynomial Jet

/-- The outstanding part of the place construction. The pair of
independent rows is deduced below from the family, using conjugation. -/
structure Geometry (K : Type) [Field K] (F : (ℤ[X])[X]) (s : Columns) (d k : ℕ) where
  φ : (ℤ[X])[X] →+* K
  kernel : ∀ P, φ P = 0 ↔ F ∣ P
  D : K →+ K
  prod : ∀ a b, D (a*b) = D a*b + a*D b
  chain : ∀ P, D (φ P) * φ (B F) = φ (delta F P)
  ι : Type
  ω : ι → Place D
  detect : ∀ a : K, a ≠ 0 → (∀ i, (ω i).ord a = 0) → D a = 0
  L : ℤ
  bound : ∀ i, LocalBound φ (ω i) L (degCost s.N d k)
  degree : ∀ i, |(ω i).ord (φ (C X))| ≤ d ∧ |(ω i).ord (φ X)| ≤ d
  gap : ∀ i j, i ≠ j → 8*L*d < |(s.a i:ℤ)-s.a j| + |(s.b i:ℤ)-s.b j|

open Dn.First in
theorem Geometry.at_centers {K : Type} [Field K] {F : (ℤ[X])[X]} {s : Columns}
    {d k : ℕ} (g : Geometry K F s d k) (hf : F ≠ 0) (live : ∀ j, ¬ F ∣ s.L j)
    {n : ℤ} {q : Quad} (hv : Valid n q) (hn : n ≠ 0) (hc : n^4+|n| < q.c)
    {u v : ℝ} (eu : u = center n (q.a*q.c)) (ev : v = center n (q.b*q.c))
    (hu : 1 < |u|) (hw : 1 < |v|)
    (hB : (bheight F : ℝ) < min |u| |v|)
    (hz : (graphHom (C v) F).eval u = 0)
    (hs : (graphHom (C v) F.derivative).eval u ≠ 0) :
    Nonempty (Branch K F s d k) := by
  subst u v
  have inv := center_inv_right hv hn hc F hz
  have weights := no_binomial hf hu hw hB hz inv
  exact branch_exists (abs_pos.mp (zero_lt_one.trans hu)) (abs_pos.mp (zero_lt_one.trans hw))
    hz hs g.φ g.kernel g.D g.prod g.chain weights live g.ω g.detect g.L g.bound g.degree g.gap

end Dn.Curve
end
end

/-! Source module Dn.FunctionFieldDeriv -/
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

/-! Source module Dn.FunctionField -/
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
    simp only [dx_add,derivative_add,map_mul,map_add,map_sub]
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
  field_simp
  ring

set_option synthInstance.maxHeartbeats 500000 in
theorem function_field {F : R₂} (hp : Irreducible F)
    {x y : ℝ} (hz : (graphHom (C y) F).eval x=0)
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (φ : R₂ →+* K) (D : K →+ K),
      (∀ P, φ P=0 ↔ F ∣ P) ∧ (∀ a b, D (a*b)=D a*b+a*D b) ∧
      (∀ P, D (φ P)*φ (B F)=φ (delta F P)) := by
  let I := Ideal.span ({F} : Set R₂)
  letI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  let A := R₂ ⧸ I
  let K := FractionRing A
  let φ : R₂ →+* K := (algebraMap A K).comp (Ideal.Quotient.mk I)
  have hker (P : R₂) : φ P=0 ↔ F ∣ P := by
    rw [show φ P=algebraMap A K (Ideal.Quotient.mk I P) by rfl,
      IsFractionRing.to_map_eq_zero_iff,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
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
  have hfrac (z : K) : ∃ p q : R₂, φ q ≠ 0 ∧ φ p=z*φ q := by
    obtain ⟨p,q,hq,hpq⟩ := IsFractionRing.div_surjective (A:=A) z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective q
    have hq' : φ q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R:=A) (K:=K) hq
    exact ⟨p,q,hq',(div_eq_iff hq').mp hpq⟩
  obtain ⟨D,hprod,hchain⟩ := coordinate_derivative F φ hker hfy hfrac
  exact ⟨K,inferInstance,hchar,φ,D,hker,hprod,hchain⟩

theorem function_field_nonzero {F : R₂} {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : (graphHom (C y) F).eval x=0) (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    {K : Type*} [Field K] {φ : R₂ →+* K} (hker : ∀ P, φ P=0 ↔ F ∣ P) :
    φ (B F) ≠ 0 := fun h => not_dvd_B hx hy hz hs ((hker _).mp h)

end Dn.Curve
end
end

/-! Source module Dn.ConstantPowers -/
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

/-! Source module Dn.CurveDim -/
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
  rw [coeff_smul,coeff_C_mul,Polynomial.smul_eq_C_mul]

private lemma box_free (L : Type) [Field L] (m : ℕ) :
    LinearIndependent L (boxMono L m) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf u
  obtain ⟨i,j⟩ := u
  rw [Fintype.sum_prod_type] at hf
  have hh := congrArg (fun Q : L[X][X] => (Q.coeff j.val).coeff i.val) hf
  simp only [finset_sum_coeff,coeff_smul,boxMono,coeff_C_mul_X_pow,←Fin.ext_iff,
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
  haveI : Module.Finite L B := Module.Finite.span_of_finite L (Set.finite_range _)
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

/-! Source module Dn.PowerDegree -/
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

/-! Source module Dn.GapRatio -/
section
/-! Reduction from two separated characters to the degree of a power. -/
noncomputable section
namespace Dn.Curve
open Polynomial Jet
local notation "R₂" => (ℤ[X])[X]

variable {K : Type} [Field K]

def spread (d h : ℕ) : ℕ := 2 * ((8*(d+1))*(8*(d+1))*(h+1))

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

/-! Source module Dn.GapDegree -/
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

/-! Source module Dn.Direct -/
section
/-! Direct Wronskian nondivisibility on a component at the Pell point. -/
noncomputable section
namespace Dn.Curve
open Matrix Polynomial Jet First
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
    {n : ℤ} {q : Quad} (hv : Valid n q) (hn : n ≠ 0) (hc : n^4+|n| < q.c)
    {u v : ℝ} (eu : u = center n (q.a*q.c)) (ev : v = center n (q.b*q.c))
    (hu : 1 < |u|) (hw : 1 < |v|)
    (hB : (bheight F : ℝ) < min |u| |v|)
    (hz : (graphHom (C v) F).eval u = 0)
    (hs' : (graphHom (C v) F.derivative).eval u ≠ 0) : ¬ F ∣ s.det F := by
  subst u v
  have inv := center_inv_right hv hn hc F hz
  have weights := no_binomial hp.ne_zero hu hw hB hz inv
  obtain ⟨K,inst,ch,φ,D,hker,dm,dc⟩ := function_field hp hz hs'
  have reg := function_field_nonzero (abs_pos.mp (zero_lt_one.trans hu))
    (abs_pos.mp (zero_lt_one.trans hw)) hz hs' hker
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

/-! Source module Dn.FactorSelectOrder -/
section
/-! Distributing a prescribed order of vanishing over factors.
After translation, substitute Y = X Z. Divisibility by a power of the
prime X then detects the total order, over the whole polynomial ring in Z. -/
noncomputable section
namespace Dn.FactorSelect
open Polynomial Sylvester
local notation "R₂" => (ℤ[X])[X]

private theorem coeff_ray (P : (ℝ[X])[X]) (j : ℕ) :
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

theorem hasOrder_ray {P : (ℝ[X])[X]} {r : ℕ} :
    HasOrder X r P ↔ (C X)^r ∣ P.comp (C X * X) := by
  rw [← C_pow, C_dvd_iff_dvd_coeff]
  unfold HasOrder
  apply forall_congr'
  intro j
  rw [coeff_ray]
  by_cases hj : j ≤ r
  · have eq : (X:ℝ[X]) ^ r = X^(r-j) * X^j := by rw [← pow_add, Nat.sub_add_cancel hj]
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

theorem vanishes_mul {P Q : R₂} {x y : ℝ} {r : ℕ}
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
    · simp [h, Ne.symm h]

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

theorem degreeCost_pos {P : R₂} {x y : ℝ} {r : ℕ}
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

/-! Source module Dn.MahlerCircle -/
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
  · rw [←Complex.exp_nat_mul,mul_div_cancel₀ _ hn']
    exact Complex.exp_two_pi_mul_I
  · intro j hj hj' h
    rw [←Complex.exp_nat_mul,Complex.exp_eq_one_iff] at h
    obtain ⟨k,hk⟩ := h
    change (j:ℂ) * (z/n)=k*z at hk
    have he : (j:ℂ)=(k:ℂ)*n := by
      apply mul_right_cancel₀ hz
      rw [←mul_div_assoc,div_eq_iff hn'] at hk
      rw [hk]
      ring
    have he' : (j:ℤ)=k*n := by exact_mod_cast he
    have hd : (n:ℤ) ∣ j := ⟨k,by rw [mul_comm];exact he'⟩
    exact (show (j:ℤ) < n by exact_mod_cast hj').not_le
      (Int.le_of_dvd (by exact_mod_cast hj) hd)

private theorem mean {w : ℂ} {n : ℕ} (hw : w^n=1)
    (hw' : ∀ j : ℕ, 0<j → j<n → w^j≠1) (p : ℂ[X]) (hp : p.natDegree<n) :
    ∑ i ∈ range n, p.eval (w^i) = n * p.eval 0 := by
  conv_lhs => arg 2; ext i; rw [as_sum_range_C_mul_X_pow p,eval_finset_sum]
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

/-! Source module Dn.Mahler -/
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
  conv_lhs => rw [as_sum_range_C_mul_X_pow p,eval_finset_sum]
  exact (norm_sum_le _ _).trans (by simp [norm_mul,norm_pow,hx])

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
    exact (l1_add _ _).trans (add_le_add_left ih _)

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
  exact add_le_add_right (l1_mul (X-C a) g) _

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
  have hh := Finset.prod_le_prod (s:=s)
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

/-! Source module Dn.MahlerBi -/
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
  rw [Int.cast_natAbs,Int.cast_abs]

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
    apply prod_le_prod (fun _ _ => norm_nonneg _)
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
  have hh := prod_le_prod (s:=s) (fun i _ => Nat.cast_nonneg (α:=ℝ) (bheight (P i)))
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

/-! Source module Dn.FactorSelect -/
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
theorem decomposition {P : R₂} {x y : ℝ} {r : ℕ} (hp : P ≠ 0) (hu : ¬IsUnit P)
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

theorem factor_list {P : R₂} {x y : ℝ} {r d h : ℕ}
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

theorem allowance_le {P : R₂} {x y : ℝ} {r : ℕ} (hp : P ≠ 0)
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

private theorem active_budget (L : List (R₂ × ℕ)) {x y : ℝ} (B : ℕ)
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

theorem factors_of_product_bound {P : R₂} {x y : ℝ} {r d h B D k : ℕ}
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
    exact (prod_le_prod' (fun i _ =>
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
theorem factors {P : R₂} {x y : ℝ} {r d h B D A d₀ : ℕ}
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

/-- Selection directly from the determinant bounds. -/
theorem factors_of_bound {P : R₂} {x y : ℝ} {r d h B D k : ℕ}
    (hp : P ≠ 0) (hb : Jet.Bound P d h) (ho : Vanishes P x y r)
    (hB : 2 ≤ B) (hh : h ≤ B^k) (hlim : 11*d + k < D*r) :
    Nonempty (Factors x y D B) := by
  apply factors_of_product_bound (k := 7*d+k) hp hb ho hB (by omega)
  intro m f hpr heq hdeg
  rw [pow_add]
  exact (product_bound hb f hpr heq hdeg).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left hB _) hh)

theorem factors_of_order {P : R₂} {x y : ℝ} {r d h B D d₀ : ℕ}
    (hp : P ≠ 0) (hb : Jet.Bound P d h) (ho : Vanishes P x y r) (hr : 0 < r)
    (hB : 2 ≤ B) (hd : d ≤ d₀*r) (hh : h ≤ B^(d₀*r)) (hD : 12*d₀ < D) :
    Nonempty (Factors x y D B) :=
  factors (A := 7) hp hb ho hr hB hd hh hD (product_bound hb)

end Dn.FactorSelect
end
end

/-! Source module Dn.DivisorBound -/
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
  simp only [Fin.prod_univ_two,Fin.sum_univ_two,if_true,Fin.zero_eq_mk,Fin.one_eq_mk,
    Fin.mk.injEq,one_ne_zero,if_false] at hv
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

/-! Source module Dn.EulerBase -/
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

/-! Source module Dn.Change -/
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
    HasOrder X k (P*Q) := h.mul (order_zero Q)

theorem HasOrder.substitute (h : HasOrder X k P) (φ : (R[X])[X] →+* (R[X])[X])
    (hx : HasOrder X 1 (φ (C X))) (hy : HasOrder X 1 (φ X)) :
    HasOrder X k (φ P) := by
  rw [← sum_C_mul_X_pow_eq P,Polynomial.sum_def,map_sum]
  intro j
  rw [finset_sum_coeff]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨g,hg⟩ := h i
  rw [hg,C_mul,C_pow,map_mul,map_mul,map_pow,map_pow]
  exact (((hx.pow (k-i)).mul_right _).mul (hy.pow i)).weaken (by omega : k ≤ k-i+i) j

end Dn.Sylvester
end
end

/-! Source module Dn.EulerJet -/
section
/-! The two logarithmic derivatives at the actual center. -/
noncomputable section
namespace Dn.Euler
open Polynomial Jet Sylvester
local notation "R₂" => (ℤ[X])[X]
local notation "S₂" => (ℝ[X])[X]

def tr (x y : ℝ) : R₂ →+* S₂ :=
  (compRingHom (X+C (C y))).comp
    (mapRingHom ((compRingHom (X+C x)).comp (mapRingHom (Int.castRingHom ℝ))))

theorem tr_eq (x y : ℝ) (P : R₂) : tr x y P = translate (Int.castRingHom ℝ) x y P := rfl

def px (P : S₂) : S₂ := P.sum fun i a => monomial i a.derivative

theorem px_add (P Q : S₂) : px (P+Q) = px P + px Q := by
  unfold px
  apply sum_add_index <;> simp

theorem px_monomial (a : ℝ[X]) (n : ℕ) :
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

theorem px_C (a : ℝ[X]) : px (C a) = C a.derivative := by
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
    rw [px_monomial,coeff_monomial,coeff_monomial]
    split <;> simp

theorem px_order {P : S₂} {r : ℕ} (h : HasOrder X r P) :
    HasOrder X (r-1) (px P) := by
  intro i
  rw [px_coeff,show r-1-i=r-i-1 by omega]
  obtain ⟨Q,hq⟩ := h i
  rw [hq,derivative_mul,derivative_X_pow]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le _ _)) _)

theorem tr_x (x y : ℝ) : tr x y (C X) = C (X+C x) := by simp [tr]
theorem tr_y (x y : ℝ) : tr x y X = X+C (C y) := by simp [tr]

theorem tr_dx (x y : ℝ) (P : R₂) : tr x y (dx P) = px (tr x y P) := by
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

/-! Source module Dn.EulerRows -/
section
/-! Iterated logarithmic differentiation supplies all rows at the center. -/
noncomputable section
namespace Dn.Euler
open Polynomial Jet Sylvester Matrix
local notation "R₂" => (ℤ[X])[X]
local notation "S₂" => (ℝ[X])[X]
variable (H : ℕ) (x y : ℝ)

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

theorem op_const (e : ℝ) : op H x y (C (C e)) = 0 := by simp [op,px_C]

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

def weight (a b : ℕ) (e : ℝ) : S₂ := C (C e) * (C (X+C x))^a * (X+C (C y))^b

theorem op_weight (a b : ℕ) (e : ℝ) :
    op H x y (weight x y a b e) = ((a+H*b:ℕ):S₂)*weight x y a b e := by
  have hx : op H x y (C (X+C x)) = 1 * C (X+C x) := by simp [op,px_C,px_add]
  have hy : op H x y (X+C (C y)) = (H:S₂) * (X+C (C y)) := by simp [op,px_C,px_add,px_X]
  unfold weight
  rw [op_mul,op_mul,op_const,op_pow _ _ _ hx,op_pow _ _ _ hy,Nat.cast_add,Nat.cast_mul]
  ring

theorem op_step (a b : ℕ) (e : ℝ) (P : R₂) :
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

/-! Source module Dn.Euler -/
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
      coeff_mul_of_natDegree_le (h a) ((natDegree_prod_le S f).trans
        (Finset.sum_le_sum fun i _ => h i)), ih]

private theorem det_coeff {R : Type*} [CommRing R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R[X]) (d : Fin N → ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ d j) :
    M.det.coeff (∑ j, d j) = (Matrix.of fun i j => (M i j).coeff (d j)).det := by
  rw [Matrix.det_apply, Matrix.det_apply, finset_sum_coeff]
  refine sum_congr rfl fun σ _ => ?_
  rw [coeff_smul, prod_coeff (fun j => M (σ j) j) d (fun j => h (σ j) j)]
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
    rw [card_insert_of_not_mem hi] at hk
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

/-! Source module Dn.EulerDet -/
section
/-! A nonzero integer determinant having high total order at the point. -/
noncomputable section
namespace Dn.Euler
open Polynomial Jet Sylvester Matrix FactorSelect
local notation "R₂" => (ℤ[X])[X]
local notation "S₂" => (ℝ[X])[X]

theorem cancel_weight {r : ℕ} {P : S₂} {x y e : ℝ} {a b : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (he : e ≠ 0)
    (h : HasOrder X r (P * weight x y a b e)) : HasOrder X r P := by
  apply hasOrder_ray.mpr
  have hh := hasOrder_ray.mp h
  rw [mul_comp] at hh
  have hp : Prime (C (X : ℝ[X])) := prime_C_iff.mpr prime_X
  refine hp.pow_dvd_of_dvd_mul_right _ ?_ hh
  intro hd
  have hh' := ((evalRingHom (0 : ℝ)).comp (evalRingHom (0 : ℝ[X]))).map_dvd hd
  simp only [RingHom.coe_comp,Function.comp_apply,coe_evalRingHom,eval_C,eval_X,
    zero_dvd_iff,eval_comp,weight,eval_mul,eval_pow,eval_add,zero_mul,mul_zero,
    zero_add,add_zero] at hh'
  exact mul_ne_zero (mul_ne_zero he (pow_ne_zero _ hx)) (pow_ne_zero _ hy) hh'

theorem det_vanishes (s : Columns) (H : ℕ) {x y : ℝ} {q r : ℕ}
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
    rw [finset_sum_coeff]
    exact Finset.dvd_sum (fun z _ => ((hh z).mul_left _) i)
  rw [mulVec_mulVec,adjugate_mul,Matrix.smul_mulVec_assoc,Matrix.one_mulVec] at hd
  have ht : tr x y (matrix s H).det = M.det := RingHom.map_det _ _
  apply hasOrder_iff_coeff.mp
  rw [← tr_eq,ht]
  exact cancel_weight hx hy hj hd

end Dn.Euler
end
end

/-! Source module Dn.EulerSize -/
section
/-! Bidegrees and coefficient sums of the Euler determinant. -/
noncomputable section
namespace Dn.Euler
open Jet Polynomial
local notation "R₂" => (ℤ[X])[X]

def eulerCost (H A k N : ℕ) := (H+1)*(A+k+N)+1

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

/-! Source module Dn.Strip -/
section
/-! Removing a common component after it has been selected. A smooth
factor costs at most one unit of total order per copy, regardless of
the other factors of the coefficient polynomials. -/
noncomputable section
namespace Dn.Curve
open Polynomial Sylvester Jet FactorSelect Euler
local notation "R₂" => (ℤ[X])[X]
local notation "S₂" => (ℝ[X])[X]

theorem remove_one {F : R₂} {x y : ℝ} {P : S₂} {r : ℕ}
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
  have hp : Prime (C (X : ℝ[X])) := prime_C_iff.mpr prime_X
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

theorem remove_power {F : R₂} {x y : ℝ} {P : S₂} {r t : ℕ}
    (hs : (graphHom (C y) F.derivative).eval x ≠ 0)
    (ho : HasOrder X (r+t) (tr x y F^t * P)) : HasOrder X r P := by
  induction t with
  | zero => simpa using ho
  | succ t ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc] at ho
    exact ih (remove_one hs ho)

theorem remove_common (s : Columns) {F : R₂} {x y : ℝ} {q r k : ℕ}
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

/-! Source module Dn.Partition -/
section
/-! Discarding selected columns while retaining the indexing and coefficients
of every surviving column. -/
noncomputable section
namespace Dn.Columns
open Polynomial Jet Sylvester
local notation "R₂" => (ℤ[X])[X]

/-- Partition according to a predicate on the complete column data.
The predicate is true on the discarded columns. -/
theorem partition_by (s : Columns) (p : R₂ → ℕ → ℕ → ℝ → Prop)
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

/-! Source module Dn.DirectMultiplicity -/
section
/-! Quantitative multiplicity at the Pell point. The small curve,
its function field, and the restriction to active columns are constructed
here. The coefficient polynomials need not be relatively prime. -/
noncomputable section
namespace Dn.Curve
open Polynomial Sylvester Jet First FactorSelect
local notation "R₂" => (ℤ[X])[X]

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
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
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
    {x y : ℝ} {F : R₂} (hp : F ≠ 0)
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

/-! Source module Dn.EulerBudget -/
section
/-! Uniform numerical parameters for the two determinants. The parameter
L is fixed before the exponential base B. The B-dependent part of the
second derivative cost is then absorbed using the lower bound on k. -/
namespace Dn.Euler
open Jet Curve

private def Fits (f : ℕ → ℕ) := ∃ B : ℕ, 2 ≤ B ∧ ∀ k : ℕ, 0 < k → f k ≤ B^k

namespace Fits

private theorem fixed (c : ℕ) : Fits (fun _ => c) :=
  ⟨c+2, by omega, fun _ hk =>
    le_trans (by omega : c ≤ c+2) (Nat.le_self_pow hk.ne' _)⟩

private theorem ident : Fits (fun k => k) :=
  ⟨2, le_rfl, fun _ _ => Nat.lt_two_pow_self.le⟩

private theorem exp (c a : ℕ) : Fits (fun k => c^(a*k)) :=
  ⟨c^a+2, by omega, fun k _ => by dsimp; rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) k⟩

variable {f g : ℕ → ℕ}

private theorem add (hf : Fits f) (hg : Fits g) : Fits (fun k => f k + g k) := by
  obtain ⟨a,ha,fa⟩ := hf
  obtain ⟨b,hb,gb⟩ := hg
  refine ⟨2*max a b,by omega,fun k hk => ?_⟩
  have h₁ := (fa k hk).trans (Nat.pow_le_pow_left (le_max_left a b) _)
  have h₂ := (gb k hk).trans (Nat.pow_le_pow_left (le_max_right a b) _)
  rw [mul_pow]
  exact (by omega : f k + g k ≤ 2*(max a b)^k).trans
    (Nat.mul_le_mul_right _ (Nat.le_self_pow hk.ne' _))

private theorem mul (hf : Fits f) (hg : Fits g) : Fits (fun k => f k * g k) := by
  obtain ⟨a,ha,fa⟩ := hf
  obtain ⟨b,hb,gb⟩ := hg
  refine ⟨a*b,le_trans ha (Nat.le_mul_of_pos_right _ (by omega)),fun k hk => ?_⟩
  rw [mul_pow]
  exact Nat.mul_le_mul (fa k hk) (gb k hk)

private theorem power (hf : Fits f) (n : ℕ) : Fits (fun k => (f k)^n) := by
  obtain ⟨a,ha,fa⟩ := hf
  refine ⟨a^n+2,by omega,fun k hk => ?_⟩
  apply (Nat.pow_le_pow_left (fa k hk) n).trans
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (by omega) _

end Fits

private def commonCost (N D k A : ℕ) :=
  eulerCost (A+k+1) A k N + cost N D 1 k A

private theorem common_fit (N D C L : ℕ) :
    Fits (fun k => N * (commonCost N D k (C*L*k) ^ N *
        (2^(8*k) * (C+2)^(C*L*k+C*k)))) := by
  simp only [commonCost, eulerCost, cost, ← Nat.add_mul]
  repeat' first
    | exact Fits.fixed _
    | exact Fits.exp _ _
    | exact Fits.ident
    | apply Fits.add
    | apply Fits.mul
    | apply Fits.power

private theorem shared_bound {N D k A m l l' B : ℕ} (hm : m ≤ N)
    (hl : l ≤ l') (hB : 0 < B)
    (h : N * (commonCost N D k A ^ N * l') ≤ B^k) :
    m * (eulerCost (A+k+1) A k m ^ m * l) ≤ B^k ∧
    m * (cost m D (B^D) k A ^ m * l') ≤ B^(2*D*m)*B^k := by
  have h₀ : 0 < commonCost N D k A := by unfold commonCost cost; omega
  have he : eulerCost (A+k+1) A k m ≤ commonCost N D k A := by
    apply le_add_right
    unfold eulerCost
    gcongr
  have hc : cost m D (B^D) k A ≤ B^(2*D)*commonCost N D k A := by
    have hu : 1 ≤ B^(2*D) := Nat.one_le_pow _ _ hB
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    apply le_trans (b := B^(2*D)*cost m D 1 k A)
    · unfold cost
      rw [mul_add (B^_) (_*_) 1, mul_one, mul_one,
        mul_pow, show (B^D)^2 = B^(2*D) by rw [← pow_mul, mul_comm]]
      rw [mul_comm (D^2),mul_assoc]
      exact Nat.add_le_add_left hu _
    · unfold cost
      gcongr
  have hpow := Nat.pow_le_pow_right h₀ hm
  constructor
  · exact (Nat.mul_le_mul hm (Nat.mul_le_mul
      ((Nat.pow_le_pow_left he _).trans hpow) hl)).trans h
  · have hh := Nat.pow_le_pow_left hc m
    rw [mul_pow,← pow_mul] at hh
    calc
      _ ≤ N * (B^(2*D*m)*commonCost N D k A ^ N * l') :=
        Nat.mul_le_mul hm (Nat.mul_le_mul_right _
          (hh.trans (Nat.mul_le_mul_left _ hpow)))
      _ = B^(2*D*m)*(N * (commonCost N D k A ^ N * l')) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h

private theorem expense_lt {m D B k l A : ℕ} (hm : m < D) (hB : 2 ≤ B) (hk : 0 < k)
    (hdeg : m*(k+m*(2*D+4)) ≤ 2*m*k) (hconst : 2*D*m ≤ k)
    (h : m*(cost m D (B^D) k A ^ m * l) ≤ B^(2*D*m)*B^k) :
    expense m D (B^D) k l A < (B^(32*D^2))^k := by
  have hp : 0 < B := by omega
  have h₁ : m*(cost m D (B^D) k A ^ m * l) ≤ B^(2*k) := by
    apply h.trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp (by omega)
  unfold expense
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (pow_pos hp D) hdeg)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left h₁ m) D))
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_mul]
  apply Nat.pow_lt_pow_right (by omega)
  calc
    _ = 4*D*m*k := by ring
    _ < 4*D*D*k := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hm
      (by have : 0 < D := by omega
          positivity)) hk
    _ ≤ 32*D^2*k := by rw [mul_assoc 4, sq]; gcongr; decide

private def lower (N D : ℕ) :=
  2*((8*(D+1))*(8*(D+1))*(2*N+1)) + N*(2*D+4) + 3

private theorem degrees {N D m k : ℕ} (hm : m ≤ N) (hk : lower N D ≤ k) :
    spread D (degCost m D k) ≤ lower N D*k ∧
    m*(k+m*(2*D+4)) ≤ 2*m*k ∧ 2*D*m ≤ k := by
  have h₀ : 0 < k := by unfold lower at hk; omega
  have h₁ : m*(2*D+4) ≤ k :=
    (Nat.mul_le_mul_right _ hm).trans (by unfold lower at hk; omega)
  have h₂ : m*(k+m*(2*D+4)) ≤ 2*m*k := by
    rw [mul_comm 2 m, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_,h₂,?_⟩
  · have hh : degCost m D k + 1 ≤ (2*N+1)*k := by
      unfold degCost
      have := h₂.trans (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hm))
      rw [add_mul,one_mul]
      omega
    unfold spread
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)).trans
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by rw [mul_assoc]; unfold lower; omega)
  · rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans h₁

theorem budget_scaled (N C : ℕ) :
    ∃ L B D : ℕ, 2 < L ∧ 2 ≤ B ∧ 16*(N+1) < D ∧
    ∀ W k A l : ℕ, 1 ≤ W → L ≤ k → A ≤ C*L*k → 1 ≤ l → l ≤ (C+2)^(C*L*k+C*k)*W^k →
    ∀ m : ℕ, m ≤ N → spread D (degCost m D k) ≤ L*k ∧
    (m*(eulerCost (A+k+1) A k m ^ m * l))^m ≤ (B*W)^((N+1)*k) ∧
    expense m D ((B*W)^D) k (2^(8*k)*l) A < ((B*W)^(32*D^2))^k := by
  let D := 20*(N+1)
  let L := lower N D
  have hL : 2 < L := by unfold L lower; omega
  obtain ⟨B,hB,hfit⟩ := common_fit N D C L
  refine ⟨L,B,D,hL,hB,by unfold D; omega,?_⟩
  intro W k A l hW hk hA _hl₀ hl m hm
  have hk₀ : 0 < k := by omega
  have hBW := hB.trans (Nat.le_mul_of_pos_right B hW)
  obtain ⟨hspread,hdeg,hconst⟩ := degrees hm hk
  have hc : N * (commonCost N D k A ^ N * (2^(8*k) * l)) ≤ (B*W)^k := by
    rw [mul_pow]
    apply le_trans _ (Nat.mul_le_mul_right _ (hfit k hk₀))
    dsimp only
    rw [mul_assoc, mul_assoc (commonCost _ _ _ _ ^ N), mul_assoc (2^(8*k))]
    unfold commonCost eulerCost cost
    gcongr
  have hl' : l ≤ 2^(8*k) * l := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨he,hc'⟩ := shared_bound hm hl' (by omega) hc
  refine ⟨hspread,?_,expense_lt (by unfold D; omega) hBW hk₀ hdeg hconst hc'⟩
  apply (Nat.pow_le_pow_left he m).trans
  rw [← pow_mul, mul_comm k]
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem budget (N C : ℕ) :
    ∃ L B D : ℕ, 0 < L ∧ 2 ≤ B ∧ 16*(N+1) < D ∧
    ∀ k A l : ℕ, L ≤ k → A ≤ C*L*k → 1 ≤ l → l ≤ (C+2)^(C*L*k+C*k) →
    ∀ m : ℕ, m ≤ N → spread D (degCost m D k) ≤ L*k ∧
    (m*(eulerCost (A+k+1) A k m ^ m * l))^m ≤ B^((N+1)*k) ∧
    expense m D (B^D) k (2^(8*k)*l) A < (B^(32*D^2))^k := by
  obtain ⟨L,B,D,hL,hB,hD,h⟩ := budget_scaled N C
  refine ⟨L,B,D,by omega,hB,hD,?_⟩
  intro k A l hk hA h₁ hl m hm
  simpa only [mul_one] using h 1 k A l le_rfl hk hA h₁ (by simpa using hl) m hm

/-- Absorb an independent polynomial factor c^q in the coefficient bound,
while keeping the height comparison strictly below c. -/
theorem base_scale (B D q : ℕ) :
    ∃ K : ℕ, ∀ c k : ℕ, K ≤ c → K ≤ k →
      ∃ W : ℕ, 1 ≤ W ∧ c^q ≤ W^k ∧ ((B*W)^(32*D^2)+1)^2 < c := by
  let M := 32*D^2
  let R := 6*M+3
  let b := B+2
  have hb : 1 < b := by unfold b; omega
  have hR : 0 < R := by unfold R; omega
  have hbase : 1 < b^R := hb.trans_le (Nat.le_self_pow hR.ne' _)
  refine ⟨b^R + R*q,?_⟩
  intro c k hc hk
  obtain ⟨t,ht,ht'⟩ := exists_nat_pow_near (show 1 ≤ c by omega) hbase
  have ht₀ : 1 ≤ t := by
    by_contra ht₀
    rw [show t = 0 by omega, zero_add, pow_one] at ht'
    omega
  let W := b^(t+1)
  have hW : 1 ≤ W := Nat.one_le_pow _ _ (by omega)
  refine ⟨W,hW,?_,?_⟩
  · have hh : c ≤ W^R := by
      unfold W
      rw [← pow_mul,mul_comm,pow_mul]
      exact ht'.le
    apply (Nat.pow_le_pow_left hh q).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hW (by omega)
  · have hu : B*W ≤ b^(t+2) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (show B ≤ b by unfold b; omega)
    have h₁ : (B*W)^M + 1 ≤ b^((t+2)*M+1) := by
      rw [pow_succ b,pow_mul b]
      have h₂ := Nat.pow_le_pow_left hu M
      have h₃ : 1 ≤ (b^(t+2))^M := Nat.one_le_pow _ _ (by positivity)
      apply le_trans _ (Nat.mul_le_mul_left _ (show 2 ≤ b by omega))
      omega
    apply lt_of_le_of_lt (Nat.pow_le_pow_left h₁ 2)
    apply lt_of_lt_of_le _ ht
    rw [← pow_mul, ← pow_mul]
    apply Nat.pow_lt_pow_right hb
    have hh := Nat.mul_le_mul_right M (show t+2 ≤ 3*t by omega)
    unfold R
    rw [add_mul _ _ t,mul_assoc 6,mul_comm M t]
    rw [mul_assoc 3] at hh
    omega

end Dn.Euler
end

/-! Source module Dn.DirectScales -/
section
/-! Selection of the finite parameters from a single escaping sequence.
The coefficient height includes both the Taylor matrix and its integer
multipliers. The latter are absorbed into the variable exponential base. -/
namespace Dn.Box
open First Filter

def height (N c Q A k : ℕ) := N*(k+1)^4*c^(100*Q)*2^(A+2*k)

private theorem height_bound {N c Q A k C L W : ℕ} (hN : N ≤ k) (hC : 7 ≤ C)
    (hA : A ≤ C*L*k) (hW : c^(100*Q) ≤ W^k) :
    height N c Q A k ≤ (C+2)^(C*L*k+C*k)*W^k := by
  have hn : k+1 ≤ 2^k := Nat.lt_two_pow_self
  unfold height
  calc
    _ ≤ 2^k*(2^k)^4*W^k*2^(A+2*k) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul (hN.trans (by omega)) (Nat.pow_le_pow_left hn 4)) hW)
    _ = 2^(k+k*4+(A+2*k))*W^k := by
      rw [mul_right_comm _ (W^k),← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      apply (Nat.pow_le_pow_left (by omega : 2 ≤ C+2) _).trans
      have := Nat.mul_le_mul_right k hC
      exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem small_nat {N c Q A k J n : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hN : N ≤ k) (hQ : 100*Q ≤ k) (hc : 16 ≤ c) (hA : A ≤ J*k)
    (hnc : n^(2*(J+1)) ≤ c) (h₂ : 2^(J+2) ≤ c) :
    10 * (n^(2*(A+k)) * (N * (height N c Q A k * (c^(32*Q)*c^(18*k)*2^(A+2*k))))) <
      c^(40*k) := by
  have hcp : 0 < c := by omega
  have he : k+1 ≤ c^k := (Nat.lt_two_pow_self (n:=k)).trans_le
    (Nat.pow_le_pow_left (by omega) k)
  have he' : N ≤ c^k := by omega
  have ht : 10 ≤ c^k := le_trans (by omega : 10 ≤ c) (Nat.le_self_pow hk.ne' _)
  have hnc' : n^(2*(A+k)) ≤ c^k := by
    apply le_trans _ (Nat.pow_le_pow_left hnc k)
    rw [← pow_mul, mul_assoc 2, add_mul, one_mul]
    exact Nat.pow_le_pow_right hn (by omega)
  have h₂' : 2^(A+2*k) ≤ c^k := by
    apply le_trans _ (Nat.pow_le_pow_left h₂ k)
    rw [← pow_mul, add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : height N c Q A k ≤ c^(7*k) := by
    unfold height
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul he'
      (Nat.pow_le_pow_left he 4)) (Nat.pow_le_pow_right hcp hQ)) h₂').trans
    rw [← pow_mul,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right hcp (by omega)
  have hq : c^(32*Q) ≤ c^k := Nat.pow_le_pow_right hcp (by omega)
  apply lt_of_le_of_lt (Nat.mul_le_mul ht (Nat.mul_le_mul hnc' (Nat.mul_le_mul he'
    (Nat.mul_le_mul hl (Nat.mul_le_mul (Nat.mul_le_mul_right _ hq) h₂')))))
  simp only [← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

private theorem small_real {N Q A k J : ℕ} {n c : ℤ} (hn : n ≠ 0) (hk : 0 < k)
    (hN : N ≤ k) (hQ : 100*Q ≤ k) (hc : 16 ≤ c) (hA : A ≤ J*k)
    (hnc : n.natAbs^(2*(J+1)) ≤ c.toNat) (h₂ : 2^(J+2) ≤ c.toNat) :
    |(n:ℝ)|^(2*(A+k)) * ((N:ℝ) * (height N c.toNat Q A k *
      ((c:ℝ)^(32*Q)*(c:ℝ)^(18*k)*2^(A+2*k)))) / (c:ℝ)^(40*k) < 1/10 := by
  have hc' : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hh := small_nat (Int.natAbs_pos.mpr hn) hk hN hQ (by omega) hA hnc h₂
  have hh' := Nat.cast_lt (α := ℝ) |>.mpr hh
  have he : (c.toNat : ℝ) = c := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ c))
  push_cast at hh'
  rw [Int.cast_natAbs, Int.cast_abs, he] at hh'
  rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm _ (10:ℝ)]
  exact hh'

private theorem scales_large {n : ℤ} (hn : n ≠ 0) {s : ℕ → Quad} (he : Escape n s)
    {L : ℕ} (hL : 0 < L) (T U : ℕ) :
    ∃ m i j k, Scales n (s m) 1 L i j k ∧ T ≤ k ∧ U ≤ (s m).c.toNat ∧
      n^4+|n| < (s m).c ∧ 16 ≤ (s m).c ∧ |n|^2 ≤ (s m).c := by
  let M := 6*(480*L*T+1)
  have eventual : ∀ᶠ m in atTop, ∃ i j k, Scales n (s m) 1 L i j k ∧
      T ≤ k ∧ U ≤ (s m).c.toNat ∧ n^4+|n| < (s m).c ∧
      16 ≤ (s m).c ∧ |n|^2 ≤ (s m).c := by
    filter_upwards [scales_exist hn he 1 L hL,
      he.c_top.eventually (eventually_ge_atTop (U:ℤ)),
      he.c_top.eventually (eventually_gt_atTop (n^4+|n|)),
      he.c_top.eventually (eventually_ge_atTop (16:ℤ)),
      he.c_top.eventually (eventually_ge_atTop (|n|^2)),
      he.ratio_top.eventually (eventually_gt_atTop (M:ℝ))] with m h hu h₁ hc h₂ hd
    obtain ⟨i,j,k,h⟩ := h
    refine ⟨i,j,k,h,?_,(Int.le_toNat (by omega)).mpr hu,h₁,hc,h₂⟩
    have hh := (ratio_lt_iff (he.valid m) M).mp hd
    have hm := (pow_le_pow_iff_right₀ (by omega : 1 < (s m).c)).mp (hh.trans h.left.hi).le
    unfold M at hm
    have ht : 480*L*T ≤ 480*L*(k/10) := le_trans (by omega) h.span
    have := Nat.le_of_mul_le_mul_left ht (by positivity)
    omega
  exact eventual.exists

private theorem center_large {n : ℤ} {p : Quad} (hn : n ≠ 0) (hv : Valid n p)
    (hc : 16 ≤ p.c) (hnc : |n|^2 ≤ p.c) {B D : ℕ}
    (h : (B^(32*D^2)+1)^2 < p.c.toNat) :
    (B:ℝ)^(32*D^2) < min |center n (p.a*p.c)| |center n (p.b*p.c)| - 1 := by
  have ha := hv.pos
  have hb := hv.ab
  have hbc := hv.bc
  have hu : ((B:ℝ)^(32*D^2)+1)^2 < (p.c:ℝ) := by
    have h' : (↑((B^(32*D^2)+1)^2 : ℕ) : ℤ) < p.c := by omega
    exact_mod_cast h'
  rw [lt_sub_iff_add_lt]
  exact lt_min
    ((sq_lt_sq₀ (by positivity) (abs_nonneg _)).mp (hu.trans_le
      (center_bounds (R:=p.a*p.c) hn hc hnc (by nlinarith) (by nlinarith)).1))
    ((sq_lt_sq₀ (by positivity) (abs_nonneg _)).mp (hu.trans_le
      (center_bounds (R:=p.b*p.c) hn hc hnc (by nlinarith) (by nlinarith)).1))

theorem parameters {n : ℤ} (hn : n ≠ 0) {s : ℕ → Quad} (he : Escape n s)
    (Q N : ℕ) (hN : 0 < N) :
    ∃ m i j k L B D : ℕ,
    let p := s m
    let A := 2*(i+j)*Q
    let l := height N p.c.toNat Q A k
    Near p.c p.d (center n (p.a*p.c)) i ∧ Near p.c p.d (center n (p.b*p.c)) j ∧
    n^4+|n| < p.c ∧ 16 ≤ p.c ∧ |n|^2 ≤ p.c ∧ L*k < min i j ∧
    Curve.Budget N k A l L B D ∧
    (B:ℝ)^(32*D^2) < min |center n (p.a*p.c)| |center n (p.b*p.c)| - 1 ∧
    |(n:ℝ)|^(2*(A+k)) * ((N:ℝ) * (l * ((p.c:ℝ)^(32*Q)*(p.c:ℝ)^(18*k)*2^(A+2*k)))) /
      (p.c:ℝ)^(40*k) < 1/10 := by
  let C := 960*Q+7
  obtain ⟨L,B,D,hL,hB,hD,hfit⟩ := Euler.budget_scaled N C
  obtain ⟨K,hscale⟩ := Euler.base_scale B D (100*Q)
  let T := K+L+N*N+N+100*Q
  let U := K+n.natAbs^(2*(C*L+1))+2^(C*L+2)
  obtain ⟨m,i,j,k,h,hT,hU,h₁,hc,h₂⟩ := scales_large hn he (by omega : 0 < L) T U
  unfold T at hT
  unfold U at hU
  have hK : K ≤ (s m).c.toNat := ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hU
  have hnc : n.natAbs^(2*(C*L+1)) ≤ (s m).c.toNat :=
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans hU
  have hpow : 2^(C*L+2) ≤ (s m).c.toNat := (Nat.le_add_left _ _).trans hU
  obtain ⟨W,hW,hw,hc'⟩ := hscale (s m).c.toNat k hK (by omega)
  let A := 2*(i+j)*Q
  let l := height N (s m).c.toNat Q A k
  have hA : A ≤ C*L*k := by
    calc
      _ ≤ 2*(480*L*k)*Q := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (h.span.trans (Nat.mul_le_mul_left _ (by omega))))
      _ = 960*Q*L*k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold C; omega))
  have hl : 1 ≤ l := by
    have hc₀ : 0 < (s m).c.toNat := by omega
    change 0 < height _ _ _ _ _
    unfold height
    positivity
  have hh := hfit W k A l hW (by omega) hA hl
    (height_bound (by omega) (by unfold C; omega) hA hw)
  have hbudget : Curve.Budget N k A l L (B*W) D :=
    ⟨hB.trans (Nat.le_mul_of_pos_right _ hW), hD, by omega, by omega, hl, hL,
      fun r hr => (hh r hr).1, fun r hr => (hh r hr).2.1, fun r hr => (hh r hr).2.2⟩
  refine ⟨m,i,j,k,L,B*W,D,h.left,h.right,h₁,hc,h₂,h.gap,hbudget,
    center_large hn (he.valid m) hc h₂ hc',?_⟩
  exact small_real hn (by omega) (by omega) (by omega) hc hA hnc hpow

end Dn.Box
end

/-! Source module Dn.DirectionScales -/
section
/-! Eventual scale selection with fixed curve degree. For each requested
exponent R we increase the threshold on the original sequence so that
the variable height base B additionally satisfies B^R ≤ c. -/
namespace Dn.Box
open First Filter

private theorem scales_eventually {n : ℤ} (hn : n ≠ 0) {s : ℕ → Quad} (he : Escape n s)
    {L : ℕ} (hL : 0 < L) (T U : ℕ) :
    ∀ᶠ m in atTop, ∃ i j k, Scales n (s m) 1 L i j k ∧ T ≤ k ∧ U ≤ (s m).c.toNat ∧
      n^4+|n| < (s m).c ∧ 16 ≤ (s m).c ∧ |n|^2 ≤ (s m).c := by
  let M := 6*(480*L*T+1)
  filter_upwards [scales_exist hn he 1 L hL,
    he.c_top.eventually (eventually_ge_atTop (U:ℤ)),
    he.c_top.eventually (eventually_gt_atTop (n^4+|n|)),
    he.c_top.eventually (eventually_ge_atTop (16:ℤ)),
    he.c_top.eventually (eventually_ge_atTop (|n|^2)),
    he.ratio_top.eventually (eventually_gt_atTop (M:ℝ))] with m h hu h₁ hc h₂ hd
  obtain ⟨i,j,k,h⟩ := h
  refine ⟨i,j,k,h,?_,(Int.le_toNat (by omega)).mpr hu,h₁,hc,h₂⟩
  have hh := (ratio_lt_iff (he.valid m) M).mp hd
  have hm := (pow_le_pow_iff_right₀ (by omega : 1 < (s m).c)).mp (hh.trans h.left.hi).le
  unfold M at hm
  have ht : 480*L*T ≤ 480*L*(k/10) := le_trans (by omega) h.span
  have := Nat.le_of_mul_le_mul_left ht (by positivity)
  omega

theorem direction_scales {n : ℤ} (hn : n ≠ 0) {s : ℕ → Quad} (he : Escape n s)
    (Q N : ℕ) (hN : 0 < N) :
    ∃ D : ℕ, ∀ R : ℕ, ∀ᶠ m in atTop, ∃ i j k L B : ℕ,
    let p := s m
    let A := 2*(i+j)*Q
    let l := height N p.c.toNat Q A k
    Near p.c p.d (center n (p.a*p.c)) i ∧ Near p.c p.d (center n (p.b*p.c)) j ∧
    n^4+|n| < p.c ∧ 16 ≤ p.c ∧ |n|^2 ≤ p.c ∧ L*k < min i j ∧
    Curve.Budget N k A l L B D ∧
    (B:ℝ)^(32*D^2) < min |center n (p.a*p.c)| |center n (p.b*p.c)| - 1 ∧
    |(n:ℝ)|^(2*(A+k)) * ((N:ℝ) * (l * ((p.c:ℝ)^(32*Q)*(p.c:ℝ)^(18*k)*2^(A+2*k)))) /
      (p.c:ℝ)^(40*k) < 1/10 ∧ (B:ℝ)^R ≤ (p.c:ℝ) := by
  let C := 960*Q+7
  obtain ⟨L,B,D,hL,hB,hD,hfit⟩ := Euler.budget_scaled N C
  refine ⟨D,fun R => ?_⟩
  obtain ⟨K,hscale⟩ := Euler.base_scale B (D+R) (100*Q)
  let T := K+L+N*N+N+100*Q
  let U := K+n.natAbs^(2*(C*L+1))+2^(C*L+2)
  filter_upwards [scales_eventually hn he (by omega : 0 < L) T U] with m hm
  obtain ⟨i,j,k,h,hT,hU,h₁,hc,h₂⟩ := hm
  unfold T at hT
  unfold U at hU
  have hK : K ≤ (s m).c.toNat := ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hU
  have hnc : n.natAbs^(2*(C*L+1)) ≤ (s m).c.toNat :=
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans hU
  have hpow : 2^(C*L+2) ≤ (s m).c.toNat := (Nat.le_add_left _ _).trans hU
  obtain ⟨W,hW,hw,hc'⟩ := hscale (s m).c.toNat k hK (by omega)
  let A := 2*(i+j)*Q
  let l := height N (s m).c.toNat Q A k
  have hA : A ≤ C*L*k := by
    calc
      _ ≤ 2*(480*L*k)*Q := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (h.span.trans (Nat.mul_le_mul_left _ (by omega))))
      _ = 960*Q*L*k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold C; omega))
  have hl : 1 ≤ l := by
    have hc₀ : 0 < (s m).c.toNat := by omega
    change 0 < height _ _ _ _ _
    unfold height
    positivity
  have hh := hfit W k A l hW (by omega) hA hl
    (Dn.Box.height_bound (by omega) (by unfold C; omega) hA hw)
  have hbudget : Curve.Budget N k A l L (B*W) D :=
    ⟨hB.trans (Nat.le_mul_of_pos_right _ hW), hD, by omega, by omega, hl, hL,
      fun r hr => (hh r hr).1, fun r hr => (hh r hr).2.1, fun r hr => (hh r hr).2.2⟩
  have hpos : 0 < B*W := by positivity
  have hlow : ((B*W)^(32*D^2)+1)^2 < (s m).c.toNat := by
    apply lt_of_le_of_lt _ hc'
    apply Nat.pow_le_pow_left
    apply Nat.add_le_add_right
    exact Nat.pow_le_pow_right hpos
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right D R) _))
  refine ⟨i,j,k,L,B*W,h.left,h.right,h₁,hc,h₂,h.gap,hbudget,
    Dn.Box.center_large hn (he.valid m) hc h₂ hlow,?_,?_⟩
  · exact Dn.Box.small_real hn (by omega) (by omega) (by omega) hc hA hnc hpow
  · have hR : R ≤ 32*(D+R)^2 := by
      have hh := Nat.le_self_pow (by decide : 2 ≠ 0) (D+R)
      omega
    have hu : (B*W)^R ≤ (s m).c.toNat := calc
      _ ≤ (B*W)^(32*(D+R)^2) := Nat.pow_le_pow_right hpos hR
      _ ≤ (B*W)^(32*(D+R)^2)+1 := Nat.le_succ _
      _ ≤ ((B*W)^(32*(D+R)^2)+1)^2 := Nat.le_self_pow (by decide) _
      _ ≤ _ := hc'.le
    exact_mod_cast (Int.le_toNat (by omega : 0 ≤ (s m).c)).mp hu

end Dn.Box
end

/-! Source module Dn.Auxiliary -/
section
/-! The auxiliary matrix construction in §8 after clearing denominators.
We even kill all coefficients in a K by K square. This overcounts the
triangle of coefficients of total degree < K by a factor of at most two.
The four parity classes and all Q+1 possible X degrees are retained. -/
noncomputable section
namespace Dn.Aux
open Polynomial Sylvester Finset Matrix

def rows (Q K : ℕ) := 4 * (Q+1) * K * K
def cols (Q K : ℕ) := (Q+1)^2 * (K/100+1)^2

theorem dimension {Q K : ℕ} (hQ : 80000 ≤ Q) (hK : 0 < K) :
    0 < rows Q K ∧ 2 * rows Q K < cols Q K := by
  unfold rows cols
  refine ⟨by positivity, ?_⟩
  have hh : K < 100*(K/100+1) := by omega
  calc
    _ = (Q+1) * 8 * K^2 := by ring
    _ < (Q+1) * 8 * (100*(K/100+1))^2 := by gcongr
    _ = (Q+1) * 80000 * (K/100+1)^2 := by ring
    _ ≤ _ := by rw [sq (Q+1)]; gcongr; omega

abbrev Row (Q K : ℕ) := Fin 4 × Fin (Q+1) × Fin K × Fin K
abbrev Col (Q K : ℕ) := Fin (Q+1) × Fin (Q+1) × Fin (K/100+1) × Fin (K/100+1)

theorem sizes {Q K : ℕ} (hQ : 80000 ≤ Q) (hK : 0 < K) :
    0 < Fintype.card (Row Q K) ∧ 2 * Fintype.card (Row Q K) < Fintype.card (Col Q K) := by
  simpa only [Row,Col,Fintype.card_prod,Fintype.card_fin, rows,cols,sq,mul_assoc]
    using dimension hQ hK

/-- Two indices in [0,Q] label a pair of the same parity with sum ≤ 2Q.
The diamond can be indexed by total half-degree s and offset k in [-s,s].
The upper triangular region is folded onto the negative offsets. -/
def label (u v : ℕ) : ℕ × ℕ :=
  if v ≤ u then (u+v,u-v) else (v-1-u,v+u+1)

theorem label_ok {u v Q : ℕ} (hu : u ≤ Q) (hv : v ≤ Q) :
    (label u v).1 + (label u v).2 ≤ 2*Q ∧
    ((label u v).1 + (label u v).2) % 2 = 0 := by
  unfold label
  split <;> simp only <;> omega

theorem label_inj {i j k l : ℕ} (h : label i j = label k l) :
    i=k ∧ j=l := by
  unfold label at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> omega

abbrev Table (Q K : ℕ) := Col Q K → Fin 4 → Fin (Q+1) → (ℤ[X])[X]

variable {Q K : ℕ}
def system (T : Table Q K) : Matrix (Row Q K) (Col Q K) ℤ :=
  Matrix.of fun i j => ((T j i.1 i.2.1).coeff i.2.2.2.val).coeff i.2.2.1.val

def form (T : Table Q K) (u : Col Q K → ℤ) (p : Fin 4) (m : Fin (Q+1)) :=
  ∑ j, C (C (u j)) * T j p m

theorem order_of_solution (T : Table Q K) (u : Col Q K → ℤ) (h : system T *ᵥ u = 0)
    (p : Fin 4) (m : Fin (Q+1)) : HasOrder X K (form T u p m) := by
  apply hasOrder_iff_coeff.mpr
  intro i j hij
  have h0 := congrFun h (p,m,⟨i,by omega⟩,⟨j,by omega⟩)
  change ∑ k, ((T k p m).coeff j).coeff i * u k = 0 at h0
  simp only [form,finset_sum_coeff,coeff_C_mul]
  simpa only [mul_comm] using h0

attribute [local instance] Matrix.seminormedAddCommGroup

/-- Existence and coefficient bound, uniform in K. The norm on the right
is the sup norm of the actual integer coefficient matrix. -/
theorem small_solution (T : Table Q K) (hQ : 80000 ≤ Q) (hK : 0 < K) :
    ∃ u : Col Q K → ℤ, u ≠ 0 ∧
      (∀ p m, HasOrder X K (form T u p m)) ∧
      ∀ j, ‖u j‖ ≤ (Fintype.card (Col Q K) : ℝ) * max 1 ‖system T‖ := by
  obtain ⟨hm,hn⟩ := sizes hQ hK
  obtain ⟨u,hu,hu',hb⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le
    (system T) (by omega) hm
  refine ⟨u,hu,order_of_solution T u hu',fun j => (norm_le_pi_norm u j).trans (hb.trans ?_)⟩
  have hm' : (0:ℝ) < Fintype.card (Row Q K) := by exact_mod_cast hm
  have hn' : 2*(Fintype.card (Row Q K):ℝ) < Fintype.card (Col Q K) := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ Fintype.card (Col Q K) := by exact_mod_cast
    (show 1 ≤ Fintype.card (Col Q K) by omega)
  apply Real.rpow_le_self_of_one_le
  · exact one_le_mul_of_one_le_of_one_le h1 (le_max_left _ _)
  · rw [div_le_one (by linarith : 0 < (Fintype.card (Col Q K):ℝ) - Fintype.card (Row Q K))]
    linarith

end Dn.Aux
end
end

/-! Source module Dn.DirectBox -/
section
/-! Simultaneous high order vanishing after translating to (1,1).
Each unknown is one coefficient of one bivariate polynomial.
Siegel's lemma applies to the square of Taylor indices, which contains
the required triangle of total degrees. -/
noncomputable section
namespace Dn.Box
open Polynomial Sylvester Jet Finset Matrix
local notation "R₂" => (ℤ[X])[X]

abbrev Idx (Q : ℕ) := Fin (Q+1) × Fin (Q+1)
abbrev Row (Q : ℕ) := Fin 4 × Fin (2*Q+1)
private abbrev Equations (Q k : ℕ) := Row Q × Fin (100*k) × Fin (100*k)
private abbrev Unknowns (Q k : ℕ) := Idx Q × Idx k

private theorem dimensions {Q k : ℕ} (hQ : 10^8 ≤ Q) (hk : 0 < k) :
    0 < Fintype.card (Equations Q k) ∧
    2 * Fintype.card (Equations Q k) < Fintype.card (Unknowns Q k) := by
  simp only [Equations, Unknowns, Idx, Row, Fintype.card_prod, Fintype.card_fin]
  refine ⟨by positivity,?_⟩
  have ha : 80000*(2*Q+1) < (Q+1)*(Q+1) := by
    calc
      _ ≤ 160000*(Q+1) := by omega
      _ < (Q+1)*(Q+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  calc
    _ = 80000*(2*Q+1)*(k*k) := by ring
    _ < (Q+1)*(Q+1)*(k*k) := Nat.mul_lt_mul_of_pos_right ha (by positivity)
    _ ≤ _ := by gcongr <;> omega

attribute [local instance] Matrix.seminormedAddCommGroup

private theorem siegel {α β : Type} [Fintype α] [Fintype β] {H : ℕ}
    (T : Matrix α β ℤ) (hH : 1 ≤ H) (hT : ∀ i j, (T i j).natAbs ≤ H)
    (hm : 0 < Fintype.card α) (hn : 2*Fintype.card α < Fintype.card β) :
    ∃ u : β → ℤ, u ≠ 0 ∧ T *ᵥ u = 0 ∧ ∀ j, (u j).natAbs ≤ Fintype.card β * H := by
  obtain ⟨u,hu,hu',hb⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le T (by omega) hm
  refine ⟨u,hu,hu',fun j => ?_⟩
  have hm' : (0:ℝ) < Fintype.card α := by exact_mod_cast hm
  have hn' : 2*(Fintype.card α:ℝ) < Fintype.card β := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ Fintype.card β := by exact_mod_cast (show 1 ≤ Fintype.card β by omega)
  have h0 : max 1 ‖T‖ ≤ (H : ℝ) := by
    apply max_le (by exact_mod_cast hH)
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro i j
    rw [Int.norm_eq_abs]
    have ht := hT i j
    rw [← Int.ofNat_le, Int.natCast_natAbs] at ht
    exact_mod_cast ht
  have h : ‖u j‖ ≤ (Fintype.card β : ℝ) * H := by
    apply (norm_le_pi_norm u j).trans
    apply hb.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left h0 (by positivity))
    apply Real.rpow_le_self_of_one_le
    · exact one_le_mul_of_one_le_of_one_le h1 (le_max_left _ _)
    · rw [div_le_one (by linarith : 0 < (Fintype.card β:ℝ) - Fintype.card α)]
      linarith
  rw [Int.norm_eq_abs] at h
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  exact_mod_cast h

private def term (m : ℤ) (a b : ℕ) : R₂ := C (C m) * ((C X)^a * X^b)

private theorem term_eq (m : ℤ) (a b : ℕ) :
    term m a b = monomial b (monomial a m) := by
  rw [term,← mul_assoc,← map_pow,← map_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial]

private def poly {k : ℕ} (u : Idx k → ℤ) : R₂ := ∑ p, term (u p) p.1 p.2

private theorem poly_coeff {k : ℕ} (u : Idx k → ℤ) (p : Idx k) :
    ((poly u).coeff p.2.val).coeff p.1.val = u p := by
  rw [poly, finset_sum_coeff, finset_sum_coeff, sum_eq_single p]
  · simp only [term_eq, coeff_monomial, if_true]
  · intro j _ hj
    rw [term_eq,coeff_monomial]
    split_ifs with h
    · rw [coeff_monomial, if_neg (fun e => hj (Prod.ext (Fin.ext e) (Fin.ext h)))]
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
    rw [finset_sum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro p _
    rw [term_eq,coeff_monomial]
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

private def entry (a b : Idx Q → ℕ) (M : Idx Q → Row Q → ℤ)
    (j : Row Q) (w : Unknowns Q k) : R₂ :=
  shift (term (M w.1 j) (a w.1 + w.2.1.val) (b w.1 + w.2.2.val))

private def system (k : ℕ) (a b : Idx Q → ℕ) (M : Idx Q → Row Q → ℤ) :
    Matrix (Equations Q k) (Unknowns Q k) ℤ :=
  Matrix.of fun r w => ((entry a b M r.1 w).coeff r.2.2.val).coeff r.2.1.val

private theorem system_bound (a b : Idx Q → ℕ) (ha : ∀ i, a i + b i ≤ A)
    (M : Idx Q → Row Q → ℤ) (hm : ∀ i j, |M i j| ≤ (H:ℤ))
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

private theorem shift_sum (a b : Idx Q → ℕ) (M : Idx Q → Row Q → ℤ)
    (j : Row Q) (u : Unknowns Q k → ℤ) :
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
  congr 1
  simp only [term,pow_add]
  ring

private theorem order (a b : Idx Q → ℕ) (M : Idx Q → Row Q → ℤ)
    (u : Unknowns Q k → ℤ) (hz : system k a b M *ᵥ u = 0) (j : Row Q) :
    HasOrder X (100*k) (translate (RingHom.id ℤ) 1 1 (∑ i, C (C (M i j)) *
      ((C X)^(a i)*X^(b i)*poly (fun p : Idx k => u (i,p))))) := by
  rw [shift_sum]
  apply hasOrder_iff_coeff.mpr
  intro p q hpq
  have hh := congrFun hz (j,⟨p,by omega⟩,⟨q,by omega⟩)
  change ∑ w, ((entry a b M j w).coeff q).coeff p * u w = 0 at hh
  simp only [finset_sum_coeff,coeff_C_mul]
  simpa only [mul_comm] using hh

theorem select (hQ : 10^8 ≤ Q) (hk : 0 < k) (hH : 1 ≤ H)
    (a b : Idx Q → ℕ) (ha : ∀ i, a i + b i ≤ A)
    (M : Idx Q → Row Q → ℤ) (hm : ∀ i j, |M i j| ≤ (H:ℤ)) :
    ∃ L : Idx Q → R₂, (∃ i, L i ≠ 0) ∧
      (∀ i, Bound (L i) k (Fintype.card (Idx Q) * (k+1)^4 * H * 2^(A+2*k))) ∧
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

/-! Source module Dn.DirectArch -/
section
/-! Elementary bounds for the Taylor coefficients in the eigenvalue
variables, including all choices of the two signs. -/
noncomputable section
namespace Dn.Box
open Polynomial Sylvester Jet Finset Euler
local notation "R₂" => (ℤ[X])[X]
local notation "S₂" => (ℝ[X])[X]

def jet (i j : ℕ) (u v : ℝ) (P : R₂) : ℝ := ((tr u v P).coeff j).coeff i

theorem mono_jet (i j a b : ℕ) (u v : ℝ) :
    jet i j u v ((C X)^a * X^b) =
      (u^(a-i)*a.choose i)*(v^(b-j)*b.choose j) := by
  rw [jet,map_mul,map_pow,map_pow,tr_x,tr_y,← C_pow,coeff_C_mul,coeff_X_add_C_pow,
    ← C_pow,← C_eq_natCast,← C_mul,coeff_mul_C,coeff_X_add_C_pow]

theorem jet_const (i j : ℕ) (u v : ℝ) (a : ℤ) (P : R₂) :
    jet i j u v (C (C a)*P) = a*jet i j u v P := by
  have hc : tr u v (C (C a)) = C (C (a:ℝ)) := by simp [tr]
  rw [jet,map_mul,hc,coeff_C_mul,coeff_C_mul]
  rfl

theorem jet_sum {ι : Type} (i j : ℕ) (u v : ℝ) (s : Finset ι) (P : ι → R₂) :
    jet i j u v (∑ z ∈ s, P z) = ∑ z ∈ s, jet i j u v (P z) := by
  simp only [jet,map_sum,finset_sum_coeff]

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

private theorem one_power {u c : ℝ} (hc : 1 ≤ c) (hu : u ≠ 0)
    (hu' : |u| ≤ c^3) (hu'' : |u⁻¹| ≤ c^3) (a p i : ℕ) :
    |u^((a+p)-i) * (↑((a+p).choose i):ℝ)| ≤ |u^a| * c^(3*(p+i)) * 2^(a+p) := by
  have hv : |u^((a+p)-i)| ≤ |u^a| * c^(3*(p+i)) := by
    let r := min i (a+p)
    have he : u^((a+p)-i) = u^a*(u^p*(u⁻¹)^r) := by
      rw [← mul_assoc,← pow_add,inv_pow,← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ hu),
        ←pow_add,show (a+p-i)+r=a+p by unfold r; omega]
    rw [he,abs_mul,abs_mul,abs_pow u p,abs_pow _ r,pow_mul,pow_add]
    have h₀ : 0 ≤ c := by linarith
    have hr : r ≤ i := min_le_left _ _
    have h₁ : 1 ≤ c^3 := one_le_pow₀ hc
    gcongr
    exact (pow_le_pow_left₀ (abs_nonneg _) hu'' _).trans (pow_le_pow_right₀ h₁ hr)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg ((a+p).choose i) : (0:ℝ) ≤ _)]
  apply mul_le_mul hv _ (by positivity) (by have : 0 ≤ c := (by linarith); positivity)
  have he : (a+p).choose i ≤ 2^(a+p) := by
    by_cases h : a+p=0
    · rw [h]; cases i <;> simp
    · exact (Nat.choose_le_two_pow _ _ (by omega)).le
  exact_mod_cast he

theorem jet_bound {i j a b A k l : ℕ} {u v c e : ℝ} {L : R₂}
    (hc : 1 ≤ c) (hu : u ≠ 0) (hv : v ≠ 0)
    (hu' : |u| ≤ c^3) (hu'' : |u⁻¹| ≤ c^3) (hv' : |v| ≤ c^3) (hv'' : |v⁻¹| ≤ c^3)
    (hij : i+j ≤ 4*k) (hab : a+b ≤ A)
    (hl : Bound L k l) {Q : ℕ} (he : |e*u^a*v^b| ≤ c^(32*Q)) :
    |e*jet i j u v ((C X)^a * X^b * L)| ≤
      l * (c^(32*Q)*c^(18*k)*2^(A+2*k)) := by
  have hc' : 0 ≤ c := by linarith
  rw [expand,jet_sum,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show (bheight L:ℝ) ≤ l by exact_mod_cast hl.size) (by positivity))
  rw [bheight_sum,Finset.sum_mul]
  refine sum_le_sum fun p hp => ?_
  have h₁ := (le_natDegree_of_ne_zero (mem_bsupport.mp hp)).trans (hl.inner _)
  have h₂ : p.2 ≤ k := by
    by_contra! h
    exact mem_bsupport.mp hp (by rw [coeff_eq_zero_of_natDegree_lt (hl.outer.trans_lt h),coeff_zero])
  rw [jet_const,mono_jet,abs_mul,abs_mul,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul (one_power hc hu hu' hu'' a p.1 i)
      (one_power hc hv hv' hv'' b p.2 j) (abs_nonneg _) (by positivity))
    (abs_nonneg _)) (abs_nonneg _))
  calc
    _ = |((L.coeff p.2).coeff p.1:ℝ)| *
        (|e*u^a*v^b| * c^(3*(p.1+i)+3*(p.2+j)) * 2^((a+p.1)+(b+p.2))) := by
        rw [abs_mul,abs_mul,pow_add,pow_add]; ring
    _ ≤ _ := by
      gcongr _ * (?_ * c^?_ * (2:ℝ)^?_) <;> first | assumption | omega | norm_num

end Dn.Box
end
end

/-! Source module Dn.ConjugateInt -/
section
/-! Integer expressions in two square roots, with all signs retained.
The four-term representation need not be unique. Averaging over the four
sign choices is valid even when the two radicands are dependent. -/
noncomputable section
namespace Dn

/-- An integral polynomial on the locus U² = A, V² = B, written in the
spanning family 1, U, V, U V. -/
def IntegralFamily (A B : ℤ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ x y z w : ℤ, ∀ U V : ℝ, U^2 = A → V^2 = B →
    f U V = (x : ℝ) + y*U + z*V + w*U*V

namespace IntegralFamily
variable {A B : ℤ} {f g : ℝ → ℝ → ℝ}

theorem const (a : ℤ) : IntegralFamily A B (fun _ _ => (a : ℝ)) :=
  ⟨a,0,0,0,by simp⟩

theorem zero : IntegralFamily A B (fun _ _ => 0) := by simpa using const (A:=A) (B:=B) 0

theorem one : IntegralFamily A B (fun _ _ => 1) := by simpa using const (A:=A) (B:=B) 1

theorem U : IntegralFamily A B (fun u _ => u) := ⟨0,1,0,0,by simp⟩

theorem V : IntegralFamily A B (fun _ v => v) := ⟨0,0,1,0,by simp⟩

theorem congr (hf : IntegralFamily A B f)
    (h : ∀ u v : ℝ, u^2 = A → v^2 = B → f u v = g u v) : IntegralFamily A B g := by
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
  push_cast
  ring

theorem neg (hf : IntegralFamily A B f) : IntegralFamily A B (fun u v => -f u v) := by
  obtain ⟨x,y,z,w,he⟩ := hf
  refine ⟨-x,-y,-z,-w,?_⟩
  intro u v hu hv
  dsimp only
  rw [he u v hu hv]
  push_cast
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
  push_cast
  rw [← hu, ← hv]
  ring

theorem pow (hf : IntegralFamily A B f) (k : ℕ) :
    IntegralFamily A B (fun u v => f u v ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (one (A:=A) (B:=B))
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ → ℝ)
    (h : ∀ i ∈ s, IntegralFamily A B (F i)) :
    IntegralFamily A B (fun u v => ∑ i ∈ s, F i u v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (A:=A) (B:=B))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The sum of values over the four sign choices is an integer multiple
of four, uniformly in the chosen square roots. -/
theorem trace (hf : IntegralFamily A B f) :
    ∃ x : ℤ, ∀ u v : ℝ, u^2 = A → v^2 = B →
      f u v + f (-u) v + f u (-v) + f (-u) (-v) = 4*x := by
  obtain ⟨x,y,z,w,he⟩ := hf
  refine ⟨x,?_⟩
  intro u v hu hv
  have hu' := (neg_sq u).trans hu
  have hv' := (neg_sq v).trans hv
  rw [he _ _ hu hv, he _ _ hu' hv, he _ _ hu hv', he _ _ hu' hv']
  ring

theorem zero_of_small (h : IntegralFamily A B f)
    (hs : ∀ U V : ℝ, U^2 = A → V^2 = B → |f U V| < 1/10) :
    ∀ U V : ℝ, U^2 = A → V^2 = B → f U V = 0 := by
  obtain ⟨k,hk⟩ := (h.pow 2).trace
  have hs' (u v : ℝ) (hu : u^2 = A) (hv : v^2 = B) : f u v ^ 2 < 1 := by
    have hh := hs u v hu hv
    have ht := abs_nonneg (f u v)
    nlinarith only [hh,ht,sq_abs (f u v)]
  intro u v hu hv
  have hsum := hk u v hu hv
  have hu' := (neg_sq u).trans hu
  have hv' := (neg_sq v).trans hv
  have hlt : (k : ℝ) < 1 := by
    linarith only [hs' _ _ hu hv,hs' _ _ hu' hv,hs' _ _ hu hv',hs' _ _ hu' hv',hsum]
  have hle : k ≤ 0 := Int.lt_add_one_iff.mp (by exact_mod_cast hlt : k < 0+1)
  have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hle
  nlinarith only [hk',hsum,sq_nonneg (f (-u) v),sq_nonneg (f u (-v)),
    sq_nonneg (f (-u) (-v))]

end IntegralFamily
end Dn
end
end

/-! Source module Dn.ConjugateIntPower -/
section
/-! Clearing powers of c for the two translated variables. In each
coordinate every pair of square-root factors contributes one copy of c. -/
noncomputable section
namespace Dn.ConjugateInt
open Polynomial Sylvester

def u (n s : ℤ) (U : ℝ) : ℝ := ((s:ℝ)+U)^2 / (n:ℝ)
abbrev v (n t : ℤ) (V : ℝ) : ℝ := u n t V

theorem shift {a c n s : ℤ} {U : ℝ} (hn : n ≠ 0) (hs : s^2 = a*c+n)
    (hu : U^2 = ((a*c : ℤ):ℝ)) :
    (n:ℝ)*(u n s U - 1) = (2*((s:ℝ)+U))*U := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hs' : (s:ℝ)^2 = ((a*c : ℤ):ℝ)+n := by exact_mod_cast hs
  rw [u,mul_sub,mul_div_cancel₀ _ hn',mul_one]
  nlinarith only [hs',hu]

theorem clear_n {a b c n s t : ℤ} {U V : ℝ} {i j A : ℕ}
    (hn : n ≠ 0) (hs : s^2 = a*c+n) (ht : t^2 = b*c+n)
    (hu : U^2 = ((a*c : ℤ):ℝ)) (hv : V^2 = ((b*c : ℤ):ℝ)) (hij : i+j ≤ A) :
    (n:ℝ)^A * (u n s U-1)^i * (v n t V-1)^j =
      (n:ℝ)^(A-(i+j)) * (2*((s:ℝ)+U))^i * (2*((t:ℝ)+V))^j * (U^i * V^j) := by
  calc
    _ = (n:ℝ)^(A-(i+j)) * ((n:ℝ)*(u n s U-1))^i * ((n:ℝ)*(v n t V-1))^j := by
      conv_lhs => rw [← Nat.sub_add_cancel hij, pow_add, pow_add]
      rw [mul_pow,mul_pow]
      ring
    _ = _ := by
      rw [shift hn hs hu, v, shift hn ht hv]
      simp only [mul_pow]
      ring

theorem clear_c {a b c : ℤ} {U V : ℝ} {i j k l : ℕ}
    (hu : U^2 = ((a*c : ℤ):ℝ)) (hv : V^2 = ((b*c : ℤ):ℝ))
    (hk : 2*k ≤ i) (hl : 2*l ≤ j) :
    U^i * V^j = (a:ℝ)^k * (b:ℝ)^l * U^(i-2*k) * V^(j-2*l) * (c:ℝ)^(k+l) := by
  conv_lhs =>
    rw [← Nat.sub_add_cancel hk, ← Nat.sub_add_cancel hl, pow_add, pow_add,
      pow_mul, pow_mul, hu, hv, Int.cast_mul, Int.cast_mul, mul_pow, mul_pow]
  rw [pow_add]
  ring

/-- Monomials of total degree at least 2r+1 retain integral coefficients
after the simultaneous division by c^r. -/
theorem monomial_integral {a b c n s t : ℤ} {i j r A : ℕ}
    (hn : n ≠ 0) (hc : 0 < c) (hs : s^2 = a*c+n) (ht : t^2 = b*c+n)
    (hr : 2*r+1 ≤ i+j) (hij : i+j ≤ A) :
    IntegralFamily (a*c) (b*c) (fun U V =>
      (n:ℝ)^A * (u n s U-1)^i * (v n t V-1)^j / (c:ℝ)^r) := by
  let k := min (i/2) r
  let l := r-k
  have hk : 2*k ≤ i := by unfold k; omega
  have hl : 2*l ≤ j := by unfold l k; omega
  have hkl : k+l = r := by unfold l k; omega
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcst : ∀ d : ℤ, IntegralFamily (a*c) (b*c) (fun _ _ => (d:ℝ)) :=
    fun d => IntegralFamily.const d
  have h1 := (hcst n).pow (A-(i+j))
  have h2 := ((hcst 2).mul ((hcst s).add IntegralFamily.U)).pow i
  have h3 := ((hcst 2).mul ((hcst t).add IntegralFamily.V)).pow j
  have h4 := (((hcst a).pow k).mul ((hcst b).pow l)).mul (IntegralFamily.U.pow (i-2*k))
  have h5 := h4.mul (IntegralFamily.V.pow (j-2*l))
  apply (((h1.mul h2).mul h3).mul h5).congr
  intro U V hu hv
  dsimp only
  rw [clear_n hn hs ht hu hv hij,clear_c hu hv hk hl,hkl,
    eq_div_iff (pow_ne_zero _ hc')]
  push_cast
  ring

/-- Apply the monomial argument to a polynomial supported in a strip
of total degrees. -/
theorem polynomial_integral {a b c n s t : ℤ} {r A : ℕ} {P : (ℤ[X])[X]}
    (hn : n ≠ 0) (hc : 0 < c) (hs : s^2 = a*c+n) (ht : t^2 = b*c+n)
    (ho : HasOrder X (2*r+1) P) (hd : ∀ p ∈ bsupport P, p.1+p.2 ≤ A) :
    IntegralFamily (a*c) (b*c) (fun U V =>
      (n:ℝ)^A * (graphHom (C (v n t V-1)) P).eval (u n s U-1) / (c:ℝ)^r) := by
  let F (p : ℕ × ℕ) (U V : ℝ) :=
    ((P.coeff p.2).coeff p.1 : ℝ) *
      ((n:ℝ)^A * (u n s U-1)^p.1 * (v n t V-1)^p.2 / (c:ℝ)^r)
  have hf : ∀ p ∈ bsupport P, IntegralFamily (a*c) (b*c) (F p) := by
    intro p hp
    have hr : 2*r+1 ≤ p.1+p.2 := le_of_not_gt fun h =>
      mem_bsupport.mp hp (hasOrder_iff_coeff.mp ho _ _ h)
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
end

/-! Source module Dn.ConjugateJet -/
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
    rw [innerHasse_monomial, coeff_monomial, coeff_monomial]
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
    hasseDeriv i (a.map (Int.castRingHom ℝ)) = (hasseDeriv i a).map (Int.castRingHom ℝ) := by
  ext n
  rw [hasseDeriv_coeff, coeff_map, coeff_map, hasseDeriv_coeff, _root_.map_mul, map_natCast]

/-- An iterated Hasse derivative evaluated at a point extracts the
corresponding bivariate coefficient of the translated polynomial. -/
theorem mixedHasse_eval (x y : ℝ) (P : R₂) (i j : ℕ) :
    ((translate (Int.castRingHom ℝ) x y P).coeff j).coeff i =
      (graphHom (C y) (mixedHasse i j P)).eval x := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    unfold translate mixedHasse at *
    rw [Polynomial.map_add, add_comp, coeff_add, coeff_add, hp, hq,
      _root_.map_add, innerHasse_add, _root_.map_add, eval_add]
  | monomial m a =>
    let φ := (compRingHom (X+C x)).comp (mapRingHom (Int.castRingHom ℝ))
    change ((taylor (C y) ((monomial m a).map φ)).coeff j).coeff i = _
    rw [map_monomial, taylor_coeff, hasseDeriv_monomial, eval_monomial,
      ← C_pow, coeff_mul_C, ← C_eq_natCast, coeff_C_mul,
      mixedHasse, hasseDeriv_monomial, innerHasse_monomial, ← C_eq_natCast,
      ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    change ((m.choose j : ℝ) *
      (taylor x (a.map (Int.castRingHom ℝ))).coeff i) * y^(m-j) = _
    rw [taylor_coeff, hasse_map, graphHom, coe_eval₂RingHom, eval₂_monomial,
      coe_mapRingHom, Polynomial.map_mul, map_C, map_natCast, eval_mul, eval_mul,
      eval_C, eval_pow, eval_C]

/-- Composition of translations in the two different coefficient rings. -/
theorem recenter (x y : ℝ) (P : R₂) :
    translate (Int.castRingHom ℝ) (x-1) (y-1) (translate (RingHom.id ℤ) 1 1 P) =
    translate (Int.castRingHom ℝ) x y P := by
  let ψ := (compRingHom (X+C (1:ℤ))).comp (mapRingHom (RingHom.id ℤ))
  let φ (x : ℝ) := (compRingHom (X+C x)).comp (mapRingHom (Int.castRingHom ℝ))
  have he : (φ (x-1)).comp ψ = φ x := by
    apply RingHom.ext
    intro p
    simp only [φ, ψ, RingHom.coe_comp, Function.comp_apply,
      coe_mapRingHom, coe_compRingHom_apply, Polynomial.map_id, map_comp,
      Polynomial.map_add, map_X, map_C, map_one, comp_assoc, add_comp,
      X_comp, C_comp, add_assoc, ← C_add, sub_add_cancel]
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

theorem jet_integral {a b c n s t : ℤ} {k A i j : ℕ} {P : R₂}
    (hn : n ≠ 0) (hc : 0 < c) (hs : s^2 = a*c+n) (ht : t^2 = b*c+n)
    (hk : 0 < k) (hij : i+j ≤ 4*k)
    (ho : HasOrder X (100*k) (translate (RingHom.id ℤ) 1 1 P))
    (hd : P.natDegree ≤ A) (hd' : ∀ i, (P.coeff i).natDegree ≤ A) :
    IntegralFamily (a*c) (b*c) (fun U V => (n:ℝ)^(2*A) *
      ((translate (Int.castRingHom ℝ) (u n s U) (v n t V) P).coeff j).coeff i /
        (c:ℝ)^(40*k)) := by
  obtain ⟨hd₁,hd₂⟩ := degree_recenter hd hd'
  have hdeg := mixedHasse_support i j hd₁ hd₂
  have hord := mixedHasse_order (i:=i) (j:=j) (m:=2*(40*k)+1) ho (by omega)
  apply (polynomial_integral hn hc hs ht hord hdeg).congr
  intro U V _ _
  rw [← mixedHasse_eval, recenter]

end Dn.ConjugateInt
end
end

/-! Source module Dn.AnchorPowers -/
section
/-!
The square E = (az-xU)^2 has a conjugate (az+xU)^2. Their sum is
linear in d and their product is constant. Thus every E^p has the form
A(d)+B(d)E with integral polynomials of degree at most p.
-/
noncomputable section
namespace Dn.Anchor
open Polynomial Sylvester

def H (P : ℤ[X]) : ℤ := Size.int.l1 P

lemma H_nonneg (P : ℤ[X]) : 0 ≤ H P := by unfold H; positivity

lemma H_add (P Q : ℤ[X]) : H (P+Q) ≤ H P + H Q := by
  unfold H
  exact_mod_cast Size.int.l1_add P Q

lemma H_mul (P Q : ℤ[X]) : H (P*Q) ≤ H P * H Q := by
  unfold H
  exact_mod_cast Size.int.l1_mul P Q

lemma H_C (x : ℤ) : H (C x) = |x| := by
  rw [H,← monomial_zero_left,Size.l1_monomial]
  exact Int.natCast_natAbs x

lemma H_X : H X = 1 := by
  rw [H,← monomial_one_one_eq_X,Size.l1_monomial]
  rfl

lemma coeff_le_H (P : ℤ[X]) (k : ℕ) : |P.coeff k| ≤ H P := by
  unfold H
  exact_mod_cast coeff_le_l1 P k

def traceP (a c n : ℤ) : ℤ[X] := C (4*a^2*c)*X + C (2*a*(a+c)*n)
def constP (a c n : ℤ) : ℤ[X] := C (-(a*(a-c)*n)^2)

def pair (a c n : ℤ) : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1,0)
  | p+1 =>
    let w := pair a c n p
    (constP a c n*w.2,w.1+traceP a c n*w.2)

variable {a c d n x z : ℤ}

private theorem trace_H (ha : 0<a) (hac : a<c) (hc : 3≤c) (hn : |n|≤c) :
    1+H (traceP a c n) ≤ c^50 := by
  have hc' : 0<c := by omega
  have h₁ : H (C (4*a^2*c)*X) ≤ 4*c^3 := by
    refine (H_mul _ _).trans ?_
    rw [H_C,H_X,mul_one,abs_of_pos (by positivity)]
    calc
      _ ≤ 4*c^2*c := by gcongr
      _ = _ := by ring
  have h₂ : H (C (2*a*(a+c)*n)) ≤ 4*c^3 := by
    rw [H_C,abs_mul,abs_of_pos (show 0<2*a*(a+c) by positivity)]
    calc
      _ ≤ 2*c*(c+c)*c := by gcongr
      _ = _ := by ring
  have h₃ : 9*c^3 ≤ c^5 := by
    rw [show (5:ℕ)=2+3 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hc]) (by positivity)
  have h₄ : 1 ≤ c^3 := one_le_pow₀ (by omega)
  apply le_trans _ (pow_le_pow_right₀ (show 1 ≤ c by omega) (show 5 ≤ 50 by decide))
  unfold traceP
  linarith only [h₁,h₂,h₃,h₄,H_add (C (4*a^2*c)*X) (C (2*a*(a+c)*n))]

private theorem const_H (ha : 0<a) (hac : a<c) (hn : |n|≤c) :
    H (constP a c n) ≤ c^50 := by
  have hc : 0<c := by omega
  rw [constP,H_C,abs_neg,abs_pow,abs_mul,abs_mul,abs_of_pos ha]
  have h : |a-c| ≤ c := abs_le.mpr ⟨by omega,by omega⟩
  calc
    _ ≤ (c*c*c)^2 := by gcongr
    _ = c^6 := by ring
    _ ≤ c^50 := pow_le_pow_right₀ (by omega) (by decide)

theorem pair_H (ha : 0<a) (hac : a<c) (hc : 3≤c) (hn : |n|≤c) (p : ℕ) :
    H (pair a c n p).1 ≤ c^(50*p) ∧ H (pair a c n p).2 ≤ c^(50*p) := by
  induction p with
  | zero =>
    rw [pair,Nat.mul_zero,pow_zero]
    exact ⟨le_of_eq (by rw [← C_1,H_C,abs_one]),by simp [H,Size.l1]⟩
  | succ p ih =>
    let w := pair a c n p
    let B := c^(50*p)
    have hB : 0≤B := by unfold B; positivity
    rw [Nat.mul_succ,pow_add,mul_comm]
    change H (constP a c n*w.2) ≤ c^50 * B ∧ H (w.1+traceP a c n*w.2) ≤ c^50 * B
    constructor
    · exact (H_mul _ _).trans
        (mul_le_mul (const_H ha hac hn) ih.2 (H_nonneg _) (by positivity))
    · have h₁ : H (traceP a c n*w.2) ≤ H (traceP a c n)*B :=
        (H_mul _ _).trans (mul_le_mul_of_nonneg_left ih.2 (H_nonneg _))
      refine (H_add _ _).trans ((add_le_add ih.1 h₁).trans ?_)
      change B + H (traceP a c n)*B ≤ c^50*B
      exact (show B + H (traceP a c n)*B = (1+H (traceP a c n))*B by ring).le.trans
        (mul_le_mul_of_nonneg_right (trace_H ha hac hc hn) hB)

theorem pair_deg (a c n : ℤ) (p : ℕ) :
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

def E (a x z : ℤ) (U : ℝ) : ℝ := ((a:ℝ)*z-x*U)^2
def value (d : ℤ) : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) (d:ℝ)

private theorem quadratic (hx : x^2=a*d+n) (hz : z^2=c*d+n) {U : ℝ} (hu : U^2=(a:ℝ)*c) :
    E a x z U ^ 2 = value d (constP a c n) + value d (traceP a c n)*E a x z U := by
  have hx' : (x:ℝ)^2=(a:ℝ)*d+n := by exact_mod_cast hx
  have hz' : (z:ℝ)^2=(c:ℝ)*d+n := by exact_mod_cast hz
  let R := (a:ℝ)*z
  let S := (x:ℝ)*U
  have hr : R^2=(a:ℝ)^2*((c:ℝ)*d+n) := by unfold R; rw [mul_pow,hz']
  have hs : S^2=((a:ℝ)*d+n)*((a:ℝ)*c) := by unfold S; rw [mul_pow,hx',hu]
  have h₁ : R^2-S^2=(a:ℝ)*(a-c)*n := by rw [hr,hs];ring
  have h₂ : (R-S)^2+(R+S)^2=value d (traceP a c n) := by
    simp only [value,traceP,coe_eval₂RingHom,eval₂_add,eval₂_mul,eval₂_X,eval₂_C,
      Int.coe_castRingHom]
    push_cast
    linear_combination 2*hr + 2*hs
  have h₃ : (R-S)^2*(R+S)^2= -value d (constP a c n) := by
    rw [←mul_pow,show (R-S)*(R+S)=R^2-S^2 by ring,h₁]
    simp only [value,constP,coe_eval₂RingHom,eval₂_C,Int.coe_castRingHom]
    push_cast
    ring
  change ((R-S)^2)^2= _ + _ * (R-S)^2
  linear_combination (R-S)^2*h₂ - h₃

theorem pair_eval (hx : x^2=a*d+n) (hz : z^2=c*d+n) {U : ℝ} (hu : U^2=(a:ℝ)*c) (p : ℕ) :
    ((a:ℝ)*z-x*U)^(2*p) = value d (pair a c n p).1 + value d (pair a c n p).2*E a x z U := by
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

/-! Source module Dn.Anchor -/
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

def polys (a b c n : ℤ) {Q : ℕ} (i : Rows Q) :=
  four (pair a c n i.1.val) (pair b c n i.2.val)

def matrix (a b c n : ℤ) {Q : ℕ} (i : Rows Q) (j : Cols Q) : ℤ :=
  (polys a b c n i j.1).coeff j.2.val

def values (d : ℤ) (e f : ℝ) {Q : ℕ} (j : Cols Q) : ℝ :=
  (d:ℝ)^j.2.val * (![1,e,f,e*f] : Fin 4 → ℝ) j.1

variable {a b c d n x y z : ℤ} {Q : ℕ}

theorem polys_bounds (ha : 0<a) (hab : a<b) (hbc : b<c) (hn : |n|≤c)
    (i : Rows Q) (j : Fin 4) :
    (polys a b c n i j).natDegree ≤ 2*Q ∧ H (polys a b c n i j) ≤ c^(100*Q) := by
  have hc : 3≤c := by omega
  have hu := pair_deg a c n i.1.val
  have hv := pair_deg b c n i.2.val
  have hu' := pair_H ha (hab.trans hbc) hc hn i.1.val
  have hv' := pair_H (ha.trans hab) hbc hc hn i.2.val
  have hi := i.1.isLt
  have hi' := i.2.isLt
  have mul {P T : ℤ[X]} (hp : P.natDegree ≤ i.1.val) (ht : T.natDegree ≤ i.2.val)
      (hp' : H P ≤ c^(50*i.1.val)) (ht' : H T ≤ c^(50*i.2.val)) :
      (P*T).natDegree ≤ 2*Q ∧ H (P*T) ≤ c^(100*Q) := by
    refine ⟨natDegree_mul_le.trans (by omega),(H_mul _ _).trans ?_⟩
    refine (mul_le_mul hp' ht' (H_nonneg _) (by positivity)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ (by omega) (by omega)
  fin_cases j
  · exact mul hu.1 hv.1 hu'.1 hv'.1
  · exact mul hu.2 hv.1 hu'.2 hv'.1
  · exact mul hu.1 hv.2 hu'.1 hv'.2
  · exact mul hu.2 hv.2 hu'.2 hv'.2

theorem matrix_bound (ha : 0<a) (hab : a<b) (hbc : b<c) (hn : |n|≤c)
    (i : Rows Q) (j : Cols Q) : |matrix a b c n i j| ≤ c^(100*Q) :=
  (coeff_le_H _ _).trans (polys_bounds ha hab hbc hn i j.1).2

private theorem sum_val (P : ℤ[X]) (d : ℤ) (e : ℝ) (hp : P.natDegree ≤ 2*Q) :
    (∑ j : Fin (2*Q+1), (P.coeff j.val : ℝ) * ((d:ℝ)^j.val * e)) = value d P * e := by
  rw [value,coe_eval₂RingHom,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp),
    ←Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  simp only [Int.coe_castRingHom,mul_assoc]

theorem matrix_eval (ha : 0<a) (hab : a<b) (hbc : b<c) (hn : |n|≤c)
    (hx : x^2=a*d+n) (hy : y^2=b*d+n) (hz : z^2=c*d+n)
    {U V : ℝ} (hu : U^2=(a:ℝ)*c) (hv : V^2=(b:ℝ)*c) (i : Rows Q) :
    ((a:ℝ)*z-x*U)^(2*i.1.val) * ((b:ℝ)*z-y*V)^(2*i.2.val) =
      ∑ j : Cols Q, (matrix a b c n i j:ℝ) * values d (E a x z U) (E b y z V) j := by
  rw [pair_eval hx hz hu,pair_eval hy hz hv,Fintype.sum_prod_type]
  let e : Fin 4 → ℝ := ![1,E a x z U,E b y z V,E a x z U*E b y z V]
  have hr (k : Fin 4) :
      (∑ j : Fin (2*Q+1), (matrix a b c n i (k,j):ℝ) *
        values d (E a x z U) (E b y z V) (k,j)) = value d (polys a b c n i k)*e k :=
    sum_val _ _ _ (polys_bounds ha hab hbc hn i k).1
  simp only [hr,Fin.sum_univ_four]
  simp [polys,four,e,map_mul]
  ring

/-- Uniform integral decomposition for the products of squared
eigencomponent powers, valid simultaneously for either sign of U and V. -/
theorem decomposition (ha : 0<a) (hab : a<b) (hbc : b<c) (_hcd : c<d)
    (hn : |n|≤c) (hx : x^2=a*d+n) (hy : y^2=b*d+n) (hz : z^2=c*d+n) (Q : ℕ) :
    ∃ M : (Fin (Q+1) × Fin (Q+1)) → (Fin 4 × Fin (2*Q+1)) → ℤ,
      (∀ i j, |M i j| ≤ c^(100*Q)) ∧
      ∀ U V : ℝ, U^2=(a:ℝ)*c → V^2=(b:ℝ)*c →
        ∃ w : (Fin 4 × Fin (2*Q+1)) → ℝ, ∀ i : Fin (Q+1) × Fin (Q+1),
          ((a:ℝ)*z-x*U)^(2*i.1.val) * ((b:ℝ)*z-y*V)^(2*i.2.val) =
            ∑ j, (M i j:ℝ) * w j :=
  ⟨matrix a b c n,matrix_bound ha hab hbc hn,fun U V hu hv =>
    ⟨values d (E a x z U) (E b y z V),matrix_eval ha hab hbc hn hx hy hz hu hv⟩⟩

end Dn.Anchor
end
end

/-! Source module Dn.AnchorArch -/
section
/-!
For the positive root, the larger conjugate az+xU has square comparable
to d, and its product with az-xU is a nonzero constant. The near index
scales both conjugates by reciprocal powers of the same center.
-/
noncomputable section
namespace Dn.Anchor
open ConjugateInt

theorem values_integral (a b c d x y z : ℤ) {Q : ℕ} (j : Cols Q) :
    IntegralFamily (a*c) (b*c) (fun U V => values d (E a x z U) (E b y z V) j) := by
  have C : ∀ t : ℤ, IntegralFamily (a*c) (b*c) (fun _ _ => (t:ℝ)) :=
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

private lemma balance {a c d n x z T : ℝ} (ha : 1≤a) (hac : a<c) (hcd : c<d)
    (hn : n ≠ 0) (hnc : |n| < c) (hc : 16≤c) (hx : x^2=a*d+n) (hz : z^2=c*d+n)
    (hx' : 0 ≤ x) (hz' : 0 ≤ z) (ht : T^2=a*c) (ht' : 0≤T) :
    a*z-x*T ≠ 0 ∧ a*z+x*T ≠ 0 ∧ |a*z-x*T| * |a*z+x*T| ≤ c^3 ∧
    d ≤ |a*z+x*T|^2 ∧ |a*z+x*T|^2 ≤ c^4*d := by
  have ha0 : 0<a := by linarith
  have hc0 := ha0.trans hac
  have hd := hc0.trans hcd
  have he : (a*z-x*T)*(a*z+x*T)=a*(a-c)*n := by
    rw [mul_comm,←sq_sub_sq, mul_pow, mul_pow,hx,hz,ht]
    ring
  have hne : (a*z-x*T)*(a*z+x*T) ≠ 0 :=
    he ▸ mul_ne_zero (mul_ne_zero ha0.ne' (sub_ne_zero.mpr hac.ne)) hn
  refine ⟨left_ne_zero_of_mul hne,right_ne_zero_of_mul hne,?_,?_⟩
  · rw [←abs_mul,he,abs_mul,abs_mul,abs_of_pos ha0]
    have h : |a-c| ≤ c := abs_le.mpr ⟨by linarith,by linarith⟩
    calc
      _ ≤ c*c*c := by gcongr
      _ = _ := by ring
  have h₁ : d ≤ z^2 := by
    linarith only [hz,mul_le_mul_of_nonneg_right hc hd.le,hnc,neg_le_abs n,hcd,hd]
  have h₂ : z^2 ≤ 2*c*d := by
    linarith only [hz,mul_le_mul_of_nonneg_right hc hd.le,hnc,le_abs_self n,hcd,hd]
  have h₃ : x^2 ≤ 2*c*d := by
    linarith only [hx,hz,h₂,mul_le_mul_of_nonneg_right hac.le hd.le]
  have h₄ : (a*z)^2 ≤ 2*c^3*d := by
    rw [mul_pow]
    calc
      _ ≤ c^2*(2*c*d) := by gcongr
      _ = _ := by ring
  have h₅ : (x*T)^2 ≤ 2*c^3*d := by
    rw [mul_pow,ht]
    calc
      _ ≤ (2*c*d)*(c*c) := by gcongr
      _ = _ := by ring
  rw [sq_abs]
  constructor
  · refine h₁.trans (pow_le_pow_left₀ hz' ?_ 2)
    exact (le_mul_of_one_le_left hz' ha).trans (le_add_of_nonneg_right (by positivity))
  · linarith only [h₄,h₅,sq_nonneg (a*z-x*T),
      mul_le_mul_of_nonneg_right (show 8≤c by linarith) (show 0≤c^3*d by positivity)]

private lemma scaled {c d t A B : ℝ} {i : ℕ} (hc : 16 ≤ c)
    (ht₁ : c ≤ |t|^2) (ht₂ : |t|^2 ≤ c^6)
    (hi₁ : (|t|^2)^i ≤ d) (hi₂ : d < (|t|^2)^(i+1))
    (hprod : |A| * |B| ≤ c^3) (hl : d ≤ |B|^2) (hu : |B|^2 ≤ c^4*d) :
    t ≠ 0 ∧ |t| ≤ c^3 ∧ |t⁻¹| ≤ c^3 ∧ |A*t^i| ≤ c^8 ∧ |B*(t⁻¹)^i| ≤ c^8 := by
  have hc' : 1 ≤ c := by linarith
  have hc₀ : 0 < c := by linarith
  have ht : 1 ≤ |t| := le_of_sq_le_sq (by linarith only [ht₁,hc]) (abs_nonneg _)
  have ht' : 0 < |t| := by linarith
  have he : |t|^i ≤ |B| := by
    refine le_of_sq_le_sq ?_ (abs_nonneg _)
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    exact hi₁.trans hl
  refine ⟨abs_pos.mp ht',le_of_sq_le_sq (by rw [←pow_mul];exact ht₂) (by positivity),
    ?_,?_,?_⟩
  · rw [abs_inv]
    exact (inv_le_one_of_one_le₀ ht).trans (one_le_pow₀ hc')
  · rw [abs_mul,abs_pow]
    exact ((mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans hprod).trans
      (pow_le_pow_right₀ hc' (by decide))
  · rw [abs_mul,abs_pow,abs_inv,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [pow_succ] at hi₂
    calc
      _ ≤ c^4*(|t|^2)^i*|t|^2 := by rw [mul_assoc]; exact hu.trans (by gcongr)
      _ ≤ c^4*(|t|^2)^i*c^6 := by gcongr
      _ = (c^5*|t|^i)^2 := by ring
      _ ≤ (c^8*|t|^i)^2 := by gcongr <;> first | assumption | decide

private lemma inversion {a c n s : ℤ} {T : ℝ} (hn : n ≠ 0) (hs : s^2=a*c+n)
    (ht : T^2=((a*c:ℤ):ℝ)) : u n s (-T) = (u n s T)⁻¹ := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hs' : (s:ℝ)^2=((a*c:ℤ):ℝ)+n := by exact_mod_cast hs
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [u,u,div_mul_div_comm,←mul_pow,←sub_eq_add_neg,←sq_sub_sq,hs',ht,
    add_sub_cancel_left,sq,div_self (mul_ne_zero hn' hn')]

/-- Uniform real bounds at both conjugate centers. -/
theorem arch {a c d n x z s : ℤ} {i : ℕ} (ha : 0<a) (hac : a<c) (hcd : c<d)
    (hn : n ≠ 0) (hnc : |n| < c) (hc : 16 ≤ c) (hn2 : |n|^2 ≤ c)
    (hx : x^2=a*d+n) (hz : z^2=c*d+n) (hs : s^2=a*c+n)
    (hx' : 0 ≤ x) (hz' : 0 ≤ z) (hs' : 0 ≤ s)
    (hi : First.Near c d (First.center n (a*c)) i) {U : ℝ} (hu : U^2=((a*c:ℤ):ℝ)) :
    let u := ConjugateInt.u n s U
    u ≠ 0 ∧ |u| ≤ (c:ℝ)^3 ∧ |u⁻¹| ≤ (c:ℝ)^3 ∧ (a:ℝ)*z-x*U ≠ 0 ∧
      |((a:ℝ)*z-x*U)*u^i| ≤ (c:ℝ)^8 := by
  let T := Real.sqrt ((a*c:ℤ):ℝ)
  let t := First.center n (a*c)
  have hc' : 0 < c := by omega
  have ht : T^2=((a*c:ℤ):ℝ) := Real.sq_sqrt (by positivity)
  have ht' : 0≤T := Real.sqrt_nonneg _
  have he : u n s T=t := by
    unfold t First.center T u
    rw [←hs,Int.cast_pow,Real.sqrt_sq (by exact_mod_cast hs')]
  have he' : u n s (-T) = t⁻¹ := (inversion hn hs ht).trans (congrArg Inv.inv he)
  have h₁ : c ≤ a*c := le_mul_of_one_le_left hc'.le ha
  have h₂ : a*c ≤ c^2 := by rw [sq];gcongr
  obtain ⟨hl,hh⟩ := First.center_bounds hn hc hn2 h₁ h₂
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast (show (1:ℤ) ≤ a from ha)
  have hcr : (16:ℝ) ≤ c := by exact_mod_cast hc
  obtain ⟨hA,hB,hprod,hlo,hhi⟩ := balance (a:=(a:ℝ)) (c:=(c:ℝ)) (n:=(n:ℝ))
    (d:=(d:ℝ)) (x:=(x:ℝ)) (z:=(z:ℝ)) ha' (by exact_mod_cast hac)
    (by exact_mod_cast hcd) (by exact_mod_cast hn) (by exact_mod_cast hnc) hcr
    (by exact_mod_cast hx) (by exact_mod_cast hz) (by exact_mod_cast hx')
    (by exact_mod_cast hz') (by rw [ht,Int.cast_mul]) ht'
  obtain ⟨h₀,hm,hmi,hp,hq⟩ := scaled hcr hl hh hi.lower hi.upper hprod hlo hhi
  dsimp only
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans ht.symm) with h|h
  · rw [h,he]
    exact ⟨h₀,hm,hmi,hA,hp⟩
  · rw [h,he',inv_inv,mul_neg,sub_neg_eq_add]
    exact ⟨inv_ne_zero h₀,hmi,hm,hB,hq⟩

end Dn.Anchor
end
end

/-! Source module Dn.DirectInt -/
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
    (M : α → β → ℤ) (w : β → ℝ) (P : α → R₂) (i j : ℕ) (u v N D : ℝ) :
    (∑ q, w q * (N * jet i j u v (∑ p, C (C (M p q)) * P p) / D)) =
      N * (∑ p, (∑ q, (M p q:ℝ) * w q) * jet i j u v (P p)) / D := by
  simp only [jet_sum, jet_const, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem integral {Q k A i j : ℕ} {a b c d n x y z s t : ℤ}
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hn : n ≠ 0) (hnc : |n| < c)
    (hx : x^2=a*d+n) (hy : y^2=b*d+n) (hz : z^2=c*d+n)
    (hs : s^2=a*c+n) (ht : t^2=b*c+n) (hk : 0<k) (hij : i+j ≤ 4*k)
    (P : Idx Q → R₂) (hd : ∀ i, (P i).natDegree ≤ A)
    (hd' : ∀ i j, ((P i).coeff j).natDegree ≤ A)
    (ho : ∀ j : Row Q, HasOrder X (100*k) (translate (RingHom.id ℤ) 1 1
      (∑ i, C (C (Anchor.matrix a b c n i j)) * P i))) :
    IntegralFamily (a*c) (b*c) (fun U V => (n:ℝ)^(2*A) *
      (∑ p : Idx Q, (((a:ℝ)*z-x*U)^(2*p.1.val) * ((b:ℝ)*z-y*V)^(2*p.2.val)) *
        (((translate (Int.castRingHom ℝ) (u n s U) (v n t V) (P p)).coeff j).coeff i)) /
          (c:ℝ)^(40*k)) := by
  let M : Idx Q → Row Q → ℤ := Anchor.matrix a b c n
  let T (q : Row Q) := ∑ p, C (C (M p q)) * P p
  let w (U V : ℝ) (q : Row Q) :=
    Anchor.values d (Anchor.E a x z U) (Anchor.E b y z V) q
  let F (q : Row Q) (U V : ℝ) :=
    w U V q * ((n:ℝ)^(2*A) * jet i j (u n s U) (v n t V) (T q) / (c:ℝ)^(40*k))
  have hf (q : Row Q) : IntegralFamily (a*c) (b*c) (F q) := by
    have h₁ : (T q).natDegree ≤ A := by
      apply natDegree_sum_le_of_forall_le
      intro p _
      exact (natDegree_C_mul_le _ _).trans (hd p)
    have h₂ : ∀ l, ((T q).coeff l).natDegree ≤ A := by
      intro l
      unfold T
      rw [finset_sum_coeff]
      apply natDegree_sum_le_of_forall_le
      intro p _
      rw [coeff_C_mul]
      exact (natDegree_C_mul_le _ _).trans (hd' p l)
    exact (Anchor.values_integral a b c d x y z q).mul
      (jet_integral hn (by omega) hs ht hk hij (ho q) h₁ h₂)
  apply (IntegralFamily.sum univ F (fun q _ => hf q)).congr
  intro U V hu hv
  rw [Int.cast_mul] at hu hv
  dsimp only [F,T]
  rw [weighted_jets]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  rw [Anchor.matrix_eval ha hab hbc hnc.le hx hy hz hu hv p]
  rfl

end Dn.Box
end
end

/-! Source module Dn.DirectValue -/
section
/-! All four sign choices obey the same archimedean estimate. -/
noncomputable section
namespace Dn.Box
open Polynomial Sylvester Jet Finset First ConjugateInt
local notation "R₂" => (ℤ[X])[X]

variable {Q k l i j : ℕ} {a b c d n x y z s t : ℤ}

def factor (a b x y z : ℤ) (U V : ℝ) (p : Idx Q) :=
  ((a:ℝ)*z-x*U)^(2*p.1.val) * ((b:ℝ)*z-y*V)^(2*p.2.val)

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

theorem factor_bound {U V u v : ℝ} (hc : 1 ≤ (c:ℝ))
    (hu : |((a:ℝ)*z-x*U)*u^i| ≤ (c:ℝ)^8) (hv : |((b:ℝ)*z-y*V)*v^j| ≤ (c:ℝ)^8)
    (p : Idx Q) :
    |factor a b x y z U V p * u^(2*i*p.1.val) * v^(2*j*p.2.val)| ≤ (c:ℝ)^(32*Q) := by
  have he (r : ℝ) (i : ℕ) (p : Fin (Q+1)) :
      r^(2*i*p.val) = (r^i)^(2*p.val) := by rw [← pow_mul]; ring_nf
  rw [factor,he u,he v,mul_right_comm _ _ ((u^i)^(2*p.1.val)),←mul_pow,mul_assoc,
    ←mul_pow,abs_mul,abs_pow,abs_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu _) (pow_le_pow_left₀
    (abs_nonneg _) hv _) (by positivity) (pow_nonneg (by positivity) _)).trans (by
      rw [← pow_mul,← pow_mul,← pow_add]
      exact pow_le_pow_right₀ hc (by omega))

end Dn.Box
end
end

/-! Source module Dn.DirectVanish -/
section
/-! The four conjugate jets are simultaneously small after the arithmetic
normalization. A trace of squares forces all four to vanish. -/
noncomputable section
namespace Dn.Box
open Polynomial Sylvester Jet Finset First ConjugateInt
local notation "R₂" => (ℤ[X])[X]

structure Roots (n : ℤ) (p : Quad) where
  x : ℤ
  y : ℤ
  z : ℤ
  s : ℤ
  t : ℤ
  hx : x^2=p.a*p.d+n
  hy : y^2=p.b*p.d+n
  hz : z^2=p.c*p.d+n
  hs : s^2=p.a*p.c+n
  ht : t^2=p.b*p.c+n
  px : 0 ≤ x
  py : 0 ≤ y
  pz : 0 ≤ z
  ps : 0 ≤ s
  pt : 0 ≤ t

variable {Q k l i j : ℕ} {n : ℤ} {p : Quad}

theorem roots (hv : Valid n p) : Nonempty (Roots n p) := by
  have root {m : ℤ} (h : Square m) : ∃ t : ℤ, 0 ≤ t ∧ t^2 = m := by
    obtain ⟨t,rfl⟩ := h
    exact ⟨|t|,abs_nonneg _,sq_abs _⟩
  obtain ⟨x,px,hx⟩ := root hv.sad
  obtain ⟨y,py,hy⟩ := root hv.sbd
  obtain ⟨z,pz,hz⟩ := root hv.scd
  obtain ⟨s,ps,hs⟩ := root hv.sac
  obtain ⟨t,pt,ht⟩ := root hv.sbc
  exact ⟨⟨x,y,z,s,t,hx,hy,hz,hs,ht,px,py,pz,ps,pt⟩⟩

def Cheap (n c : ℤ) (N Q A k l : ℕ) : Prop :=
  |(n:ℝ)|^(2*(A+k)) * ((N:ℝ) * (l * ((c:ℝ)^(32*Q)*(c:ℝ)^(18*k)*2^(A+2*k)))) /
    (c:ℝ)^(40*k) < 1/10

theorem small_value (r : Roots n p) (hv : Valid n p) (hn : n ≠ 0)
    (hnc : |n| < p.c) (hc : 16 ≤ p.c) (hn2 : |n|^2 ≤ p.c)
    (hi : Near p.c p.d (center n (p.a*p.c)) i)
    (hj : Near p.c p.d (center n (p.b*p.c)) j)
    (P : Idx Q → R₂) (hl : ∀ t, Bound (P t) k l)
    (hcost : Cheap n p.c (Fintype.card (Idx Q)) Q (2*(i+j)*Q) k l)
    {d f : ℕ} (hdf : d+f ≤ 4*k) (U V : ℝ)
    (hU : U^2 = ((p.a*p.c:ℤ):ℝ)) (hV : V^2 = ((p.b*p.c:ℤ):ℝ)) :
    |(n:ℝ)^(2*(2*(i+j)*Q+k)) * (∑ t, factor p.a p.b r.x r.y r.z U V t *
      jet d f (u n r.s U) (v n r.t V) (shifted i j P t)) / (p.c:ℝ)^(40*k)| < 1/10 := by
  obtain ⟨hu,hu',hu'',_,hu₀⟩ := Anchor.arch hv.pos (hv.ab.trans hv.bc) hv.cd hn hnc
    hc hn2 r.hx r.hz r.hs r.px r.pz r.ps hi hU
  obtain ⟨hv₁,hv',hv'',_,hv₀⟩ := Anchor.arch (hv.pos.trans hv.ab) hv.bc hv.cd hn hnc
    hc hn2 r.hy r.hz r.ht r.py r.pz r.pt hj hV
  have hc' : (1:ℝ) ≤ p.c := by exact_mod_cast (show 1 ≤ p.c by omega)
  have hc₀ : (0:ℝ) ≤ p.c := by linarith
  rw [abs_div,abs_mul,abs_pow,abs_of_nonneg (pow_nonneg hc₀ _)]
  apply lt_of_le_of_lt _ hcost
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact sum_le_sum fun t _ => jet_bound hc' hu hv₁ hu' hu'' hv' hv'' hdf
    (exponents i j t) (hl t) (factor_bound hc' hu₀ hv₀ t)

end Dn.Box
end
end

/-! Source module Dn.DirectEnd -/
section
/-! Contradiction at a single sufficiently large point. -/
noncomputable section
namespace Dn.Box
open Polynomial Sylvester Jet Finset First ConjugateInt
local notation "R₂" => (ℤ[X])[X]

variable {Q k l i j : ℕ} {n : ℤ} {p : Quad}

theorem vanishing (r : Roots n p) (hv : Valid n p) (hn : n ≠ 0)
    (hnc : |n| < p.c) (hc : 16 ≤ p.c) (hn2 : |n|^2 ≤ p.c)
    (hi : Near p.c p.d (center n (p.a*p.c)) i)
    (hj : Near p.c p.d (center n (p.b*p.c)) j)
    (P : Idx Q → R₂) (hl : ∀ t, Bound (P t) k l) (hk : 0 < k)
    (hcost : Cheap n p.c (Fintype.card (Idx Q)) Q (2*(i+j)*Q) k l)
    (ho : ∀ w : Row Q, HasOrder X (100*k) (translate (RingHom.id ℤ) 1 1
      (∑ t, C (C (Anchor.matrix p.a p.b p.c n t w)) * shifted i j P t))) :
    ∃ e : Idx Q → ℝ, (∀ t, e t ≠ 0) ∧
      HasOrder X (4*k) (∑ t, C (C (e t)) * translate (Int.castRingHom ℝ)
        (center n (p.a*p.c)) (center n (p.b*p.c)) (shifted i j P t)) := by
  let U := Real.sqrt ((p.a*p.c:ℤ):ℝ)
  let V := Real.sqrt ((p.b*p.c:ℤ):ℝ)
  have ha := hv.pos
  have hb := ha.trans hv.ab
  have hc' := hb.trans hv.bc
  have hU : U^2 = ((p.a*p.c:ℤ):ℝ) := Real.sq_sqrt (by positivity)
  have hV : V^2 = ((p.b*p.c:ℤ):ℝ) := Real.sq_sqrt (by positivity)
  have he (A s : ℤ) (hs : s^2=A+n) (hp : 0 ≤ s) :
      u n s (Real.sqrt A) = center n A := by
    rw [u,center,← hs,Int.cast_pow,Real.sqrt_sq (by exact_mod_cast hp)]
  have he₁ : u n r.s U = center n (p.a*p.c) := he _ _ r.hs r.ps
  have he₂ : v n r.t V = center n (p.b*p.c) := he _ _ r.ht r.pt
  let e : Idx Q → ℝ := factor p.a p.b r.x r.y r.z U V
  have h₁ := Anchor.arch hv.pos (hv.ab.trans hv.bc) hv.cd hn hnc hc hn2
    r.hx r.hz r.hs r.px r.pz r.ps hi hU
  have h₂ := Anchor.arch hb hv.bc hv.cd hn hnc hc hn2
    r.hy r.hz r.ht r.py r.pz r.pt hj hV
  refine ⟨e,fun t => mul_ne_zero (pow_ne_zero _ h₁.2.2.2.1) (pow_ne_zero _ h₂.2.2.2.1),?_⟩
  apply hasOrder_iff_coeff.mpr
  intro d f hdf
  have hd := shifted_bound P hl i j
  have hi' := integral ha hv.ab hv.bc hn hnc r.hx r.hy r.hz r.hs r.ht hk hdf.le
    (shifted i j P) (fun t => (hd t).outer) (fun t => (hd t).inner) ho
  have hz := hi'.zero_of_small (small_value r hv hn hnc hc hn2 hi hj P hl hcost hdf.le)
    U V hU hV
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hc₀ : (p.c:ℝ) ≠ 0 := by positivity
  rw [_root_.div_eq_zero_iff, mul_eq_zero] at hz
  have hz' := (hz.resolve_right (pow_ne_zero _ hc₀)).resolve_left (pow_ne_zero _ hn')
  rw [he₁,he₂] at hz'
  simp only [finset_sum_coeff,coeff_C_mul]
  exact hz'

end Dn.Box
end
end

/-! Source module Dn.Grid -/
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

lemma zero_value {s : Columns} (h : ∀ i, s.L i=0) (x y : ℝ) :
    s.value x y = 0 := by
  unfold Columns.value translatedSum
  simp only [h,←tr_eq,map_zero,mul_zero,Finset.sum_const_zero]

end Dn.Box
end
end

/-! Source module Dn.DirectionAux -/
section
/-! The auxiliary family for the direction argument. All retained
columns are active, and their exponents inherit the lattice separation
before any multiplicity estimate is used. -/
noncomputable section
namespace Dn.Box
open Polynomial Sylvester Jet Euler First
local notation "R₂" => (ℤ[X])[X]

theorem direction_columns {Q i j k l L : ℕ} {x y : ℝ} (hg : L*k < min i j)
    (P : Idx Q → R₂) (e : Idx Q → ℝ) (hne : ∃ t, P t ≠ 0) (he : ∀ t, e t ≠ 0)
    (hl : ∀ t, Bound (P t) k l)
    (hh : HasOrder X (4*k) (∑ t, C (C (e t)) * translate (Int.castRingHom ℝ) x y
      (shifted i j P t))) :
    ∃ t : Columns, Curve.Sparse t (Fintype.card (Idx Q)) k (2*(i+j)*Q) l L ∧
      (∀ j, t.L j ≠ 0) ∧ HasOrder X (4*k) (t.value x y) := by
  let f := (Fintype.equivFin (Idx Q)).symm
  let s : Columns := ⟨_,P ∘ f,fun r => 2*i*(f r).1.val,fun r => 2*j*(f r).2.val,e ∘ f⟩
  have hv : (∑ t, C (C (e t)) * translate (Int.castRingHom ℝ) x y
      (shifted i j P t)) = s.value x y := by
    rw [←f.sum_comp,Columns.value,translatedSum]
    simp only [shifted,←tr_eq,map_mul,map_pow,tr_x,tr_y]
    rfl
  have hne' : ∃ r, s.L r ≠ 0 := by
    obtain ⟨t,ht⟩ := hne
    refine ⟨f.symm t,?_⟩
    change P (f (f.symm t)) ≠ 0
    rwa [f.apply_symm_apply]
  obtain ⟨t,z,hN,hv₀,hz,ht,⟨r,_⟩,g,hg',hp,ha,hb,he'⟩ :=
    s.partition_by (fun p _ _ _ => p=0) hne'
  rw [hv,hv₀,Dn.Box.zero_value hz,add_zero] at hh
  refine ⟨t,⟨hN,⟨r,ht r⟩,?_,?_,?_,?_⟩,ht,hh⟩
  · intro j
    rw [he']
    exact he _
  · intro j
    rw [hp]
    exact hl _
  · intro j'
    rw [ha,hb]
    exact Dn.Box.grid_size i j (f (g j'))
  · intro u v huv
    rw [ha,hb,ha,hb]
    exact Dn.Box.grid_gap hg (f.injective.ne (hg'.ne huv))

theorem direction_aux {n : ℤ} {p : Quad} (hv : Valid n p) (hn : n ≠ 0)
    {Q i j k L B D : ℕ} (hQ : 10^8 ≤ Q)
    (hi : Near p.c p.d (center n (p.a*p.c)) i)
    (hj : Near p.c p.d (center n (p.b*p.c)) j)
    (hc : n^4+|n| < p.c) (hc₁ : 16 ≤ p.c) (hn₂ : |n|^2 ≤ p.c) (hg : L*k < min i j)
    (hb : Curve.Budget (Fintype.card (Idx Q)) k (2*(i+j)*Q)
      (height (Fintype.card (Idx Q)) p.c.toNat Q (2*(i+j)*Q) k) L B D)
    (hcost : Cheap n p.c (Fintype.card (Idx Q)) Q (2*(i+j)*Q) k
      (height (Fintype.card (Idx Q)) p.c.toNat Q (2*(i+j)*Q) k)) :
    ∃ t : Columns, Curve.Sparse t (Fintype.card (Idx Q)) k (2*(i+j)*Q)
      (height (Fintype.card (Idx Q)) p.c.toNat Q (2*(i+j)*Q) k) L ∧
      (∀ j, t.L j ≠ 0) ∧
      HasOrder X (4*k) (t.value (center n (p.a*p.c)) (center n (p.b*p.c))) := by
  obtain ⟨r⟩ := roots hv
  have hnc : |n| < p.c := by nlinarith [sq_nonneg (n^2)]
  have he : (↑(p.c.toNat^(100*Q)):ℤ) = p.c^(100*Q) := by
    rw [Int.natCast_pow,Int.toNat_of_nonneg (by omega)]
  have hH : 1 ≤ p.c.toNat^(100*Q) := Nat.one_le_pow _ _ (by omega)
  obtain ⟨P,hne,hl,ho⟩ := select hQ hb.scale hH
    (fun p => 2*i*p.1.val) (fun p => 2*j*p.2.val) (exponents i j)
    (Anchor.matrix p.a p.b p.c n)
    (fun u v => by rw [he]; exact Anchor.matrix_bound hv.pos hv.ab hv.bc hnc.le u v)
  obtain ⟨e,he',hh⟩ := vanishing r hv hn hnc hc₁ hn₂ hi hj P hl hb.scale hcost ho
  exact direction_columns hg P e hne he' hl hh

end Dn.Box
end
end

/-! Source module Dn.IndependentCenters -/
section
/-!
For independent initial logarithmic levels, the two Pell centers give
distinct limiting weights to distinct monomials. On a fixed degree box
this separates all the weights uniformly, so the largest supported
monomial prevents cancellation for a small polynomial.
-/
noncomputable section
namespace Dn.Second
open Direction Filter Topology Polynomial Sylvester First
local notation "R₂" => (ℤ[X])[X]

private lemma center_bracket {n r : ℤ} (hn : n ≠ 0) (hr : |n| < r) :
    (r:ℝ) ≤ |center n r| * |(n:ℝ)| ∧ |center n r| * |(n:ℝ)| ≤ 6*(r:ℝ) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hr' : (0:ℝ) ≤ r := by exact_mod_cast (abs_nonneg n).trans hr.le
  have hs : (0:ℝ) ≤ (r:ℝ)+n := by
    exact_mod_cast (show 0 ≤ r+n by have := neg_le_abs n;omega)
  have hnr : (n:ℝ) ≤ r := by exact_mod_cast (le_abs_self n).trans hr.le
  rw [←abs_mul,center,div_mul_cancel₀ _ hn',Int.cast_add,abs_of_nonneg (sq_nonneg _)]
  have he := Real.sq_sqrt hr'
  have hf := Real.sq_sqrt hs
  constructor
  · nlinarith only [he,sq_nonneg (Real.sqrt ((r:ℝ)+n)),
      mul_nonneg (Real.sqrt_nonneg ((r:ℝ)+n)) (Real.sqrt_nonneg (r:ℝ))]
  · nlinarith only [he,hf,hnr,sq_nonneg (Real.sqrt ((r:ℝ)+n)-Real.sqrt (r:ℝ))]

private theorem center_level {n : ℤ} {R : Seq} {x : ℝ} {h : ℕ → ℝ}
    (hn : n ≠ 0) (hh : Tendsto h atTop atTop) (hl : Level h R x)
    (hr : ∀ᶠ i in atTop, |n| < R i) :
    (∀ᶠ i in atTop, center n (R i) ≠ 0) ∧
    Tendsto (fun i => Real.log |center n (R i)| / h i) atTop (𝓝 x) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hp : ∀ᶠ i in atTop, center n (R i) ≠ 0 := by
    filter_upwards [hr,hl.1] with i hi hi'
    intro he
    have hu := (center_bracket hn hi).1
    rw [he,abs_zero,zero_mul] at hu
    exact (show (0:ℝ)<R i by exact_mod_cast hi').not_le hu
  refine ⟨hp,?_⟩
  have h₀ := (tendsto_const_nhds (x:=Real.log |(n:ℝ)|)).div_atTop hh
  have h₆ := (tendsto_const_nhds (x:=Real.log 6)).div_atTop hh
  have hl₀ := hl.2.sub h₀
  have hl₆ := (h₆.add hl.2).sub h₀
  rw [sub_zero] at hl₀
  rw [zero_add,sub_zero] at hl₆
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl₀ hl₆
  · filter_upwards [hr,hl.1,hp,hh.eventually (eventually_gt_atTop 0)] with i hi hi' hne hh'
    have hpos : (0:ℝ)<R i := by exact_mod_cast hi'
    have h := Real.log_le_log hpos (center_bracket hn hi).1
    rw [Real.log_mul (abs_ne_zero.mpr hne) (abs_ne_zero.mpr hn')] at h
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [h]) hh'.le
  · filter_upwards [hr,hl.1,hp,hh.eventually (eventually_gt_atTop 0)] with i hi hi' hne hh'
    have hpos : (0:ℝ)<R i := by exact_mod_cast hi'
    have h := Real.log_le_log (mul_pos (abs_pos.mpr hne) (abs_pos.mpr hn'))
      (center_bracket hn hi).2
    rw [Real.log_mul (abs_ne_zero.mpr hne) (abs_ne_zero.mpr hn'),
      Real.log_mul (by norm_num) hpos.ne'] at h
    rw [←add_div,←sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [h]) hh'.le

private def weight (p : Point) (u : ℕ × ℕ) : ℝ :=
  u.1*(p.x+p.z) + u.2*(p.y+p.z)

private theorem weight_inj {p : Point} (hi : Indep p) : Function.Injective (weight p) := by
  intro u v he
  let a := (u.1:ℤ)-v.1
  let b := (u.2:ℤ)-v.2
  have hh : dot ⟨a,b,a+b⟩ p = 0 := by
    unfold dot a b
    push_cast
    unfold weight at he
    linear_combination he
  obtain ⟨ha,hb,_⟩ := (eq_zeroVec_iff _).mp (hi _ hh)
  change (u.1:ℤ)-v.1=0 at ha
  change (u.2:ℤ)-v.2=0 at hb
  exact Prod.ext (by omega) (by omega)

private def mono (x y : ℝ) (u : ℕ × ℕ) := |x|^u.1 * |y|^u.2

private lemma mono_pos {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (u : ℕ × ℕ) :
    0 < mono x y u :=
  mul_pos (pow_pos (abs_pos.mpr hx) _) (pow_pos (abs_pos.mpr hy) _)

private lemma mono_limit {x y h : ℕ → ℝ} {p : Point}
    (hx : (∀ᶠ i in atTop, x i ≠ 0) ∧ Tendsto (fun i => Real.log |x i| / h i) atTop (𝓝 (p.x+p.z)))
    (hy : (∀ᶠ i in atTop, y i ≠ 0) ∧ Tendsto (fun i => Real.log |y i| / h i) atTop (𝓝 (p.y+p.z)))
    (u : ℕ × ℕ) :
    Tendsto (fun i => Real.log (mono (x i) (y i) u) / h i) atTop (𝓝 (weight p u)) := by
  apply ((hx.2.const_mul (u.1:ℝ)).add (hy.2.const_mul (u.2:ℝ))).congr'
  filter_upwards [hx.1,hy.1] with i hi hj
  rw [mono,Real.log_mul (pow_ne_zero _ (abs_ne_zero.mpr hi))
    (pow_ne_zero _ (abs_ne_zero.mpr hj)),Real.log_pow,Real.log_pow,add_div,
    mul_div_assoc,mul_div_assoc]

private lemma compare_log {x y c : ℝ} {D B R : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hl : 0 < Real.log c) (hr : 0 < R)
    (ht : (D:ℝ) < R*(Real.log y / Real.log c - Real.log x / Real.log c))
    (hb : (B:ℝ)^R ≤ c) : (B:ℝ)^D * x ≤ y := by
  have hh : c^D * x^R ≤ y^R := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
    rw [←sub_div,←mul_div_assoc,lt_div_iff₀ hl] at ht
    linarith only [ht]
  apply (pow_le_pow_iff_left₀ (by positivity) hy.le hr.ne').mp
  rw [mul_pow,←pow_mul,Nat.mul_comm D R,pow_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb D)
    (by positivity)).trans hh

private theorem compare_pair {h c : ℕ → ℝ} {x y : ℕ → ℝ} {u v : ℝ}
    (hc : ∀ᶠ i in atTop, 0<c i) (hh : ∀ᶠ i in atTop, h i = Real.log (c i))
    (ht : Tendsto h atTop atTop)
    (hp : ∀ᶠ i in atTop, 0<x i ∧ 0<y i)
    (hx : Tendsto (fun i => Real.log (x i) / h i) atTop (𝓝 u))
    (hy : Tendsto (fun i => Real.log (y i) / h i) atTop (𝓝 v))
    (D : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ i in atTop, u < v →
      ∀ B : ℕ, (B:ℝ)^R ≤ c i → (B:ℝ)^D * x i ≤ y i := by
  by_cases huv : u < v
  · have hs : Tendsto (fun R : ℕ => (R:ℝ)*(v-u)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr huv)
    filter_upwards [hs.eventually (eventually_gt_atTop (D:ℝ)),eventually_gt_atTop 0] with R hR hR'
    have hgap := ((hy.sub hx).const_mul (R:ℝ)).eventually_const_lt hR
    filter_upwards [hc,hh,ht.eventually (eventually_gt_atTop 0),hp,hgap]
      with i hi he hpos hw hgap'
    intro _ B hb
    rw [he] at hpos hgap'
    exact compare_log hw.1 hw.2 hi hpos hR' hgap' hb
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ huv' => (huv huv').elim

private theorem support_range {F : R₂} {D h : ℕ} (hb : Jet.Bound F D h)
    {u : ℕ × ℕ} (hu : u ∈ bsupport F) : u ∈ Set.Iic (D,D) := by
  have hh := mem_bsupport.mp hu
  have h₂ : F.coeff u.2 ≠ 0 := fun h => hh (by rw [h,coeff_zero])
  exact ⟨(le_natDegree_of_ne_zero hh).trans (hb.inner _),
    (le_natDegree_of_ne_zero h₂).trans hb.outer⟩

/-- At the two centers, no nonzero polynomial in a fixed degree box
can vanish if its coefficient height is small enough relative to c.
The bound is uniform over all polynomials and integer bases B. -/
theorem independent_centers {n : ℤ} (hn : n ≠ 0) {s : ℕ → Quad} (he : Escape n s)
    {p : Point} (hl : Limits s p) (hi : Indep p) (D : ℕ) :
    ∃ R : ℕ, ∀ᶠ i in atTop, ∀ (F : R₂) (B : ℕ), F ≠ 0 → Jet.Bound F D (B^D) →
      (B:ℝ)^R ≤ (s i).c →
      (graphHom (C (center n ((s i).b*(s i).c))) F).eval
        (center n ((s i).a*(s i).c)) ≠ 0 := by
  let x (i : ℕ) := center n ((s i).a*(s i).c)
  let y (i : ℕ) := center n ((s i).b*(s i).c)
  let c (i : ℕ) := ((s i).c:ℝ)
  let m (u : ℕ × ℕ) (i : ℕ) := mono (x i) (y i) u
  have hc : ∀ᶠ i in atTop, 0<c i := by
    refine Eventually.of_forall fun i => ?_
    unfold c
    exact_mod_cast (show 0<(s i).c by have := (he.valid i).c_three; omega)
  have ht := height_top he
  have hx : (∀ᶠ i in atTop, x i ≠ 0) ∧
      Tendsto (fun i => Real.log |x i| / H s i) atTop (𝓝 (p.x+p.z)) := by
    apply center_level hn ht (hl.a.mul hl.c)
    filter_upwards [he.c_top.eventually (eventually_gt_atTop |n|)] with i hi'
    exact hi'.trans_le (le_mul_of_one_le_left ((abs_nonneg _).trans hi'.le) (he.valid i).pos)
  have hy : (∀ᶠ i in atTop, y i ≠ 0) ∧
      Tendsto (fun i => Real.log |y i| / H s i) atTop (𝓝 (p.y+p.z)) := by
    apply center_level hn ht (hl.b.mul hl.c)
    filter_upwards [he.c_top.eventually (eventually_gt_atTop |n|)] with i hi'
    exact hi'.trans_le (le_mul_of_one_le_left ((abs_nonneg _).trans hi'.le)
      ((he.valid i).pos.trans (he.valid i).ab))
  let I := Set.Iic (D,D)
  have hI : I.Finite := Set.finite_Iic _
  let sep (R i : ℕ) (u v : ℕ × ℕ) := weight p u < weight p v →
    ∀ B : ℕ, (B:ℝ)^R ≤ c i → (B:ℝ)^D * m u i ≤ m v i
  have hR : ∀ᶠ R : ℕ in atTop, ∀ u ∈ I, ∀ v ∈ I, ∀ᶠ i in atTop, sep R i u v := by
    refine (eventually_all_finite hI).mpr fun u _ =>
      (eventually_all_finite hI).mpr fun v _ => ?_
    exact compare_pair hc (Eventually.of_forall fun _ => rfl) ht
      ((hx.1.and hy.1).mono fun _ h => ⟨mono_pos h.1 h.2 u,mono_pos h.1 h.2 v⟩)
      (mono_limit hx hy u) (mono_limit hx hy v) D
  obtain ⟨R,hsep⟩ := hR.exists
  have hall : ∀ᶠ i in atTop, ∀ u ∈ I, ∀ v ∈ I, sep R i u v :=
    (eventually_all_finite hI).mpr fun u hu => (eventually_all_finite hI).mpr (hsep u hu)
  refine ⟨R,?_⟩
  filter_upwards [hall,hx.1,hy.1] with i hgap hx' hy'
  intro F B hf hb hc'
  obtain ⟨v,hv,hv'⟩ := Finset.exists_max_image (bsupport F) (weight p)
    (bsupport_nonempty_iff.mpr hf)
  apply dominant_pair_le (B:=(B:ℝ)^D) (by exact_mod_cast hb.size) hx' hy'
    (mem_bsupport.mp hv)
  intro k l hkl hne
  have hm : (k,l) ∈ bsupport F := mem_bsupport.mpr hkl
  have hw : weight p (k,l) < weight p v :=
    lt_of_le_of_ne (hv' _ hm) ((weight_inj hi).ne hne)
  exact hgap (k,l) (support_range hb hm) v (support_range hb hv) hw B hc'

end Dn.Second
end
end

/-! Source module Dn.DirectionCurve -/
section
/-! A bounded-degree relation with height below any prescribed power
of c. Independence of the three limiting levels contradicts this
relation before any restriction to the curve. -/
noncomputable section
namespace Dn.Second
open Direction Box Filter Polynomial Sylvester Jet Curve First
local notation "R₂" => (ℤ[X])[X]

def left (n : ℤ) (q : Quad) := center n (q.a*q.c)
def right (n : ℤ) (q : Quad) := center n (q.b*q.c)

structure ArrayData (n : ℤ) (q : Quad) (D B : ℕ) where
  N : ℕ
  k : ℕ
  A : ℕ
  l : ℕ
  L : ℕ
  t : Columns
  large : n^4+|n| < q.c
  center_size : (B:ℝ)^(32*D^2) < min |left n q| |right n q| - 1
  bd : Budget N k A l L B D
  sparse : Sparse t N k A l L
  nz : ∀ j, t.L j ≠ 0
  ord : HasOrder X (4*k) (t.value (left n q) (right n q))

theorem arrays {n : ℤ} (hn : n ≠ 0) {s : ℕ → Quad} (he : Escape n s) :
    ∃ D : ℕ, ∀ R : ℕ, ∀ᶠ m in atTop, ∃ B : ℕ, (B:ℝ)^R ≤ (s m).c ∧
      Nonempty (ArrayData n (s m) D B) := by
  let Q : ℕ := 10^8
  obtain ⟨D,h⟩ := direction_scales hn he Q (Fintype.card (Idx Q)) Fintype.card_pos
  refine ⟨D,fun R => ?_⟩
  filter_upwards [h R] with m hm
  obtain ⟨i,j,k,L,B,hi,hj,hc,h₁,h₂,hg,hb,hxy,hcost,hr⟩ := hm
  obtain ⟨t,hs,hz,ho⟩ := direction_aux (he.valid m) hn (Q:=Q) le_rfl
    hi hj hc h₁ h₂ hg hb hcost
  exact ⟨B,hr,⟨⟨_,_,_,_,_,t,hc,hxy,hb,hs,hz,ho⟩⟩⟩

structure Component (n : ℤ) (p : Quad) (D B : ℕ) where
  F : R₂
  prime : Irreducible F
  pos : 0 < F.natDegree
  size : Bound F D (B^D)
  zero : (graphHom (C (right n p)) F).eval (left n p) = 0
  smooth : (graphHom (C (right n p)) F.derivative).eval (left n p) ≠ 0

variable {n : ℤ} {s : ℕ → Quad} {p : Quad} {D B : ℕ}

theorem ArrayData.big (a : ArrayData n p D B) :
    1 < |left n p| ∧ 1 < |right n p| ∧
    (B:ℝ)^D < min |left n p| |right n p| := by
  have hb : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by have := a.bd.positive; omega)
  have hh : (B:ℝ)^D ≤ (B:ℝ)^(32*D^2) := pow_le_pow_right₀ hb (by nlinarith)
  have h := a.center_size
  have h' := one_le_pow₀ (n:=D) hb
  have := min_le_left |left n p| |right n p|
  have := min_le_right |left n p| |right n p|
  exact ⟨by linarith, by linarith, by linarith⟩

theorem component (a : ArrayData n p D B) : Nonempty (Component n p D B) := by
  obtain ⟨hl,hr,_⟩ := a.big
  have hx : (B:ℝ)^(32*D^2) < |left n p|-1 :=
    a.center_size.trans_le (sub_le_sub_right (min_le_left _ _) 1)
  obtain ⟨f⟩ := extract_curve a.bd a.sparse a.nz (abs_pos.mp (zero_lt_one.trans hl))
    (abs_pos.mp (zero_lt_one.trans hr)) a.ord
  have hD : 1 ≤ D := by have := a.bd.degree; omega
  have hB : (2:ℝ) ≤ B := by exact_mod_cast a.bd.positive
  obtain ⟨i,_,ht,hpos,hd,hh,hz,hs⟩ :=
    select_smooth f.P f.t f.r hD hB hx f.prime f.ord (fun i => by exact_mod_cast f.norm i) f.budget
  exact ⟨⟨f.P i,f.prime i,hpos,⟨hd,fun j => (f.inner i j).trans ht,by exact_mod_cast hh⟩,hz,hs⟩⟩

theorem no_independent (hn : n ≠ 0) (he : Escape n s)
    {w : Point} (hl : Limits s w) (hi : Indep w) : False := by
  obtain ⟨D,h⟩ := arrays hn he
  obtain ⟨R,hr⟩ := independent_centers hn he hl hi D
  obtain ⟨i,⟨B,hB,⟨a⟩⟩,hnz⟩ := ((h R).and hr).exists
  obtain ⟨f⟩ := component a
  exact hnz f.F B f.prime.ne_zero f.size hB f.zero

end Dn.Second
end
end

/-! Source module Dn.DirectionRestriction -/
section
/-! A second array can test an externally specified smooth component.
There is no requirement that the component divide the determinant of
the testing array, or that its degree equal the testing degree. -/
noncomputable section
namespace Dn.Second
open Direction Box Filter Polynomial Sylvester Jet Curve First
local notation "R₂" => (ℤ[X])[X]

variable {n : ℤ} {s : ℕ → Quad} {p : Quad} {D B d b : ℕ}

theorem test_relation (hv : Valid n p) (hn : n ≠ 0)
    (a : ArrayData n p D B) (hd : d ≤ D) (hb : b ≤ B)
    (f : Component n p d b) : False := by
  obtain ⟨hl,hr,hu⟩ := a.big
  have hb₀ : 2 ≤ B := a.bd.positive
  have hh : Bound f.F D (B^D) := f.size.mono hd
    ((Nat.pow_le_pow_left hb d).trans (Nat.pow_le_pow_right (by omega) hd))
  have hs : (bheight f.F:ℝ) < min |left n p| |right n p| :=
    lt_of_le_of_lt (by exact_mod_cast hh.size) hu
  obtain ⟨t,z,hN,hz,hl',⟨j,hj⟩,htb,hta,hg,ho⟩ :=
    sparse_restriction a.bd a.sparse f.prime.ne_zero f.smooth a.ord
  have hnd := nondivides_of_gap f.prime hh htb hta hg hl' hv hn a.large
    rfl rfl hl hr hs f.zero f.smooth
  have hsize := a.bd.size
  have hnk : a.N ≤ a.k := by nlinarith
  have hmin := finite_height t z f.prime f.pos hl (abs_pos.mp (zero_lt_one.trans hr))
    f.zero f.smooth ho hz j hj (show a.k+t.N ≤ 3*a.k+1 by omega) hh htb hta
    (one_le_pow₀ (by omega)) (Nat.mul_pos (by positivity) a.bd.coeff) hnd
  have he := a.bd.small _ hN
  have he' : (expense t.N D (B^D) a.k (2^(8*a.k)*a.l) a.A : ℝ) <
      ((B:ℝ)^(32*D^2))^a.k := by exact_mod_cast he
  have hx : (B:ℝ)^(32*D^2) < |left n p|-1 :=
    a.center_size.trans_le (sub_le_sub_right (min_le_left _ _) 1)
  exact he'.not_le ((pow_le_pow_left₀ (by positivity) hx.le a.k).trans hmin)

theorem small_relations (hn : n ≠ 0) (he : Escape n s) :
    ∃ d : ℕ, ∀ R : ℕ, ∀ᶠ i in atTop, ∃ b : ℕ,
      (b:ℝ)^R ≤ (s i).c ∧ Nonempty (Component n (s i) d b) := by
  obtain ⟨d,h⟩ := arrays hn he
  refine ⟨d,fun R => ?_⟩
  filter_upwards [h R] with i hi
  obtain ⟨b,hb,⟨a⟩⟩ := hi
  exact ⟨b,hb,component a⟩

end Dn.Second
end
end

/-! Source module Dn.DirectionLower -/
section
/-! A choice of the height base bounded from below by a fixed fractional
power of c. The exponent is uniform along the escaping sequence. -/
namespace Dn.Box
open First Filter

private theorem base_lower (B D q : ℕ) :
    ∃ K : ℕ, ∀ c k : ℕ, K ≤ c → K ≤ k →
      ∃ W : ℕ, 1 ≤ W ∧ c ≤ W^(6*(32*D^2)+3) ∧ c^q ≤ W^k ∧ ((B*W)^(32*D^2)+1)^2 < c := by
  let M := 32*D^2
  let R := 6*M+3
  let b := B+2
  have hb : 1 < b := by unfold b; omega
  have hR : 0 < R := by unfold R; omega
  have hbase : 1 < b^R := hb.trans_le (Nat.le_self_pow hR.ne' _)
  refine ⟨b^R + R*q,?_⟩
  intro c k hc hk
  obtain ⟨t,ht,ht'⟩ := exists_nat_pow_near (show 1 ≤ c by omega) hbase
  have ht₀ : 1 ≤ t := by
    by_contra ht₀
    rw [show t = 0 by omega, zero_add, pow_one] at ht'
    omega
  let W := b^(t+1)
  have hW : 1 ≤ W := Nat.one_le_pow _ _ (by omega)
  have hh : c ≤ W^R := by
    unfold W
    rw [← pow_mul,mul_comm,pow_mul]
    exact ht'.le
  refine ⟨W,hW,hh,?_,?_⟩
  · apply (Nat.pow_le_pow_left hh q).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hW (by omega)
  · have hu : B*W ≤ b^(t+2) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (show B ≤ b by unfold b; omega)
    have h₁ : (B*W)^M + 1 ≤ b^((t+2)*M+1) := by
      rw [pow_succ b,pow_mul b]
      have h₂ := Nat.pow_le_pow_left hu M
      have h₃ : 1 ≤ (b^(t+2))^M := Nat.one_le_pow _ _ (by positivity)
      apply le_trans _ (Nat.mul_le_mul_left _ (show 2 ≤ b by omega))
      omega
    apply lt_of_le_of_lt (Nat.pow_le_pow_left h₁ 2)
    apply lt_of_lt_of_le _ ht
    rw [← pow_mul, ← pow_mul]
    apply Nat.pow_lt_pow_right hb
    have hh := Nat.mul_le_mul_right M (show t+2 ≤ 3*t by omega)
    unfold R
    rw [add_mul _ _ t,mul_assoc 6,mul_comm M t]
    rw [mul_assoc 3] at hh
    omega

theorem direction_lower {n : ℤ} (hn : n ≠ 0) {s : ℕ → Quad} (he : Escape n s)
    (Q N : ℕ) (hN : 0 < N) :
    ∃ D R : ℕ, N < D ∧ ∀ᶠ m in atTop, ∃ i j k L B : ℕ,
    let p := s m
    let A := 2*(i+j)*Q
    let l := height N p.c.toNat Q A k
    Near p.c p.d (center n (p.a*p.c)) i ∧ Near p.c p.d (center n (p.b*p.c)) j ∧
    n^4+|n| < p.c ∧ 16 ≤ p.c ∧ |n|^2 ≤ p.c ∧ L*k < min i j ∧
    Curve.Budget N k A l L B D ∧
    (B:ℝ)^(32*D^2) < min |center n (p.a*p.c)| |center n (p.b*p.c)| - 1 ∧
    |(n:ℝ)|^(2*(A+k)) * ((N:ℝ) * (l * ((p.c:ℝ)^(32*Q)*(p.c:ℝ)^(18*k)*2^(A+2*k)))) /
      (p.c:ℝ)^(40*k) < 1/10 ∧ (p.c:ℝ) ≤ (B:ℝ)^R := by
  let C := 960*Q+7
  obtain ⟨L,B,D,hL,hB,hD,hfit⟩ := Euler.budget_scaled N C
  refine ⟨D,6*(32*D^2)+3,by omega,?_⟩
  obtain ⟨K,hscale⟩ := base_lower B D (100*Q)
  let T := K+L+N*N+N+100*Q
  let U := K+n.natAbs^(2*(C*L+1))+2^(C*L+2)
  filter_upwards [Dn.Box.scales_eventually hn he (by omega : 0 < L) T U] with m hm
  obtain ⟨i,j,k,h,hT,hU,h₁,hc,h₂⟩ := hm
  unfold T at hT
  unfold U at hU
  have hK : K ≤ (s m).c.toNat := ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hU
  have hnc : n.natAbs^(2*(C*L+1)) ≤ (s m).c.toNat :=
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans hU
  have hpow : 2^(C*L+2) ≤ (s m).c.toNat := (Nat.le_add_left _ _).trans hU
  obtain ⟨W,hW,hWc,hw,hc'⟩ := hscale (s m).c.toNat k hK (by omega)
  let A := 2*(i+j)*Q
  let l := height N (s m).c.toNat Q A k
  have hA : A ≤ C*L*k := by
    calc
      _ ≤ 2*(480*L*k)*Q := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (h.span.trans (Nat.mul_le_mul_left _ (by omega))))
      _ = 960*Q*L*k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold C; omega))
  have hl : 1 ≤ l := by
    have hc₀ : 0 < (s m).c.toNat := by omega
    change 0 < height _ _ _ _ _
    unfold height
    positivity
  have hh := hfit W k A l hW (by omega) hA hl
    (Dn.Box.height_bound (by omega) (by unfold C; omega) hA hw)
  have hbudget : Curve.Budget N k A l L (B*W) D :=
    ⟨hB.trans (Nat.le_mul_of_pos_right _ hW), hD, by omega, by omega, hl, hL,
      fun r hr => (hh r hr).1, fun r hr => (hh r hr).2.1, fun r hr => (hh r hr).2.2⟩
  refine ⟨i,j,k,L,B*W,h.left,h.right,h₁,hc,h₂,h.gap,hbudget,
    Dn.Box.center_large hn (he.valid m) hc h₂ hc',?_,?_⟩
  · exact Dn.Box.small_real hn (by omega) (by omega) (by omega) hc hA hnc hpow
  · have hh' := hWc.trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left W
      (show 0 < B by omega)) _)
    exact_mod_cast Int.toNat_le.mp hh'

end Dn.Box
end

/-! Source module Dn.DirectionFinite -/
section
/-! A uniform exclusion for exceptional directions. At a fixed test
degree, smooth relations have to exceed a positive power of c.
The degree of the testing array is chosen after the proposed bound. -/
noncomputable section
namespace Dn.Second
open Direction Box Filter Polynomial Sylvester Jet Curve First
variable {n : ℤ} {s : ℕ → Quad}

theorem relation_lower_bound (hn : n ≠ 0) (he : Escape n s) (d : ℕ) :
    ∃ R : ℕ, ∀ᶠ i in atTop, ∀ b : ℕ, Nonempty (Component n (s i) d b) →
      ((s i).c:ℝ) < (b:ℝ)^R := by
  let Q : ℕ := 10^8+d
  have hQ : 10^8 ≤ Q := Nat.le_add_right _ _
  have hd : d ≤ Fintype.card (Idx Q) := by
    simp only [Idx,Fintype.card_prod,Fintype.card_fin]
    have : d ≤ Q := Nat.le_add_left _ _
    nlinarith
  obtain ⟨D,R,hD,h⟩ := direction_lower hn he Q (Fintype.card (Idx Q)) Fintype.card_pos
  refine ⟨R+1,?_⟩
  filter_upwards [h] with m hm
  obtain ⟨i,j,k,L,B,hi,hj,hc,h₁,h₂,hg,hb,hxy,hcost,hr⟩ := hm
  obtain ⟨t,hs,hz,ho⟩ := direction_aux (he.valid m) hn hQ
    hi hj hc h₁ h₂ hg hb hcost
  let a : ArrayData n (s m) D B := ⟨_,_,_,_,_,t,hc,hxy,hb,hs,hz,ho⟩
  rintro b ⟨f⟩
  have hlt : B < b := lt_of_not_ge (fun hu =>
    test_relation (he.valid m) hn a (hd.trans hD.le) hu f)
  have hB := hb.positive
  apply hr.trans_lt
  exact (pow_le_pow_left₀ (by positivity) (show (B:ℝ) ≤ b by exact_mod_cast hlt.le) R).trans_lt
    (pow_lt_pow_right₀ (by exact_mod_cast (show 1 < b by omega)) (Nat.lt_succ_self _))

theorem exclude_small_relations (hn : n ≠ 0) (he : Escape n s)
    (h : ∃ d : ℕ, ∀ R : ℕ, ∀ᶠ m in atTop, ∃ b : ℕ,
      (b:ℝ)^R ≤ (s m).c ∧ Nonempty (Component n (s m) d b)) : False := by
  obtain ⟨d,h⟩ := h
  obtain ⟨R,hr⟩ := relation_lower_bound hn he d
  obtain ⟨_,⟨b,hb,hf⟩,ht⟩ := ((h R).and hr).exists
  exact (ht b hf).not_le hb

end Dn.Second
end
end

/-! Source module SecondProof -/
section
/-!
Second route. This file does not use Theorem 8. The limits are normalized by
log c. This common scaling preserves the strict comparisons, steps and ties.
The persistent branch is excluded by separation of monomial weights.
A two-scale estimate on bounded-degree curves handles the two finite
branches together. It uses shared arithmetic and restriction lemmas.
-/
noncomputable section
namespace Dn.Second
open Direction Set Filter Topology

theorem normalized {a c : ℤ} (ha : 0 < a) (hc : 1 < c) (hle : a ≤ c) :
    Real.log a / Real.log c ∈ Icc (0:ℝ) 1 := by
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ a by omega)
  have hc' : 1 < (c:ℝ) := by exact_mod_cast hc
  have ht := Real.log_pos hc'
  refine ⟨div_nonneg (Real.log_nonneg ha') ht.le, (div_le_iff₀ ht).mpr ?_⟩
  rw [one_mul]
  exact Real.log_le_log (zero_lt_one.trans_le ha') (by exact_mod_cast hle)

/-- Simultaneous subsequence extraction. Both limits defining Escape
are preserved, and all three triples of roots can still be used. -/
theorem limits_subseq {n : ℤ} {s : ℕ → Quad} (h : Escape n s) :
    ∃ (φ : ℕ → ℕ) (p : Point), StrictMono φ ∧ Escape n (s ∘ φ) ∧
      Limits (s ∘ φ) p ∧ p.z = 1 := by
  let f (i : ℕ) := (Real.log (s i).a / H s i, Real.log (s i).b / H s i)
  have hi : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
  have hf : ∀ i, f i ∈ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
    intro i
    have h1 := (h.valid i).pos
    have h2 := (h.valid i).ab
    have h3 := (h.valid i).bc
    have h4 := (h.valid i).c_three
    exact ⟨normalized h1 (by omega) (by omega), normalized (by omega) (by omega) h3.le⟩
  obtain ⟨p,_,φ,hφ,ht⟩ := (hi.prod hi).tendsto_subseq hf
  have hu := hφ.tendsto_atTop
  refine ⟨φ,⟨p.1,p.2,1⟩,hφ,⟨fun i => h.valid (φ i), h.c_top.comp hu, h.ratio_top.comp hu⟩,
    ⟨⟨Eventually.of_forall fun i => (h.valid (φ i)).pos,(continuous_fst.tendsto p).comp ht⟩,
      ⟨Eventually.of_forall fun i => (h.valid (φ i)).pos.trans (h.valid (φ i)).ab,(continuous_snd.tendsto p).comp ht⟩,
      ⟨?_,?_⟩⟩,rfl⟩
  · exact Eventually.of_forall (fun i => lt_of_lt_of_le (by decide : (0:ℤ) < 3)
      (h.valid (φ i)).c_three)
  · apply (tendsto_const_nhds (x := (1:ℝ))).congr'
    apply Eventually.of_forall
    intro i
    have hc : (1:ℝ) < (s (φ i)).c := by
      exact_mod_cast (show (1:ℤ) < (s (φ i)).c by have := (h.valid (φ i)).c_three; omega)
    exact (div_self (Real.log_pos hc).ne').symm

private theorem root {a : ℤ} (h : Square a) : ∃ t : ℤ, 0 ≤ t ∧ t^2=a := by
  obtain ⟨t,ht⟩ := h
  exact ⟨|t|,abs_nonneg _,by rw [sq_abs,ht]⟩

theorem initial {n : ℤ} (hn : ¬Square n) {s : ℕ → Quad} (h : Escape n s)
    {p : Point} (l : Limits s p) : ∃ d : Witness (H s) p, d.Powers n := by
  choose r hr er using fun k => root (h.valid k).sab
  choose u hu eu using fun k => root (h.valid k).sac
  choose v hv ev using fun k => root (h.valid k).sbc
  have hn' := nonsquare_ne_zero hn
  let w : Witness (H s) p :=
    ⟨fun k => (s k).a, fun k => (s k).b, fun k => (s k).c, r, u, v,
      n,n,n,hn',hn',hn',l.a,l.b,l.c,
      Eventually.of_forall (fun k => ⟨hr k,hu k,hv k,er k,eu k,ev k⟩)⟩
  exact ⟨w,Witness.powers_initial rfl rfl rfl⟩

/-- The initial zero can occur only in the first position. A later
zero can occur only by subtracting the other two positive coordinates
from a strict maximum. -/
def ZeroEnd (p q : Point) : Prop :=
  (q=p ∧ p.x=0) ∨ ∃ r, Reach p r ∧ Pos r ∧ ∃ i, Witness.Strict r i ∧ q=step r i

def OneZero (q : Point) : Prop :=
  (q.x=0 ∧ 0<q.y ∧ 0<q.z) ∨ (0<q.x ∧ q.y=0 ∧ 0<q.z) ∨ (0<q.x ∧ 0<q.y ∧ q.z=0)

/-- At a first zero the other two levels are positive. The twist powers
still satisfy the parity invariant. -/
def ZeroData (n : ℤ) (s : ℕ → Quad) (p : Point) : Prop :=
  ∃ q, ZeroEnd p q ∧ OneZero q ∧ ∃ w : Witness (H s) q, w.Powers n

theorem boundary_data {n : ℤ} (hn : ¬Square n) {s : ℕ → Quad} (h : Escape n s)
    {p : Point} (l : Limits s p) : PositiveBoundary p ∨ ZeroData n s p := by
  obtain ⟨d,hpow⟩ := initial hn h l
  have ht := height_top h
  have hy := l.second_pos hn h
  have hz : 0 < p.z := by rw [l.last h]; norm_num
  by_cases hx : p.x=0
  · exact Or.inr ⟨p,Or.inl ⟨rfl,hx⟩,Or.inl ⟨hx,hy,hz⟩,d,hpow⟩
  have hp : Pos p := ⟨lt_of_le_of_ne (l.ordered h).1 (Ne.symm hx),hy,hz⟩
  by_cases hzero : ∃ q, Reach p q ∧ ∃ i, coord (step q i) i=0
  case neg =>
    exact Or.inl ⟨hp,fun q hq i hi =>
      lt_of_le_of_ne hi (fun he => hzero ⟨q,hq,i,he.symm⟩)⟩
  obtain ⟨q,hq,i,hi⟩ := hzero
  obtain ⟨hpos,w,hw⟩ := hpow.reachable ht hp hq
  have hs : Witness.Strict q i := by
    rcases hpos with ⟨a,b,c⟩
    cases i <;> simp only [step,coord,Witness.Strict] at hi ⊢ <;> constructor <;> linarith
  refine Or.inr ⟨step q i,Or.inr ⟨q,hq,hpos,i,hs,rfl⟩,?_,?_⟩
  · rcases hpos with ⟨a,b,c⟩
    cases i
    · exact Or.inl ⟨hi,b,c⟩
    · exact Or.inr (Or.inl ⟨a,hi,c⟩)
    · exact Or.inr (Or.inr ⟨a,b,hi⟩)
  · rcases hpos with ⟨a,b,c⟩
    cases i with
    | z => exact ⟨_, hw.subtractZ ht ⟨a,b,c⟩ hs.1 hs.2⟩
    | x => exact ⟨_, (hw.rotate.subtractZ ht ⟨b,c,a⟩ hs.1 hs.2).rotate.rotate⟩
    | y =>
      simp only [step]
      rw [sub_right_comm]
      exact ⟨_, (hw.rotate.rotate.subtractZ ht ⟨c,a,b⟩ hs.2 hs.1).rotate⟩

/-- Arithmetic data at the finite tie, including the zero-step case. -/
def TerminalData (n : ℤ) (s : ℕ → Quad) (p : Point) : Prop :=
  ∃ q, Reach p q ∧ Tie q ∧ Pos q ∧ ∃ w : Witness (H s) q,
    w.Powers n ∧ ¬Square w.u ∧
    (∃ P Q : ℚ, 0 < P ∧ 0 < Q ∧ (w.v:ℚ) = w.u*P^2 ∧ (w.w:ℚ) = w.u*Q^2) ∧
    ∀ᶠ k in atTop, (w.u*w.C k - w.w*w.A k - w.v*w.B k)^2 =
      4*w.v*w.w*(w.A k*w.B k+w.u)

theorem classify {n : ℤ} (hn : ¬Square n) {s : ℕ → Quad} (h : Escape n s)
    {p : Point} (l : Limits s p) (h0 : PositiveBoundary p) :
    TerminalData n s p ∨ (InfinitePath p ∧ Indep p ∧ RatIndep p) := by
  obtain ⟨d,hpow⟩ := initial hn h l
  have ht := height_top h
  rcases twisted_dichotomy ht d h0 with ⟨q,hq,htie⟩|hi
  · obtain ⟨hp,w,hw⟩ := hpow.reachable ht h0.1 hq
    obtain ⟨hu,hr⟩ := hw.terminal hn ht hp htie
    exact Or.inl ⟨q,hq,htie,hp,w,hw,hu,hr,(w.terminal_equation ht hp htie).2.2⟩
  · exact Or.inr hi

/-- At every limit the finite subtraction stops at a zero or at a tie.
An infinite path would give independent weights and hence rule out the
bounded-degree relation furnished by the first array. -/
theorem finite_stop {n : ℤ} (hn : ¬Square n) {s : ℕ → Quad} (he : Escape n s)
    {p : Point} (l : Limits s p) : ZeroData n s p ∨ TerminalData n s p := by
  rcases boundary_data hn he l with hp | hz
  · rcases classify hn he l hp with ht | ⟨_,hi,_⟩
    · exact Or.inr ht
    · exact (no_independent (nonsquare_ne_zero hn) he l hi).elim
  · exact Or.inl hz

/-- The two finite alternatives obey the same stronger obstruction.
The first array produces smooth relations with one uniform degree and
arbitrarily small relative height. An independently chosen larger
array makes the height of every such relation grow as a positive power. -/
theorem finite_obstruction {n : ℤ} (hn : n ≠ 0) {s : ℕ → Quad} (he : Escape n s) :
    False :=
  exclude_small_relations hn he (small_relations hn he)

/-- All three implications of the direction argument. -/
structure Cases (n : ℤ) : Prop where
  boundary : ∀ s p, Escape n s → Limits s p → p.z = 1 → 1 ≤ 360*p.y →
    ZeroData n s p → False
  terminal : ∀ s p, Escape n s → Limits s p → p.z = 1 → PositiveBoundary p →
    TerminalData n s p → False
  persistent : ∀ s p, Escape n s → Limits s p → p.z = 1 → PositiveBoundary p →
    InfinitePath p → Indep p → RatIndep p → False

theorem cases_proved {n : ℤ} (hn : ¬Square n) : Cases n := by
  have hn' := nonsquare_ne_zero hn
  exact ⟨fun _ _ h _ _ _ _ => finite_obstruction hn' h,
    fun _ _ h _ _ _ _ => finite_obstruction hn' h,
    fun _ _ h l _ _ _ hi _ => no_independent hn' h l hi⟩

theorem reduction {n : ℤ} (hn : ¬Square n) (h : Cases n) : BoundedCount n := by
  apply bounded_of_upper hn
  apply polyUpper_iff.mpr
  rintro ⟨s,he⟩
  obtain ⟨φ,p,_,hφ,l,hz⟩ := limits_subseq he
  have hb := (boundary_data hn hφ l).resolve_right
    (h.boundary _ _ hφ l hz (l.second_lower hn hφ))
  rcases classify hn hφ l hb with ht|⟨hw,hi,hr⟩
  · exact h.terminal _ _ hφ l hz hb ht
  · exact h.persistent _ _ hφ l hz hb hw hi hr

theorem problem_1_7d {n : ℤ} (hn : ¬Square n) : BoundedCount n :=
  reduction hn (cases_proved hn)

theorem finite {n : ℤ} (hn : ¬Square n) : {p : Quad | Valid n p}.Finite :=
  bounded_iff_finite.mp (problem_1_7d hn)

theorem stabilizes {n : ℤ} (hn : ¬Square n) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M → count n M = (solutions n).ncard :=
  eventually_constant (problem_1_7d hn)

theorem finiteness_explicit {n : ℤ} (hn : ∀ t : ℤ, t^2 ≠ n) :
    {p : ℤ × ℤ × ℤ × ℤ |
      let (a,b,c,d) := p
      0 < a ∧ a < b ∧ b < c ∧ c < d ∧
      (∃ r : ℤ, r^2 = a*b+n) ∧ (∃ r : ℤ, r^2 = a*c+n) ∧
      (∃ r : ℤ, r^2 = a*d+n) ∧ (∃ r : ℤ, r^2 = b*c+n) ∧
      (∃ r : ℤ, r^2 = b*d+n) ∧ (∃ r : ℤ, r^2 = c*d+n)}.Finite :=
  explicit_of_bounded (problem_1_7d (n:=n) (fun ⟨t,h⟩ => hn t h))

end Dn.Second

namespace Dn.Direction

/-- A one-step check on the range argument in §16. The selected
coordinate is interior, nonzero, and the range does not shrink. -/
theorem interior_step :
    let v : Coeff := ⟨-1,-3,3⟩
    Mixed v ∧ v.y < v.x ∧ v.x < v.z ∧ v.x ≠ 0 ∧
    Mixed (update v .x) ∧ score (update v .x) = score v := by
  simp only [Mixed,update,score]
  decide

end Dn.Direction
end
end

#print axioms Dn.theorem_seven
#check Dn.theorem_seven
#print axioms Dn.finite_eleven_thirds
#print axioms Dn.finite_triple
#print axioms Dn.bound_smallest_real
#print axioms Dn.Second.problem_1_7d
#check Dn.Second.problem_1_7d
#print axioms Dn.Second.finiteness_explicit
#check Dn.Second.finiteness_explicit

#print axioms Dn.Second.cases_proved
#print axioms Dn.Second.finite
#check Dn.Second.finite
