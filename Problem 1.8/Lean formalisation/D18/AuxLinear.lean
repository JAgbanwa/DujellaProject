import D18.UniformPower
import Mathlib.Data.Fintype.Pigeonhole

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
