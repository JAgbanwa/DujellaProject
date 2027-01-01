import D18.Table
import D18.Obstructions
import Mathlib.Tactic.FinCases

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
