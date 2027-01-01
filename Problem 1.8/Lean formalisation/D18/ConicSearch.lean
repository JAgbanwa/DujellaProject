import D18.Orbit
import D18.Divisors
import D18.Obstructions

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
