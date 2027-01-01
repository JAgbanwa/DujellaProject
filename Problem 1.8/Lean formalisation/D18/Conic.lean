import D18.Domain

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
