import D18.Domain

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
