import D18.Basic
import Mathlib.Data.Int.ModEq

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
