import D18.UniformPower

/-!
# Weighted selection of a prime factor

The indices are occurrences in a factor list, so repeated factors count
with their full multiplicities. We multiply the weights of Section 6
by H throughout. The hypotheses bound sums over the entire factor list.
-/
namespace D18.Uniform
open Polynomial LocalMultiplicity

/-- The factor list contains one positive order for which both the
degree and logarithmic height are small per unit order. -/
theorem weighted_selection {ι : Type*} (s : Finset ι) (f r : ι → ℕ) (L : ι → ℝ)
    {H J U : ℝ} (hH : 0 < H) (hJ : 0 < J) (hU : 10^490 * U < J * H)
    (hL : ∀ i ∈ s, 0 ≤ L i)
    (hd : (∑ i ∈ s, (f i : ℝ)) ≤ 10^16 * J)
    (hl : (∑ i ∈ s, L i) ≤ 10^36 * U)
    (hr : J / 200 ≤ ∑ i ∈ s, (r i : ℝ)) :
    ∃ i ∈ s, 0 < r i ∧ f i ≤ 10^21 * r i ∧ 10^229 * L i ≤ r i * H := by
  by_contra hn
  have hw (i : ι) (hi : i ∈ s) :
      10^21 * (r i : ℝ) * H ≤ (f i : ℝ) * H + 10^250 * L i := by
    have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) (f i)) hH.le
    have h₂ := hL i hi
    by_cases hr₀ : 0 < r i
    · by_cases hf : f i ≤ 10^21 * r i
      · have hh : r i * H < 10^229 * L i :=
          lt_of_not_ge (fun he => hn ⟨i,hi,hr₀,hf,he⟩)
        linarith only [hh,h₁]
      · have hh : 10^21 * (r i : ℝ) < f i := by exact_mod_cast lt_of_not_ge hf
        linarith only [mul_lt_mul_of_pos_right hh hH,h₂]
    · rw [Nat.eq_zero_of_not_pos hr₀, Nat.cast_zero, mul_zero, zero_mul]
      linarith only [h₁,h₂]
  have hsum := Finset.sum_le_sum hw
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  linarith only [hsum, mul_le_mul_of_nonneg_right hr hH.le, mul_le_mul_of_nonneg_right hd hH.le,
    hl, hU, mul_pos hJ hH]

/-- The constant term after both translations is the value at the center. -/
theorem translate_constant {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (u v : B) (P : (A[X])[X]) :
    ((translate ψ u v P).coeff 0).coeff 0 =
      (eval₂ (mapRingHom ψ) (C v) P).eval u := by
  unfold translate
  rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C,
    zero_add, eval_map, ← eval₂_map]
  have hc : compRingHom (X+C u) (C v) = C v := by rw [coe_compRingHom_apply, C_comp]
  rw [← hc, eval₂_at_apply, coe_compRingHom_apply, eval_comp, eval_add, eval_X,
    eval_C, zero_add, hc, eval_map]

/-- Apply the weighted selection and the multiplicity resultant together
over ℤ[√-2]. For a list of prime bivariate factors P, f may denote the
total degree, and r is any certified lower bound on the order at (u,v).
A selected factor actually vanishes simply and defines a smooth graph.
The conclusion includes the height and degree bounds for the next step. -/
theorem select_smooth {ι : Type*} (s : Finset ι) (P : ι → (R[X])[X]) (f r : ι → ℕ)
    (hp : ∀ i ∈ s, Prime (P i)) (hf : ∀ i ∈ s, (P i).natDegree ≤ f i)
    {H J U : ℝ} (hH : 10^100 ≤ H) (hJ : 0 < J) (hU : 10^490 * U < J * H)
    {u v : ℂ} (hu : H / 2 ≤ Real.log ‖u‖)
    (hd : (∑ i ∈ s, (f i : ℝ)) ≤ 10^16 * J)
    (hl : (∑ i ∈ s, Real.log (height Translate.inc (P i))) ≤ 10^36 * U)
    (hr : J / 200 ≤ ∑ i ∈ s, (r i : ℝ))
    (ho : ∀ i ∈ s, ∀ j k : ℕ, j + k < r i →
      ((translate Translate.inc u v (P i)).coeff k).coeff j = 0) :
    ∃ i ∈ s, Prime (P i) ∧ r i = 1 ∧ 0 < (P i).natDegree ∧
      (P i).natDegree ≤ f i ∧ f i ≤ 10^21 ∧
      10^229 * Real.log (height Translate.inc (P i)) ≤ H ∧
      (eval₂ (mapRingHom Translate.inc) (C v) (P i)).eval u = 0 ∧
      (eval₂ (mapRingHom Translate.inc) (C v) (P i).derivative).eval u ≠ 0 := by
  have hψ : ∀ a : R, a ≠ 0 → 1 ≤ ‖Translate.inc a‖ := fun _ h => Translate.discrete h
  have hL (i : ι) (hi : i ∈ s) : 0 ≤ Real.log (height Translate.inc (P i)) :=
    Real.log_nonneg (one_le_height Translate.inc hψ (hp i hi).ne_zero)
  obtain ⟨i,hi,hr₀,hdeg,hsmall⟩ :=
    weighted_selection s f r _ (by linarith only [hH] : 0 < H) hJ hU hL hd hl hr
  have hz : (eval₂ (mapRingHom Translate.inc) (C v) (P i)).eval u = 0 :=
    (translate_constant Translate.inc u v (P i)).symm.trans (ho i hi 0 0 hr₀)
  have he : 10^60 * Real.log (height Translate.inc (P i)) ≤ r i * H := by
    linarith only [hsmall, hL i hi]
  have hpos := degree_positive Translate.inc hψ (hp i hi).ne_zero hH hu hr₀ he (ho i hi)
  obtain ⟨hr',hs⟩ := selected_factor Translate.inc hψ (hp i hi) hH hu hr₀
    ((hf i hi).trans hdeg) he (ho i hi) hz
  rw [hr', mul_one] at hdeg
  rw [hr', Nat.cast_one, one_mul] at hsmall
  exact ⟨i,hi,hp i hi,hr',hpos,hf i hi,hdeg,hsmall,hz,hs⟩


private theorem scale_coeff (P : (ℂ[X])[X]) (j : ℕ) :
    (P.comp (C X * X)).coeff j = X^j * P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← mul_assoc, ← C_pow, ← C_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial,
      coeff_monomial, coeff_monomial]
    split <;> first | subst n; ring | simp

private theorem scale_order (P : (ℂ[X])[X]) (r : ℕ) :
    HasOrder X r P ↔ (C X)^r ∣ P.comp (C X * X) := by
  rw [← C_pow, C_dvd_iff_dvd_coeff]
  unfold HasOrder
  apply forall_congr'
  intro j
  rw [scale_coeff]
  rcases le_total r j with h|h
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    exact iff_of_true (one_dvd _) (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  rw [show (X:ℂ[X])^r = X^j * X^(r-j) by rw [← pow_add, Nat.add_sub_of_le h]]
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).symm

private theorem CX_iff (P : (ℂ[X])[X]) :
    C X ∣ P ↔ P.map (evalRingHom 0) = 0 := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp only [coeff_map, coeff_zero, coe_evalRingHom, ← coeff_zero_eq_eval_zero,
    X_dvd_iff]

private theorem lower_prod {ι : Type*} (s : Finset ι) (P : ι → (ℂ[X])[X]) (r : ι → ℕ)
    (h : ∀ i ∈ s, HasOrder X (r i) (P i))
    (h' : ∀ i ∈ s, ¬ HasOrder X (r i + 1) (P i)) :
    ∃ B : (ℂ[X])[X], (∏ i ∈ s, P i).comp (C X * X) = C X ^ (∑ i ∈ s, r i) * B ∧
        ¬ C X ∣ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,by simp,?_⟩
    rw [CX_iff, Polynomial.map_one]
    exact one_ne_zero
  | @insert i s hi ih =>
    obtain ⟨B,hB,hB'⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => h' j (Finset.mem_insert_of_mem hj))
    obtain ⟨A,hA⟩ := (scale_order _ _).mp (h i (Finset.mem_insert_self _ _))
    have hA' : ¬ C X ∣ A := by
      rintro ⟨t,ht⟩
      apply h' i (Finset.mem_insert_self _ _)
      exact (scale_order _ _).mpr ⟨t,by rw [hA, ht, pow_succ, mul_assoc]⟩
    refine ⟨A*B,?_,?_⟩
    · rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_comp, hB, hA, pow_add]
      ring
    · rw [CX_iff, Polynomial.map_mul]
      exact mul_ne_zero (mt (CX_iff _).mpr hA') (mt (CX_iff _).mpr hB')

/-- For a product with certified exact factor orders, any lower bound
on the order of the product is a lower bound on the sum of orders.
This follows by sending Y to XY and factoring the exact power of X. -/
theorem order_sum_bound {ι : Type*} (s : Finset ι) (P : ι → (ℂ[X])[X]) (r : ι → ℕ)
    (h : ∀ i ∈ s, HasOrder X (r i) (P i))
    (h' : ∀ i ∈ s, ¬ HasOrder X (r i + 1) (P i))
    {m : ℕ} (hm : HasOrder X m (∏ i ∈ s, P i)) : m ≤ ∑ i ∈ s, r i := by
  obtain ⟨B,hB,hB'⟩ := lower_prod s P r h h'
  by_contra! hlt
  have hh := (pow_dvd_pow (C X : (ℂ[X])[X]) (show (∑ i ∈ s, r i) + 1 ≤ m from hlt)).trans
    ((scale_order _ _).mp hm)
  rw [hB, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))] at hh
  exact hB' hh

private theorem translated_prod {ι : Type*} (s : Finset ι) (P : ι → (R[X])[X]) (u v : ℂ) :
    translate Translate.inc u v (∏ i ∈ s, P i) =
      ∏ i ∈ s, translate Translate.inc u v (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [translate]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← ih]
    unfold translate
    rw [Polynomial.map_mul, mul_comp]

theorem translated_order_sum {ι : Type*} (s : Finset ι) (P : ι → (R[X])[X])
    (r : ι → ℕ) {u v : ℂ}
    (ho : ∀ i ∈ s, ∀ j k : ℕ, j + k < r i →
      ((translate Translate.inc u v (P i)).coeff k).coeff j = 0)
    (he : ∀ i ∈ s, ∃ j k : ℕ, j + k = r i ∧
      ((translate Translate.inc u v (P i)).coeff k).coeff j ≠ 0)
    {m : ℕ} (hm : ∀ j k : ℕ, j + k < m →
      ((translate Translate.inc u v (∏ i ∈ s, P i)).coeff k).coeff j = 0) :
    m ≤ ∑ i ∈ s, r i := by
  have h := hasOrder_iff_coeff.mpr hm
  rw [translated_prod] at h
  refine order_sum_bound s _ r (fun i hi => hasOrder_iff_coeff.mpr (ho i hi)) ?_ h
  intro i hi h'
  obtain ⟨j,k,hjk,hne⟩ := he i hi
  exact hne (hasOrder_iff_coeff.mp h' j k (by omega))

/-- Product version with degree and order sums obtained inside Lean.
The logarithmic height input is the factor estimate from Mahler
measure, stated separately from the height bound on the product.
The degree in this version is the degree in the second variable. -/
theorem select_product {ι : Type*} (s : Finset ι) (P : ι → (R[X])[X]) (r : ι → ℕ)
    (hp : ∀ i ∈ s, Prime (P i)) {H J U : ℝ} (hH : 10^100 ≤ H) (hJ : 0 < J)
    (hU : 10^490 * U < J * H) (hJU : J ≤ U)
    {u v : ℂ} (hu : H / 2 ≤ Real.log ‖u‖)
    {D : ℝ} (hD : ((∏ i ∈ s, P i).natDegree : ℝ) ≤ D) (hd : D ≤ 10^16 * J)
    (hheight : Real.log (height Translate.inc (∏ i ∈ s, P i)) ≤ 10^35 * U)
    (hfactor : (∑ i ∈ s, Real.log (height Translate.inc (P i))) ≤
        Real.log (height Translate.inc (∏ i ∈ s, P i)) + 2 * D * Real.log 2)
    (ho : ∀ i ∈ s, ∀ j k : ℕ, j + k < r i →
      ((translate Translate.inc u v (P i)).coeff k).coeff j = 0)
    (he : ∀ i ∈ s, ∃ j k : ℕ, j + k = r i ∧
      ((translate Translate.inc u v (P i)).coeff k).coeff j ≠ 0)
    {m : ℕ} (hm : J/200 ≤ m) (horder : ∀ j k : ℕ, j + k < m →
      ((translate Translate.inc u v (∏ i ∈ s, P i)).coeff k).coeff j = 0) :
    ∃ i ∈ s, Prime (P i) ∧ r i = 1 ∧ 0 < (P i).natDegree ∧
      (P i).natDegree ≤ 10^21 ∧ 10^229 * Real.log (height Translate.inc (P i)) ≤ H ∧
      (eval₂ (mapRingHom Translate.inc) (C v) (P i)).eval u = 0 ∧
      (eval₂ (mapRingHom Translate.inc) (C v) (P i).derivative).eval u ≠ 0 := by
  have hsum : (∑ i ∈ s, ((P i).natDegree : ℝ)) ≤ 10^16 * J := by
    have hh := hD.trans hd
    rw [natDegree_prod s P (fun i hi => (hp i hi).ne_zero), Nat.cast_sum] at hh
    exact hh
  have hl : (∑ i ∈ s, Real.log (height Translate.inc (P i))) ≤ 10^36 * U := by
    have hD₀ := (Nat.cast_nonneg _).trans hD
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [hfactor,hheight,mul_le_mul_of_nonneg_left hlog hD₀,hd,hJ,hJU]
  have hr : J/200 ≤ ∑ i ∈ s, (r i : ℝ) := by
    have hh := translated_order_sum s P r ho he horder
    rw [← Nat.cast_sum]
    exact hm.trans (Nat.cast_le.mpr hh)
  obtain ⟨i,hi,hp',hr',hpos,_,hd',hl',hz,hs⟩ :=
    select_smooth s P (fun i => (P i).natDegree) r hp (fun _ _ => le_rfl) hH hJ hU hu
      hsum hl hr ho
  exact ⟨i,hi,hp',hr',hpos,hd',hl',hz,hs⟩

private theorem translate_nonzero {P : (R[X])[X]} (hp : P ≠ 0) (u v : ℂ) :
    translate Translate.inc u v P ≠ 0 := by
  intro h
  have hh := congrArg (fun q : (ℂ[X])[X] => q.comp (X-C (C v))) h
  simp only [translate, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel,
    comp_X, zero_comp] at hh
  apply hp
  apply Polynomial.ext
  intro j
  have hc := congrArg (fun q : (ℂ[X])[X] => q.coeff j) hh
  simp only [coeff_map, coeff_zero, RingHom.comp_apply, coe_compRingHom_apply] at hc
  have ht := congrArg (fun q : ℂ[X] => q.comp (X-C u)) hc
  simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, zero_comp] at ht
  apply Polynomial.ext
  intro k
  have hz := congrArg (fun q : ℂ[X] => q.coeff k) ht
  simp only [coe_mapRingHom, coeff_map, coeff_zero] at hz
  rw [coeff_zero, coeff_zero]
  by_contra hn
  have ha := Translate.discrete hn
  rw [hz, norm_zero] at ha
  exact not_le.mpr zero_lt_one ha

/-- Exact orders required by the product lemma exist for every
nonzero factor, because translation preserves nonvanishing. -/
theorem exists_order {P : (R[X])[X]} (hp : P ≠ 0) (u v : ℂ) :
    ∃ r : ℕ, (∀ j k : ℕ, j + k < r →
      ((translate Translate.inc u v P).coeff k).coeff j = 0) ∧
      ∃ j k : ℕ, j + k = r ∧ ((translate Translate.inc u v P).coeff k).coeff j ≠ 0 := by
  classical
  have h : ∃ r : ℕ, ∃ j k : ℕ, j+k = r ∧
      ((translate Translate.inc u v P).coeff k).coeff j ≠ 0 := by
    by_contra hn
    apply translate_nonzero hp u v
    apply Polynomial.ext
    intro k
    rw [coeff_zero]
    apply Polynomial.ext
    intro j
    rw [coeff_zero]
    exact not_not.mp (fun hne => hn ⟨j+k,j,k,rfl,hne⟩)
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  intro j k hjk
  exact not_not.mp (fun hne => Nat.find_min h hjk ⟨j,k,rfl,hne⟩)

/-- Product selection without any separate order data for the factors. -/
theorem select_auto {ι : Type*} (s : Finset ι) (P : ι → (R[X])[X])
    (hp : ∀ i ∈ s, Prime (P i)) {H J U : ℝ} (hH : 10^100 ≤ H) (hJ : 0 < J)
    (hU : 10^490 * U < J * H) (hJU : J ≤ U)
    {u v : ℂ} (hu : H / 2 ≤ Real.log ‖u‖)
    {D : ℝ} (hD : ((∏ i ∈ s, P i).natDegree : ℝ) ≤ D) (hd : D ≤ 10^16 * J)
    (hheight : Real.log (height Translate.inc (∏ i ∈ s, P i)) ≤ 10^35 * U)
    (hfactor : (∑ i ∈ s, Real.log (height Translate.inc (P i))) ≤
        Real.log (height Translate.inc (∏ i ∈ s, P i)) + 2 * D * Real.log 2)
    {m : ℕ} (hm : J/200 ≤ m) (horder : ∀ j k : ℕ, j + k < m →
      ((translate Translate.inc u v (∏ i ∈ s, P i)).coeff k).coeff j = 0) :
    ∃ i ∈ s, Prime (P i) ∧ 0 < (P i).natDegree ∧
      (P i).natDegree ≤ 10^21 ∧ 10^229 * Real.log (height Translate.inc (P i)) ≤ H ∧
      (eval₂ (mapRingHom Translate.inc) (C v) (P i)).eval u = 0 ∧
      (eval₂ (mapRingHom Translate.inc) (C v) (P i).derivative).eval u ≠ 0 := by
  classical
  have ha (i : ι) (hi : i ∈ s) := exists_order (hp i hi).ne_zero u v
  choose! r ho he using ha
  obtain ⟨i,hi,hp',_,hpos,hd',hl',hz,hs⟩ :=
    select_product s P r hp hH hJ hU hJU hu hD hd hheight hfactor ho he hm horder
  exact ⟨i,hi,hp',hpos,hd',hl',hz,hs⟩

end D18.Uniform
