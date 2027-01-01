import D18.Basic
import Mathlib.Data.Nat.Sqrt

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
