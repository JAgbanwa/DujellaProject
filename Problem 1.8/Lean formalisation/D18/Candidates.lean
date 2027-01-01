import D18.Divisors

/-! # Exact finite solution lists for the possible collisions
in the two-regular-triples construction. -/
namespace D18

-- A fixed number of bisections gives a cheap kernel computation on
-- the table. The two comparisons certify the result. For larger inputs
-- use Nat.sqrt if the trial value fails either test.
private def trial (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let t := trial n k
    let x := t + 2^(15-k)
    if x*x ≤ n then x else t

private def quickRoot (n : ℕ) : ℕ :=
  let t := trial n 16
  if t*t ≤ n ∧ n < (t+1)*(t+1) then t else n.sqrt

private theorem quickRoot_eq (n : ℕ) : quickRoot n = n.sqrt := by
  unfold quickRoot
  dsimp only
  split
  · rename_i h
    exact le_antisymm (Nat.le_sqrt.mpr h.1) (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h.2))
  · rfl

private def allRoots (w : R) :=
  let k : ℤ := quickRoot (norm w).natAbs
  if k*k = norm w then
    let u : ℤ := quickRoot ((k + w.re) / 2).natAbs
    let v : ℤ := quickRoot ((k - w.re) / 4).natAbs
    ([⟨u, v⟩, ⟨u, -v⟩, ⟨-u, v⟩, ⟨-u, -v⟩] : List R).filter fun r => decide (r*r = w)
  else []

private theorem allRoots_mem {r w : R} (e : r*r = w) : r ∈ allRoots w := by
  subst w
  have hn : 0 ≤ norm r := by
    unfold norm
    linarith [sq_nonneg r.re, sq_nonneg r.im]
  have he : (↑(quickRoot (norm (r*r)).natAbs) : ℤ) = norm r := by
    rw [quickRoot_eq, norm_mul, Int.natAbs_mul, Nat.sqrt_eq, Int.natAbs_of_nonneg hn]
  unfold allRoots
  rw [he]
  dsimp only
  rw [if_pos (norm_mul r r).symm]
  simp only [quickRoot_eq, List.mem_filter, decide_eq_true_eq]
  exact ⟨mem_rootCandidates r, True.intro⟩

private def solveLinear (u v : R) : List R :=
  let q := ringQuotient v u
  if u*q = v then [q] else []

private theorem solveLinear_mem {u v n : R} (hu : u ≠ 0) (e : u*n = v) :
    n ∈ solveLinear u v := by
  subst v
  simp [solveLinear, ringQuotient_mul hu]

def collisions (p a : R) : List R :=
  solveLinear 3 (-(p*p)) ++
  (allRoots (4*p*p*(4*p*p+9*a*a))).flatMap (fun t => solveLinear 9 (t+5*p*p)) ++
  [a,-a].flatMap (fun e =>
    [p*p-2*p*e] ++ solveLinear 3 (3*p*p-2*p*e) ++
      solveLinear 9 (p*p-2*p*e) ++ solveLinear 9 (p*p-6*p*e))

theorem mem_collisions {p a n : R}
    (h : p*p+3*n = 0 ∨ (9*n-5*p*p)*(9*n-5*p*p) = 4*p*p*(4*p*p+9*a*a) ∨
      ∃ e : R, (e=a ∨ e= -a) ∧ (p*p-n=2*p*e ∨ 3*(p*p-n)=2*p*e ∨
        p*p-9*n=2*p*e ∨ p*p-9*n=6*p*e)) :
    n ∈ collisions p a := by
  simp only [collisions, List.mem_append, List.mem_flatMap]
  rcases h with h | h | ⟨e,he,eq⟩
  · exact .inl (.inl (solveLinear_mem (by decide : (3:R) ≠ 0) (by linear_combination h)))
  · exact .inl (.inr ⟨_,allRoots_mem h,
      solveLinear_mem (by decide : (9:R) ≠ 0) (by ring)⟩)
  · refine .inr ⟨e, by simpa using he, ?_⟩
    rcases eq with h | h | h | h
    · left; left; left
      apply List.mem_singleton.mpr
      linear_combination -h
    · left; left; right
      exact solveLinear_mem (by decide : (3:R) ≠ 0) (by linear_combination -h)
    · left; right
      exact solveLinear_mem (by decide : (9:R) ≠ 0) (by linear_combination -h)
    · right
      exact solveLinear_mem (by decide : (9:R) ≠ 0) (by linear_combination -h)

end D18
