import FirstProof
import ProofAudit

/-! Both checks have the same explicit target, in separate environments. -/
theorem Dujella.problem_1_7d {n : ℤ} (hn : ∀ t : ℤ, t ^ 2 ≠ n) :
    {p : ℤ × ℤ × ℤ × ℤ |
      let (a, b, c, d) := p
      0 < a ∧ a < b ∧ b < c ∧ c < d ∧
      (∃ r : ℤ, r ^ 2 = a * b + n) ∧ (∃ r : ℤ, r ^ 2 = a * c + n) ∧
      (∃ r : ℤ, r ^ 2 = a * d + n) ∧ (∃ r : ℤ, r ^ 2 = b * c + n) ∧
      (∃ r : ℤ, r ^ 2 = b * d + n) ∧ (∃ r : ℤ, r ^ 2 = c * d + n)}.Finite :=
  Dn.First.finiteness_explicit hn

run_cmd
  ProofAudit.verify `FirstProof `Dn.First.finiteness_explicit
    #[`Dn.First.problem_1_7d,
      `Dn.finite_slices,
      `Dn.finite_bounded_third,
      `Dn.theorem_eight,
      `Dn.Box.sparse_order,
      `Dn.Curve.sparse_order,
      `Dn.Curve.extract_curve,
      `Dn.Curve.sparse_restriction,
      `Dn.finite_height]
    #[`Dn.theorem_seven,
      `Dn.multiplicity,
      `Dn.First.finite,
      `Dn.First.stabilizes,
      `Dn.Growing.mixed_case,
      `Dn.Growing.MiddleOdd.lower,
      `Dn.Growing.Common.Pair.next_bound]

#print axioms Dujella.problem_1_7d
