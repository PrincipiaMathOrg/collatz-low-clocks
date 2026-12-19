import Mathlib

namespace CollatzConjecture.MarginalSplitOccupancyB14

/-- Marginal split occupancy core (conditional interface): if total
occupancy splits as `x = a + b` with `a ≤ rho * x`, `rho = 9333/10000`
guard, then the complementary marginal satisfies `b ≥ (1-rho) * x`;
exact guard arithmetic `9333/10000 + 667/10000 = 1`.
Identifying B14 marginals/Fourier average with a/b/x is unproved. -/
theorem marginal_split_bound {a b x : ℝ}
    (hsplit : x = a + b) (hx : 0 ≤ x)
    (hguard : a ≤ (9333 / 10000 : ℝ) * x) :
    (667 / 10000 : ℝ) * x ≤ b := by
  have h : (667 / 10000 : ℝ) + 9333 / 10000 = 1 := by norm_num
  linarith

theorem guard_complement_exact :
    (9333 : ℝ) / 10000 + 667 / 10000 = 1 ∧ (667 : ℝ) / 10000 = 0.0667 := by
  constructor <;> norm_num

end CollatzConjecture.MarginalSplitOccupancyB14
