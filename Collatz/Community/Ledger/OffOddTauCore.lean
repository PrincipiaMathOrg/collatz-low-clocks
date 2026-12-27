import Mathlib
/-! # OFF odd tau cluster uniformity: generic core
Pool-exhaustion claim of critic-parked lean-923b4292c8cf.
Critic steer: averaging-model identity, no chain to Q(B) at a buyer.
Only generic odd-cluster/variance interfaces. No tau/Phi
identification, neither open step established. -/
namespace CollatzConjecture.OffOddTauCore

/-- Odd cluster representatives are odd. -/
theorem odd_rep (n : ℕ) : Odd (2 * n + 1) := ⟨n, rfl⟩

/-- Cluster variance energy is nonnegative. -/
theorem variance_nonneg (s : Finset ℕ) (f : ℕ → ℝ) (μ : ℝ) :
    0 ≤ ∑ i ∈ s, (f i - μ) ^ 2 :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

/-- Uniformity on average does not give every cluster. -/
theorem uniform_not_every :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.OffOddTauCore
