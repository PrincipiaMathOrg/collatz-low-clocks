import Collatz.Community.Ledger.LocalFinitenessSingletonCore

/- Staged slice (lean-b2bb26e34e40): capped pair sum bound.
   NOT established: extrapolation, stock_floor/positive_period, attained F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessPairCore
open CollatzConjecture.LocalFinitenessSumCore
theorem capped_pair_le {fee0 q cap : ℝ} {a b : ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ ({a, b} : Finset ℕ), fee0 * q ^ k ≤ cap) :
    ∑ k ∈ ({a, b} : Finset ℕ), fee0 * q ^ k ≤ 2 * cap := by
  have h := capped_sum_le_card_mul hs
  have hc : (({a, b} : Finset ℕ).card : ℝ) ≤ 2 := by
    exact_mod_cast Finset.card_insert_le a {b}
  calc ∑ k ∈ ({a, b} : Finset ℕ), fee0 * q ^ k ≤ ({a, b} : Finset ℕ).card * cap := h
    _ ≤ 2 * cap := mul_le_mul_of_nonneg_right hc hcap
theorem pair_package {fee0 q cap : ℝ} {a b : ℕ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ ({a, b} : Finset ℕ), fee0 * q ^ k ≤ cap) :
    ∑ k ∈ ({a, b} : Finset ℕ), fee0 * q ^ k ≤ 2 * cap := capped_pair_le hcap hs
end CollatzConjecture.LocalFinitenessPairCore
