import Collatz.Community.Ledger.LocalFinitenessInsertCore2

/- Staged slice (lean-b2bb26e34e40): capped singleton sum bound.
   NOT established: extrapolation, stock_floor/positive_period, attained F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessSingletonCore
open CollatzConjecture.LocalFinitenessSumCore
theorem capped_singleton_le {fee0 q cap : ℝ} {a : ℕ}
    (hs : ∀ k ∈ ({a} : Finset ℕ), fee0 * q ^ k ≤ cap) :
    ∑ k ∈ ({a} : Finset ℕ), fee0 * q ^ k ≤ cap := by
  have h := capped_sum_le_card_mul hs
  simpa using h
theorem singleton_package {fee0 q cap : ℝ} {a : ℕ}
    (hs : ∀ k ∈ ({a} : Finset ℕ), fee0 * q ^ k ≤ cap) :
    ∑ k ∈ ({a} : Finset ℕ), fee0 * q ^ k ≤ cap := capped_singleton_le hs
end CollatzConjecture.LocalFinitenessSingletonCore
