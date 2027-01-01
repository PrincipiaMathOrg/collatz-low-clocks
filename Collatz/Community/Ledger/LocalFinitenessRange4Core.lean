import Collatz.Community.Ledger.LocalFinitenessRange3Core

/- Staged slice (lean-b2bb26e34e40): capped range-4 sum bound.
   NOT established: extrapolation, stock_floor/positive_period, attained F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessRange4Core
open CollatzConjecture.LocalFinitenessSumCore
theorem capped_range4_le {fee0 q cap : ℝ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ Finset.range 4, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ Finset.range 4, fee0 * q ^ k ≤ 4 * cap := by
  have h := capped_sum_le_card_mul hs
  simpa using h
theorem range4_package {fee0 q cap : ℝ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ Finset.range 4, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ Finset.range 4, fee0 * q ^ k ≤ 4 * cap := capped_range4_le hcap hs
end CollatzConjecture.LocalFinitenessRange4Core
