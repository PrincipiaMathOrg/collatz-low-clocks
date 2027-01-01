import Collatz.Community.Ledger.LocalFinitenessRange2Core

/- Staged slice (lean-b2bb26e34e40): capped range-3 sum bound.
   NOT established: extrapolation, stock_floor/positive_period, attained F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessRange3Core
open CollatzConjecture.LocalFinitenessSumCore
theorem capped_range3_le {fee0 q cap : ℝ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ Finset.range 3, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ Finset.range 3, fee0 * q ^ k ≤ 3 * cap := by
  have h := capped_sum_le_card_mul hs
  simpa using h
theorem range3_package {fee0 q cap : ℝ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ Finset.range 3, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ Finset.range 3, fee0 * q ^ k ≤ 3 * cap := capped_range3_le hcap hs
end CollatzConjecture.LocalFinitenessRange3Core
