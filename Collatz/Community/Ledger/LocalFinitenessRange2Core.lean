import Collatz.Community.Ledger.LocalFinitenessTripleCore

/- Staged slice (lean-b2bb26e34e40): capped range-2 sum bound.
   NOT established: extrapolation, stock_floor/positive_period, attained F.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessRange2Core
open CollatzConjecture.LocalFinitenessSumCore
theorem capped_range2_le {fee0 q cap : ℝ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ Finset.range 2, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ Finset.range 2, fee0 * q ^ k ≤ 2 * cap := by
  have h := capped_sum_le_card_mul hs
  simpa using h
theorem range2_package {fee0 q cap : ℝ} (hcap : 0 ≤ cap)
    (hs : ∀ k ∈ Finset.range 2, fee0 * q ^ k ≤ cap) :
    ∑ k ∈ Finset.range 2, fee0 * q ^ k ≤ 2 * cap := capped_range2_le hcap hs
end CollatzConjecture.LocalFinitenessRange2Core
