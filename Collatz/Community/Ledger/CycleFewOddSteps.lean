import Mathlib
import Collatz.Community.Ledger.CycleOddFraction
import Collatz.Community.Ledger.SlopeGrowthBound
import Collatz.Community.Ledger.ParityVectorBijection

/-! # Positive cycles with at most two odd steps contain `1`

If no point of a positive cycle `T^k n = n` (`k > 0`) is `1`, every point is `≥ 2`, so
`2^(k+e) ≤ 7^e` (`CycleOddFraction.two_pow_le_seven_pow`) while `3^e < 2^k`
(`SlopeGrowthBound.three_pow_lt_of_cycle`).  For `e ≤ 2` these are incompatible
(`e = 0`: `1 < 2^k ≤ 1`; `e = 1`: `3 < 2^k`, `2^(k+1) ≤ 7`; `e = 2`: `9 < 2^k`, `2^(k+2) ≤ 49`).
For `e = 3` they allow `k = 5`. -/

namespace CollatzConjecture.CycleFewOddSteps


open CollatzConjecture CycleOddFraction Finset

theorem contains_one {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (he : ∑ i ∈ range k, shortcutStep^[i] n % 2 ≤ 2) : ∃ i < k, shortcutStep^[i] n = 1 := by
  by_contra hne
  push_neg at hne
  have h2 : ∀ i < k, 2 ≤ shortcutStep^[i] n := fun i hi => by
    have := iterate_pos hn i
    have := hne i hi
    omega
  have h7 := two_pow_le_seven_pow hc h2
  have h3 := SlopeGrowthBound.three_pow_lt_of_cycle hk hc
    (ParityVectorBijection.slope_eq_three_pow_sum k n)
  generalize ∑ i ∈ range k, shortcutStep^[i] n % 2 = e at he h3 h7
  have hk6 : k < 6 := by
    by_contra h
    push_neg at h
    have a1 : 2 ^ 6 ≤ 2 ^ (k + e) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a2 : 7 ^ e ≤ 7 ^ 2 := Nat.pow_le_pow_right (by norm_num) he
    norm_num at a1 a2
    linarith
  interval_cases k <;> interval_cases e <;> revert h3 h7 <;> norm_num

end CollatzConjecture.CycleFewOddSteps
