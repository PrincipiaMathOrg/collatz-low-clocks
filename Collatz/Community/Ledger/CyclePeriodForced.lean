import Mathlib
import Collatz.Community.Ledger.OddDensityTwoPow27
import Collatz.Community.Ledger.CycleWordSumForced

/-! # The period of a nontrivial shortcut cycle is forced by its odd steps

A nontrivial shortcut cycle of period `k` with `e` odd steps satisfies
`2^k · m^e ≤ (3m+1)^e` at `m = 2^27 + 1` (`OddDensityTwoPow27.cycle_ratio`). For `e ≤ 2^28`,
`CycleWordSumForced.pow_lt` then gives `2^k < 2 · 3^e` (`two_pow_lt`), i.e. `k ≤ ⌊e log₂ 3⌋ + 1`. -/

namespace CollatzConjecture.CyclePeriodForced

open CollatzConjecture Finset

theorem two_pow_lt {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1)
    (he : ∑ i ∈ range k, shortcutStep^[i] n % 2 ≤ 268435456) :
    2 ^ k < 2 * 3 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) := by
  have hr := OddDensityTwoPow27.cycle_ratio hk hn hc h1
  generalize ∑ i ∈ range k, shortcutStep^[i] n % 2 = e at hr he ⊢
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hr (CycleWordSumForced.pow_lt he))

end CollatzConjecture.CyclePeriodForced
