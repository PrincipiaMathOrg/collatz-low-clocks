import Mathlib
import Collatz.Community.Ledger.PeriodicParity
import Collatz.Community.Ledger.CollatzCyclePeriodTwoPow26

/-! # Short parity periods reach `1`

If the shortcut parity sequence of `n > 0` is eventually periodic with period `k ≤ 23672`,
then `T^k` fixes a point `x = T^a n` (`PeriodicParity.eventually_periodic`), and a positive
shortcut cycle of period at most `23672` contains `1` (`CollatzCyclePeriodTwoPow26.contains_one`).
So `n` reaches `1`. -/

namespace CollatzConjecture.PeriodicParityReachesOne



open CollatzConjecture

theorem reachesOne {n k N : ℕ} (hn : 0 < n) (hk : 0 < k) (hkK : k ≤ 23672)
    (hper : ∀ i, N ≤ i → shortcutStep^[i + k] n % 2 = shortcutStep^[i] n % 2) :
    ReachesOne n := by
  obtain ⟨a, ha⟩ := PeriodicParity.eventually_periodic hk hper
  obtain ⟨i, -, hi⟩ := CollatzCyclePeriodTwoPow26.contains_one hk hkK
    (shortcutIterate_pos hn a) ha
  rw [← Function.iterate_add_apply] at hi
  exact (reachesOne_iff_shortcut n).2 ⟨_, hi⟩

end CollatzConjecture.PeriodicParityReachesOne
