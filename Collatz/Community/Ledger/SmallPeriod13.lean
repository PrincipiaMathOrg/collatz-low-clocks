import Mathlib
import Collatz.Community.Ledger.SmallPeriod

/-!
# No nontrivial cycle of period ≤ 13

Extends `SmallPeriod.no_cycle_le_10` with kernel-checked certificates `check p` for `p = 11, 12, 13`.
-/

namespace CollatzConjecture.SmallPeriod13


open CollatzConjecture.SignedPrefixGate CollatzConjecture.SmallPeriod

theorem check_11 : check 11 = true := by decide +kernel
theorem check_12 : check 12 = true := by decide +kernel
theorem check_13 : check 13 = true := by decide +kernel

theorem no_cycle_le_13 {p x : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 13) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) : x ≤ 2 := by
  rcases Nat.lt_or_ge p 11 with h | h
  · exact no_cycle_le_10 hp1 (by omega) hx0 hx
  · interval_cases p
    · exact small_of_check hp1 check_11 hx0 hx
    · exact small_of_check hp1 check_12 hx0 hx
    · exact small_of_check hp1 check_13 hx0 hx

end CollatzConjecture.SmallPeriod13
