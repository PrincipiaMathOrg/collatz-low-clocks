import Mathlib
import Collatz.Community.Ledger.SmallPeriod13

/-!
# No nontrivial cycle of period ≤ 15

Extends `SmallPeriod13.no_cycle_le_13` with kernel-checked certificates `check p`, `p = 14, 15`
(`p = 16` exceeds the build server's time limit for `decide +kernel`).
-/

namespace CollatzConjecture.SmallPeriod15


open CollatzConjecture.SignedPrefixGate CollatzConjecture.SmallPeriod

theorem check_14 : check 14 = true := by decide +kernel
theorem check_15 : check 15 = true := by decide +kernel

theorem no_cycle_le_15 {p x : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 15) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) : x ≤ 2 := by
  rcases Nat.lt_or_ge p 14 with h | h
  · exact SmallPeriod13.no_cycle_le_13 hp1 (by omega) hx0 hx
  · interval_cases p
    · exact small_of_check hp1 check_14 hx0 hx
    · exact small_of_check hp1 check_15 hx0 hx

end CollatzConjecture.SmallPeriod15
