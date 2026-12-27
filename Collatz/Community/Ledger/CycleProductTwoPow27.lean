import Mathlib
import Collatz.Community.Ledger.CycleShortPeriodThousand

/-! # Product-test certificates at `m = 2^27 + 1` for periods `23673 … 24726`

`P k`: with `e = E k = ⌊k log 2 / log 3⌋`, `3^e < 2^k ≤ 3^(e+1)` and
`(3m+1)^e < 2^k m^e` at `m = 134217729`. The test first fails at `k = 24727` (`e = 15601`). -/

namespace CollatzConjecture.CycleProductTwoPow27


open CycleShortPeriodThousand

/-- The arithmetic facts needed at period `k`. -/
abbrev P (k : ℕ) : Prop := 3 ^ E k < 2 ^ k ∧ 2 ^ k ≤ 3 ^ (E k + 1) ∧
    (3 * (134217728 + 1) + 1) ^ E k < 2 ^ k * (134217728 + 1) ^ E k

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric0 : ∀ k < 1000, P (23673 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric1 : ∀ k < 54, P (24673 + k) := by
  decide +kernel

theorem numeric (k : ℕ) (h1 : 23673 ≤ k) (h2 : k ≤ 24726) : P k := by
  have e : ∀ a, a ≤ k → a + (k - a) = k := fun a h => by omega
  rcases Nat.lt_or_ge k 24673 with _ | _
  · have h := numeric0 (k - 23673) (by omega)
    rwa [e 23673 (by omega)] at h
  · have h := numeric1 (k - 24673) (by omega)
    rwa [e 24673 (by omega)] at h

set_option maxHeartbeats 0 in
/-- At most `15600` odd steps fail the product test at `k = 24727`. -/
theorem numeric_odd : (3 * 134217729 + 1) ^ 15600 < 2 ^ 24727 * 134217729 ^ 15600 := by
  decide +kernel

end CollatzConjecture.CycleProductTwoPow27
