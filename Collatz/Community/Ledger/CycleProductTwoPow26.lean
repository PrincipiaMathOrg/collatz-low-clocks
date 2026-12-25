import Mathlib
import Collatz.Community.Ledger.CycleShortPeriodThousand

/-! # Product-test certificates at `m = 2^26 + 1` for periods `22619 … 23672`

`P k`: with `e = E k = ⌊k log 2 / log 3⌋`, `3^e < 2^k ≤ 3^(e+1)` and
`(3m+1)^e < 2^k m^e` at `m = 67108865`. The test first fails at `k = 23673` (`e = 14936`). -/

namespace CollatzConjecture.CycleProductTwoPow26


open CycleShortPeriodThousand

/-- The arithmetic facts needed at period `k`. -/
abbrev P (k : ℕ) : Prop := 3 ^ E k < 2 ^ k ∧ 2 ^ k ≤ 3 ^ (E k + 1) ∧
    (3 * (67108864 + 1) + 1) ^ E k < 2 ^ k * (67108864 + 1) ^ E k

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric0 : ∀ k < 1000, P (22619 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric1 : ∀ k < 54, P (23619 + k) := by
  decide +kernel

theorem numeric (k : ℕ) (h1 : 22619 ≤ k) (h2 : k ≤ 23672) : P k := by
  have e : ∀ a, a ≤ k → a + (k - a) = k := fun a h => by omega
  rcases Nat.lt_or_ge k 23619 with _ | _
  · have h := numeric0 (k - 22619) (by omega)
    rwa [e 22619 (by omega)] at h
  · have h := numeric1 (k - 23619) (by omega)
    rwa [e 23619 (by omega)] at h

set_option maxHeartbeats 0 in
/-- At most `14935` odd steps fail the product test at `k = 23673`. -/
theorem numeric_odd : (3 * 67108865 + 1) ^ 14935 < 2 ^ 23673 * 67108865 ^ 14935 := by
  decide +kernel

end CollatzConjecture.CycleProductTwoPow26
