import Mathlib
import Collatz.Community.Ledger.CycleShortPeriodThousand

/-! # Product-test certificates at `m = 2^24 + 1` for periods `17349 … 19456`

`P k`: with `e = E k = ⌊k log 2 / log 3⌋`, `3^e < 2^k ≤ 3^(e+1)` and
`(3m+1)^e < 2^k m^e` at `m = 16777217`. The test first fails at `k = 19457` (`e = 12276`). -/

namespace CollatzConjecture.CycleProductTwoPow24

open CycleShortPeriodThousand

/-- The arithmetic facts needed at period `k`. -/
abbrev P (k : ℕ) : Prop := 3 ^ E k < 2 ^ k ∧ 2 ^ k ≤ 3 ^ (E k + 1) ∧
    (3 * (16777216 + 1) + 1) ^ E k < 2 ^ k * (16777216 + 1) ^ E k

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric0 : ∀ k < 1000, P (17349 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric1 : ∀ k < 1000, P (18349 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric2 : ∀ k < 108, P (19349 + k) := by
  decide +kernel

theorem numeric (k : ℕ) (h1 : 17349 ≤ k) (h2 : k ≤ 19456) : P k := by
  have e : ∀ a, a ≤ k → a + (k - a) = k := fun a h => by omega
  rcases Nat.lt_or_ge k 18349 with _ | _
  · have h := numeric0 (k - 17349) (by omega)
    rwa [e 17349 (by omega)] at h
  rcases Nat.lt_or_ge k 19349 with _ | _
  · have h := numeric1 (k - 18349) (by omega)
    rwa [e 18349 (by omega)] at h
  · have h := numeric2 (k - 19349) (by omega)
    rwa [e 19349 (by omega)] at h

set_option maxHeartbeats 0 in
/-- At most `12275` odd steps fail the product test at `k = 19457`. -/
theorem numeric_odd : (3 * 16777217 + 1) ^ 12275 < 2 ^ 19457 * 16777217 ^ 12275 := by
  decide +kernel

end CollatzConjecture.CycleProductTwoPow24
