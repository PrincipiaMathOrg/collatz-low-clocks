import Mathlib
import Collatz.Community.Ledger.CycleShortPeriodThousand

/-! # Product-test certificates at `m = 2^25 + 1` for periods `19457 … 22618`

`P k`: with `e = E k = ⌊k log 2 / log 3⌋`, `3^e < 2^k ≤ 3^(e+1)` and
`(3m+1)^e < 2^k m^e` at `m = 33554433`. The test first fails at `k = 22619` (`e = 14271`). -/

namespace CollatzConjecture.CycleProductTwoPow25

open CycleShortPeriodThousand

/-- The arithmetic facts needed at period `k`. -/
abbrev P (k : ℕ) : Prop := 3 ^ E k < 2 ^ k ∧ 2 ^ k ≤ 3 ^ (E k + 1) ∧
    (3 * (33554432 + 1) + 1) ^ E k < 2 ^ k * (33554432 + 1) ^ E k

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric0 : ∀ k < 1000, P (19457 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric1 : ∀ k < 1000, P (20457 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric2 : ∀ k < 1000, P (21457 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric3 : ∀ k < 162, P (22457 + k) := by
  decide +kernel

theorem numeric (k : ℕ) (h1 : 19457 ≤ k) (h2 : k ≤ 22618) : P k := by
  have e : ∀ a, a ≤ k → a + (k - a) = k := fun a h => by omega
  rcases Nat.lt_or_ge k 20457 with _ | _
  · have h := numeric0 (k - 19457) (by omega)
    rwa [e 19457 (by omega)] at h
  rcases Nat.lt_or_ge k 21457 with _ | _
  · have h := numeric1 (k - 20457) (by omega)
    rwa [e 20457 (by omega)] at h
  rcases Nat.lt_or_ge k 22457 with _ | _
  · have h := numeric2 (k - 21457) (by omega)
    rwa [e 21457 (by omega)] at h
  · have h := numeric3 (k - 22457) (by omega)
    rwa [e 22457 (by omega)] at h

set_option maxHeartbeats 0 in
/-- At most `14270` odd steps fail the product test at `k = 22619`. -/
theorem numeric_odd : (3 * 33554433 + 1) ^ 14270 < 2 ^ 22619 * 33554433 ^ 14270 := by
  decide +kernel

end CollatzConjecture.CycleProductTwoPow25
