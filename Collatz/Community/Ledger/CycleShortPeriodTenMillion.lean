import Mathlib
import Collatz.Community.Ledger.DescentTenMillion

/-! # No nontrivial cycle of period at most 17348, for `collatzStep`

`DescentTenMillion.descent` (every `2 ≤ x ≤ 10^7` falls below itself) is the descent bound in
`CycleShortPeriodHundred.contains_one_of_descent`. The product test
`(3 · 10000001 + 1)^e < 2^k · 10000001^e` at `e = ⌊k log 2 / log 3⌋` holds for every `k ≤ 17348`
(it first fails at `k = 17349`, `e = 10946`). So every positive `collatzStep` periodic point of
period `0 < p ≤ 17348` is `1`, `2` or `4` (`periodic_point`). -/

namespace CollatzConjecture.CycleShortPeriodTenMillion


open CollatzConjecture CycleShortPeriodHundred CycleShortPeriodThousand

/-- The arithmetic facts needed at period `k`. -/
abbrev P (k : ℕ) : Prop := 3 ^ E k < 2 ^ k ∧ 2 ^ k ≤ 3 ^ (E k + 1) ∧
    (3 * (10000000 + 1) + 1) ^ E k < 2 ^ k * (10000000 + 1) ^ E k

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric0 : ∀ k < 1000, P (4701 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric1 : ∀ k < 1000, P (5701 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric2 : ∀ k < 1000, P (6701 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric3 : ∀ k < 1000, P (7701 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric4 : ∀ k < 1000, P (8701 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric5 : ∀ k < 1000, P (9701 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric6 : ∀ k < 1000, P (10701 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric7 : ∀ k < 1000, P (11701 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric8 : ∀ k < 1000, P (12701 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric9 : ∀ k < 1000, P (13701 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric10 : ∀ k < 1000, P (14701 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric11 : ∀ k < 1000, P (15701 + k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem numeric12 : ∀ k < 648, P (16701 + k) := by
  decide +kernel

theorem numeric (k : ℕ) (h1 : 4701 ≤ k) (h2 : k ≤ 17348) : P k := by
  have e : ∀ a, a ≤ k → a + (k - a) = k := fun a h => by omega
  rcases Nat.lt_or_ge k 5701 with _ | _
  · have h := numeric0 (k - 4701) (by omega)
    rwa [e 4701 (by omega)] at h
  rcases Nat.lt_or_ge k 6701 with _ | _
  · have h := numeric1 (k - 5701) (by omega)
    rwa [e 5701 (by omega)] at h
  rcases Nat.lt_or_ge k 7701 with _ | _
  · have h := numeric2 (k - 6701) (by omega)
    rwa [e 6701 (by omega)] at h
  rcases Nat.lt_or_ge k 8701 with _ | _
  · have h := numeric3 (k - 7701) (by omega)
    rwa [e 7701 (by omega)] at h
  rcases Nat.lt_or_ge k 9701 with _ | _
  · have h := numeric4 (k - 8701) (by omega)
    rwa [e 8701 (by omega)] at h
  rcases Nat.lt_or_ge k 10701 with _ | _
  · have h := numeric5 (k - 9701) (by omega)
    rwa [e 9701 (by omega)] at h
  rcases Nat.lt_or_ge k 11701 with _ | _
  · have h := numeric6 (k - 10701) (by omega)
    rwa [e 10701 (by omega)] at h
  rcases Nat.lt_or_ge k 12701 with _ | _
  · have h := numeric7 (k - 11701) (by omega)
    rwa [e 11701 (by omega)] at h
  rcases Nat.lt_or_ge k 13701 with _ | _
  · have h := numeric8 (k - 12701) (by omega)
    rwa [e 12701 (by omega)] at h
  rcases Nat.lt_or_ge k 14701 with _ | _
  · have h := numeric9 (k - 13701) (by omega)
    rwa [e 13701 (by omega)] at h
  rcases Nat.lt_or_ge k 15701 with _ | _
  · have h := numeric10 (k - 14701) (by omega)
    rwa [e 14701 (by omega)] at h
  rcases Nat.lt_or_ge k 16701 with _ | _
  · have h := numeric11 (k - 15701) (by omega)
    rwa [e 15701 (by omega)] at h
  · have h := numeric12 (k - 16701) (by omega)
    rwa [e 16701 (by omega)] at h

theorem contains_one {k n : ℕ} (hk : 0 < k) (hkK : k ≤ 17348) (hn : 0 < n)
    (hc : shortcutStep^[k] n = n) : ∃ i < k, shortcutStep^[i] n = 1 := by
  rcases Nat.lt_or_ge k 4701 with h | h
  · exact CycleShortPeriodMillion.contains_one hk (by omega) hn hc
  refine contains_one_of_descent DescentTenMillion.descent (fun e h3 => ?_) hk hn hc
  obtain ⟨-, hup, hnum⟩ := numeric k h hkK
  have he : e ≤ E k := by
    have := lt_of_lt_of_le h3 hup
    exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by norm_num)).mp this)
  exact pow_mono he hnum

/-- **Bounded `NoNontrivialCycle`** for periods up to `17348`. -/
theorem periodic_point (n p : ℕ) (hn : 0 < n) (hp0 : 0 < p) (hp : p ≤ 17348)
    (hc : collatzStep^[p] n = n) : n = 1 ∨ n = 2 ∨ n = 4 :=
  periodic_point_of (fun _ _ hk hkK hn hc => contains_one hk hkK hn hc) n p hn hp0 hp hc

end CollatzConjecture.CycleShortPeriodTenMillion
