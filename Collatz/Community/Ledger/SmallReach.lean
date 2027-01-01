import Mathlib
import Collatz.Community.Ledger.SurviveOdd

/-!
# Small starts reach 1; a non-reaching orbit stays at or above 16

The brief n-a9bd8a5d1a §3 asks to "check directly that all starts from 1 through 15 reach 1",
so that a true violation never enters `[1,15]` and every departure counted is at least 16.

* `small_reach`: every `1 ≤ z ≤ 15` has `T^t z = 1` for some `t < 30` (`T = shortcutStep`).
* `pos_iter`: `1 ≤ z → 1 ≤ T^t z`.
* `avoid_small`: if `1 ≤ r` and `T^t r ≠ 1` for all `t`, then `16 ≤ T^t r` for all `t`.
* `nonreach_survive`: the same orbit satisfies the hypothesis of `SurviveOdd.survive` at every
  length, hence `2^ℓ 48^J T^ℓ r ≤ 147^J r` for all `ℓ`.
-/

namespace CollatzConjecture.SmallReach


open CollatzConjecture.SignedPrefixGate

theorem small_reach : ∀ z < 16, 1 ≤ z → ∃ t < 30, shortcutStep^[t] z = 1 := by
  decide +kernel

theorem pos_step {z : ℕ} (hz : 1 ≤ z) : 1 ≤ shortcutStep z := by
  rcases Nat.mod_two_eq_zero_or_one z with h | h
  · rw [TenHalvingMerger.step_of_even h]; omega
  · rw [TenHalvingMerger.step_of_odd h]; omega

theorem pos_iter : ∀ (t : ℕ) {z : ℕ}, 1 ≤ z → 1 ≤ shortcutStep^[t] z
  | 0, _, hz => hz
  | t + 1, _, hz => by
    rw [Function.iterate_succ_apply]
    exact pos_iter t (pos_step hz)

theorem avoid_small {r : ℕ} (hr : 1 ≤ r) (h : ∀ t, shortcutStep^[t] r ≠ 1) (t : ℕ) :
    16 ≤ shortcutStep^[t] r := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨s, -, hs⟩ := small_reach _ hlt (pos_iter t hr)
  exact h (s + t) (by rw [Function.iterate_add_apply, hs])

theorem nonreach_survive {r : ℕ} (hr : 1 ≤ r) (h : ∀ t, shortcutStep^[t] r ≠ 1) (ℓ : ℕ) :
    2 ^ ℓ * 48 ^ oddCount ℓ r * shortcutStep^[ℓ] r ≤ 147 ^ oddCount ℓ r * r :=
  SurviveOdd.survive ℓ r fun i _ => avoid_small hr h i

end CollatzConjecture.SmallReach
