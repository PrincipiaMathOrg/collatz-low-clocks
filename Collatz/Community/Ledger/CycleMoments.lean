import Mathlib
import Collatz.Community.Ledger.SignedPairs

/-!
# Second-moment identity on cycles

`step_sq`: `4 (T y)^2 = y^2 + (y mod 2)(8 y^2 + 6 y + 1)`.
`cycle_sq`: on a periodic point, with `Q = ∑ x_i^2`, `Q_odd = ∑ [x_i odd] x_i^2`,
`S_odd = ∑ [x_i odd] x_i`: `3 Q = 8 Q_odd + 6 S_odd + K`.
Equivalently `3 Q_even = 5 Q_odd + 6 S_odd + K`. Sign-sensitive (for `3x - 1`: `- 6 S_odd + K`).
-/

namespace CollatzConjecture.CycleMoments


open Finset CollatzConjecture.SignedPrefixGate

theorem step_sq (y : ℕ) :
    4 * shortcutStep y ^ 2 = y ^ 2 + (y % 2) * (8 * y ^ 2 + 6 * y + 1) := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, y = 2 * q := ⟨y / 2, by omega⟩
    rw [TenHalvingMerger.step_of_even h, h, Nat.mul_div_cancel_left _ (by norm_num)]
    ring
  · obtain ⟨q, rfl⟩ : ∃ q, y = 2 * q + 1 := ⟨y / 2, by omega⟩
    have e : (3 * (2 * q + 1) + 1) / 2 = 3 * q + 2 := by omega
    rw [TenHalvingMerger.step_of_odd h, h, e]
    ring

theorem cycle_sq {p x : ℕ} (hx : shortcutStep^[p] x = x) :
    3 * ∑ i ∈ range p, (shortcutStep^[i] x) ^ 2 =
      8 * ∑ i ∈ range p, (shortcutStep^[i] x % 2) * (shortcutStep^[i] x) ^ 2 +
      6 * ∑ i ∈ range p, (shortcutStep^[i] x % 2) * shortcutStep^[i] x + oddCount p x := by
  have hs : ∑ i ∈ range p, (shortcutStep^[i + 1] x) ^ 2 =
      ∑ i ∈ range p, (shortcutStep^[i] x) ^ 2 := by
    have h1 := sum_range_succ (fun i => (shortcutStep^[i] x) ^ 2) p
    have h2 := sum_range_succ' (fun i => (shortcutStep^[i] x) ^ 2) p
    simp only [hx, Function.iterate_zero, id] at h1 h2
    omega
  have key : 4 * ∑ i ∈ range p, (shortcutStep^[i + 1] x) ^ 2 =
      ∑ i ∈ range p, (shortcutStep^[i] x) ^ 2 +
      8 * ∑ i ∈ range p, (shortcutStep^[i] x % 2) * (shortcutStep^[i] x) ^ 2 +
      6 * ∑ i ∈ range p, (shortcutStep^[i] x % 2) * shortcutStep^[i] x +
      ∑ i ∈ range p, shortcutStep^[i] x % 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Function.iterate_succ_apply', step_sq]
    ring
  rw [hs, ← SignedPairs.oddCount_eq_sum] at key
  omega

end CollatzConjecture.CycleMoments
