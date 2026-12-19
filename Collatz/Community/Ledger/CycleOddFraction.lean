import Mathlib
import Collatz.Community.Ledger.CycleProductBound

/-! # At least half the steps of a positive cycle are odd

From `CycleProductBound.cycle_pow_le` with `m = 1` (`2^k ≤ 4^e`): a cycle `T^k n = n` with
`n > 0` has `k ≤ 2 e`, `e` its number of odd steps (`le_two_mul_odd`).  If no point of the cycle
is `1` (so every point is `≥ 2`), `2^(k+e) ≤ 7^e` (`two_pow_le_seven_pow`). -/

namespace CollatzConjecture.CycleOddFraction


open CollatzConjecture CycleProductBound Finset

theorem step_pos {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  unfold shortcutStep
  split_ifs with h
  · rw [Nat.even_iff] at h
    omega
  · omega

theorem iterate_pos {n : ℕ} (hn : 0 < n) : ∀ i, 0 < shortcutStep^[i] n
  | 0 => hn
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact step_pos (iterate_pos hn i)

theorem le_two_mul_odd {k n : ℕ} (hn : 0 < n) (hc : shortcutStep^[k] n = n) :
    k ≤ 2 * ∑ i ∈ range k, shortcutStep^[i] n % 2 := by
  have h := cycle_pow_le (le_refl 1) hc (fun i _ => iterate_pos hn i)
  rw [one_pow, mul_one, show 3 * 1 + 1 = 2 ^ 2 by norm_num, ← pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

theorem two_pow_le_seven_pow {k n : ℕ} (hc : shortcutStep^[k] n = n)
    (h2 : ∀ i < k, 2 ≤ shortcutStep^[i] n) :
    2 ^ (k + ∑ i ∈ range k, shortcutStep^[i] n % 2) ≤ 7 ^ ∑ i ∈ range k, shortcutStep^[i] n % 2 := by
  have h := cycle_pow_le (by norm_num : 1 ≤ 2) hc h2
  rwa [pow_add]

end CollatzConjecture.CycleOddFraction
