import Mathlib
import Collatz.Community.Ledger.SlopeGrowthBound

/-! # A positive cycle has an odd step

If `shortcutSlope k n = 1` (no odd step among the first `k`), then `2^k T^k n = n`.  Hence a
cycle point `n > 0` of period `k ≥ 1` has `3 ≤ shortcutSlope k n < 2^k`, so `k ≥ 2`. -/

namespace CollatzConjecture.CycleOddStep


open CollatzConjecture DyadicLiftTowerCore AffineSyncSlope SlopeGrowthBound

theorem two_pow_mul_of_slope_one : ∀ k n : ℕ, shortcutSlope k n = 1 →
    2 ^ k * shortcutStep^[k] n = n
  | 0, n, _ => by simp
  | k + 1, n, h => by
    rw [shortcutSlope] at h
    have h1 := Nat.eq_one_of_mul_eq_one_right h
    have h2 := Nat.eq_one_of_mul_eq_one_left h
    have he : Even n := by
      by_contra hn; rw [if_neg hn] at h1; omega
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ k) 2, mul_assoc,
      two_pow_mul_of_slope_one k _ h2, step_even (Nat.even_iff.mp he)]
    have := Nat.even_iff.mp he
    omega

/-- A cycle point `n > 0` of period `k ≥ 1` makes at least one odd step: `3 ≤ shortcutSlope k n`. -/
theorem three_le_slope_of_cycle {k n : ℕ} (hn : 0 < n) (hk : 0 < k)
    (h : shortcutStep^[k] n = n) : 3 ≤ shortcutSlope k n := by
  obtain ⟨e, he⟩ := slope_eq_three_pow k n
  rcases e with _ | e
  · have := two_pow_mul_of_slope_one k n (by rw [he]; rfl)
    rw [h] at this
    have h2 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have : 2 * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n (by simpa using h2)
    omega
  · rw [he, pow_succ]
    have := Nat.one_le_pow e 3 (by norm_num)
    omega

/-- Hence a positive cycle point has period at least `2`. -/
theorem two_le_period {k n : ℕ} (hn : 0 < n) (hk : 0 < k) (h : shortcutStep^[k] n = n) :
    2 ≤ k := by
  have h1 := three_le_slope_of_cycle hn hk h
  have h2 := slope_lt_of_cycle hk h
  by_contra hc
  interval_cases k
  omega

end CollatzConjecture.CycleOddStep
