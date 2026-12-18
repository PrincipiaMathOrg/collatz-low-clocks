import Mathlib
import Collatz.Community.Ledger.AffineSyncSlope

/-! # Growth bound along shortcut orbits, and the cycle slope bound

`T(n) + 1/2 ≥ c (n + 1/2)` with `c = 1/2` on even and `3/2` on odd steps, so after `k` steps
`shortcutSlope k n · (2n+1) ≤ 2^(k+1) T^k(n) + 1`.  On a cycle (`T^k n = n`, `k ≥ 1`) this
forces `shortcutSlope k n < 2^k`, i.e. `3^e < 2^k` for the number `e` of odd steps. -/

namespace CollatzConjecture.SlopeGrowthBound


open CollatzConjecture DyadicLiftTowerCore AffineSyncSlope

theorem slope_mul_le : ∀ k n : ℕ,
    shortcutSlope k n * (2 * n + 1) ≤ 2 ^ (k + 1) * shortcutStep^[k] n + 1
  | 0, n => by simp [shortcutSlope]
  | k + 1, n => by
    have ih := slope_mul_le k (shortcutStep n)
    have hs : 1 ≤ shortcutSlope k (shortcutStep n) := by
      obtain ⟨e, he⟩ := slope_eq_three_pow k (shortcutStep n)
      rw [he]; exact Nat.one_le_pow _ _ (by norm_num)
    have key : (if Even n then 1 else 3) * (2 * n + 1) = 4 * shortcutStep n + 1 := by
      rcases Nat.even_or_odd n with h | h
      · have h2 := Nat.even_iff.mp h
        rw [if_pos h, step_even h2]; omega
      · have h2 := Nat.odd_iff.mp h
        rw [if_neg (Nat.not_even_iff_odd.mpr h), step_odd h2]; omega
    rw [shortcutSlope, Function.iterate_succ_apply]
    have e0 : (if Even n then 1 else 3) * shortcutSlope k (shortcutStep n) * (2 * n + 1) =
        shortcutSlope k (shortcutStep n) * ((if Even n then 1 else 3) * (2 * n + 1)) := by ring
    rw [e0, key]
    generalize shortcutSlope k (shortcutStep n) = S at *
    generalize shortcutStep n = Y at *
    generalize shortcutStep^[k] Y = X at *
    have e1 : S * (4 * Y + 1) = 4 * (S * Y) + S := by ring
    have e2 : S * (2 * Y + 1) = 2 * (S * Y) + S := by ring
    have e3 : 2 ^ (k + 1 + 1) * X = 2 * (2 ^ (k + 1) * X) := by ring
    rw [e1, e3]
    rw [e2] at ih
    generalize S * Y = A at *
    generalize 2 ^ (k + 1) * X = B at *
    omega

/-- **Cycle slope bound.** A positive-period point has `shortcutSlope k n < 2^k`. -/
theorem slope_lt_of_cycle {k n : ℕ} (hk : 0 < k) (h : shortcutStep^[k] n = n) :
    shortcutSlope k n < 2 ^ k := by
  have hb := slope_mul_le k n
  rw [h] at hb
  have h2 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  by_contra hc
  push_neg at hc
  have hm : 2 ^ k * (2 * n + 1) ≤ shortcutSlope k n * (2 * n + 1) := Nat.mul_le_mul_right _ hc
  have e4 : 2 ^ k * (2 * n + 1) = 2 ^ (k + 1) * n + 2 ^ k := by ring
  rw [e4] at hm
  generalize shortcutSlope k n * (2 * n + 1) = A at *
  generalize 2 ^ (k + 1) * n = B at *
  generalize 2 ^ k = C at *
  omega

/-- The same with the odd-step count: on a cycle of period `k ≥ 1` with `e` odd steps,
`3^e < 2^k`. -/
theorem three_pow_lt_of_cycle {k n e : ℕ} (hk : 0 < k) (h : shortcutStep^[k] n = n)
    (he : shortcutSlope k n = 3 ^ e) : 3 ^ e < 2 ^ k :=
  he ▸ slope_lt_of_cycle hk h

end CollatzConjecture.SlopeGrowthBound
