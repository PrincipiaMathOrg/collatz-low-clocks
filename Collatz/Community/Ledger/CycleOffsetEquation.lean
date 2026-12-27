import Mathlib
import Collatz.Community.Ledger.SlopeGrowthBound
import Collatz.Community.Ledger.ParityVectorBijection

/-! # The cycle equation with a class-invariant offset (Böhm–Sontacchi)

`offset k n = 2^k T^k(n) - shortcutSlope k n · n` is nonnegative and depends only on
`n mod 2^k`.  On a cycle `T^k n = n` (`k ≥ 1`) this gives
`(2^k - shortcutSlope k r) · n = offset k r` with `r = n mod 2^k`, hence `n ≤ offset k r`:
every cycle point of period `k` is bounded by a finite table over `r < 2^k`. -/

namespace CollatzConjecture.CycleOffsetEquation


open CollatzConjecture AffineSyncSlope SlopeGrowthBound ParityVectorBijection

/-- The offset of `T^k` on the class of `n`. -/
def offset (k n : ℕ) : ℕ := 2 ^ k * shortcutStep^[k] n - shortcutSlope k n * n

theorem slope_mul_le_pow (k n : ℕ) : shortcutSlope k n * n ≤ 2 ^ k * shortcutStep^[k] n := by
  have h := slope_mul_le k n
  have hs : 1 ≤ shortcutSlope k n := by
    obtain ⟨e, he⟩ := slope_eq_three_pow k n
    rw [he]; exact Nat.one_le_pow _ _ (by norm_num)
  have e1 : shortcutSlope k n * (2 * n + 1) = 2 * (shortcutSlope k n * n) + shortcutSlope k n := by
    ring
  have e2 : 2 ^ (k + 1) * shortcutStep^[k] n = 2 * (2 ^ k * shortcutStep^[k] n) := by ring
  rw [e1, e2] at h
  generalize shortcutSlope k n * n = A at *
  generalize 2 ^ k * shortcutStep^[k] n = B at *
  omega

theorem offset_add (k r t : ℕ) : offset k (r + 2 ^ k * t) = offset k r := by
  have hs : shortcutSlope k (r + 2 ^ k * t) = shortcutSlope k r :=
    slope_congr (by rw [Nat.add_mul_mod_self_left])
  unfold offset
  rw [shortcutIterate_add_pow, hs]
  have e1 : 2 ^ k * (shortcutStep^[k] r + shortcutSlope k r * t) =
      2 ^ k * shortcutStep^[k] r + shortcutSlope k r * (2 ^ k * t) := by ring
  have e2 : shortcutSlope k r * (r + 2 ^ k * t) =
      shortcutSlope k r * r + shortcutSlope k r * (2 ^ k * t) := by ring
  rw [e1, e2]
  omega

theorem offset_mod (k n : ℕ) : offset k n = offset k (n % 2 ^ k) := by
  conv_lhs => rw [← Nat.mod_add_div n (2 ^ k)]
  exact offset_add k _ _

/-- **Cycle equation.** -/
theorem cycle_eq {k n : ℕ} (h : shortcutStep^[k] n = n) :
    (2 ^ k - shortcutSlope k (n % 2 ^ k)) * n = offset k (n % 2 ^ k) := by
  rw [← offset_mod, ← slope_congr (Nat.mod_mod n (2 ^ k)).symm, offset, h, Nat.sub_mul]

/-- Every cycle point of period `k ≥ 1` is at most the offset of its class. -/
theorem le_offset_of_cycle {k n : ℕ} (hk : 0 < k) (h : shortcutStep^[k] n = n) :
    n ≤ offset k (n % 2 ^ k) := by
  have hlt := slope_lt_of_cycle hk h
  rw [slope_congr (Nat.mod_mod n (2 ^ k)).symm] at hlt
  rw [← cycle_eq h]
  have : 1 ≤ 2 ^ k - shortcutSlope k (n % 2 ^ k) := by omega
  calc n = 1 * n := (one_mul n).symm
    _ ≤ _ := Nat.mul_le_mul_right n this

end CollatzConjecture.CycleOffsetEquation
