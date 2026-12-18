import Mathlib

/-!
# The threshold `1 / (1 + log₂ (3/2))`

`1 + log₂(3/2) = log₂ 3`, so the threshold is `log₃ 2 ≈ 0.6309`.
* `threshold_eq` : `1 / (1 + logb 2 (3/2)) = logb 3 2`,
* `threshold_bounds` : `17/27 < logb 3 2 < 12/19` (from `3^17 < 2^27`, `2^19 < 3^12`), i.e. `0.6296 < · < 0.6316`,
* `lt_iff_pow` : an odd-step count `o` in `j` shortcut steps is below the threshold
  (`o < logb 3 2 · j`) iff the slope `3^o / 2^j` is below `1`.
-/

namespace CollatzConjecture.KLThreshold

open Real

theorem threshold_eq : 1 / (1 + logb 2 (3 / 2)) = logb 3 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [logb, logb, log_div (by norm_num) (by norm_num), sub_div, div_self h2.ne',
    show (1 : ℝ) + (log 3 / log 2 - 1) = log 3 / log 2 by ring, one_div, inv_div]

theorem threshold_gt : (17 : ℝ) / 27 < logb 3 2 := by
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have key := log_lt_log (by positivity) (show (3 : ℝ) ^ 17 < 2 ^ 27 by norm_num)
  rw [log_pow, log_pow] at key
  push_cast at key
  rw [logb, lt_div_iff₀ h3]
  linarith

theorem threshold_lt : logb 3 2 < (12 : ℝ) / 19 := by
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have key := log_lt_log (by positivity) (show (2 : ℝ) ^ 19 < 3 ^ 12 by norm_num)
  rw [log_pow, log_pow] at key
  push_cast at key
  rw [logb, div_lt_iff₀ h3]
  linarith

theorem threshold_bounds :
    (17 : ℝ) / 27 < 1 / (1 + logb 2 (3 / 2)) ∧ 1 / (1 + logb 2 (3 / 2)) < (12 : ℝ) / 19 := by
  rw [threshold_eq]
  exact ⟨threshold_gt, threshold_lt⟩

theorem lt_iff_pow (o j : ℕ) : (o : ℝ) < logb 3 2 * j ↔ 3 ^ o < 2 ^ j := by
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have hc : ((3 : ℝ) ^ o < 2 ^ j) ↔ 3 ^ o < 2 ^ j := by norm_cast
  rw [← hc, ← log_lt_log_iff (show (0 : ℝ) < 3 ^ o by positivity)
    (show (0 : ℝ) < 2 ^ j by positivity), log_pow, log_pow, logb, div_mul_eq_mul_div,
    lt_div_iff₀ h3]
  constructor <;> intro h <;> linarith

end CollatzConjecture.KLThreshold
