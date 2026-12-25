import Mathlib
import Collatz.Community.Ledger.TwoLevelSpacing

/-!
# Two-level cycles: from `‖ℓβ‖ > 1/20000` to `dist(ℓS, KZ) > 2` (part 29, §4)

For `K ≥ 10^10`, `Λ ≤ (1 + ln K)/3` (`TwoLevelHarmonic.lam_le`) gives
`σ - β = Λ / (K ln 2) < 2·10⁻⁹` (`sigma_close`). With `TwoLevelSpacing.spacing`
(`‖ℓβ‖ > 1/20000` for `ℓ ≤ 900`) this yields `K |ℓσ - m| > 2` for every integer `m`
(`spacing_sigma`), i.e. `dist(ℓS, KZ) > 2` for `1 ≤ ℓ ≤ 900`: the spacing hypothesis of
n-87a4d9ef0f, §2 with `L = 900`.
-/

namespace CollatzConjecture.TwoLevelSigma

theorem sigma_close {K Λ : ℝ} (hK : 10 ^ 10 ≤ K) (hΛ : Λ ≤ (1 + Real.log K) / 3) :
    Λ / (K * Real.log 2) < 2 / 10 ^ 9 := by
  have hK0 : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlogK : Real.log K ≤ 34 * Real.log 2 + K / 10000000000 - 1 := by
    have h1 : Real.log K = Real.log 10000000000 + Real.log (K / 10000000000) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1
      field_simp
    have h2 : Real.log (K / 10000000000) ≤ K / 10000000000 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h34 : Real.log 17179869184 = 34 * Real.log 2 := by
      rw [show (17179869184 : ℝ) = 2 ^ 34 by norm_num, Real.log_pow]; norm_num
    have h3 : Real.log 10000000000 < 34 * Real.log 2 := by
      rw [← h34]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    rw [h1]
    linarith
  rw [div_lt_iff₀ (by positivity)]
  have e1 : (2 / 10 ^ 9 : ℝ) * K * 0.6931471803 ≤ 2 / 10 ^ 9 * (K * Real.log 2) := by
    nlinarith
  linarith

theorem spacing_sigma {σ K : ℝ} (hσ : |σ - Real.logb 2 3| < 2 / 10 ^ 9) (hK : 10 ^ 5 ≤ K)
    {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 900) (m : ℤ) :
    2 < K * |(l : ℝ) * σ - m| := by
  have hs := TwoLevelSpacing.spacing hl1 hl2 m
  have hl : (l : ℝ) ≤ 900 := by exact_mod_cast hl2
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hdiff : |(l : ℝ) * Real.logb 2 3 - m - ((l : ℝ) * σ - m)| ≤ 900 * (2 / 10 ^ 9) := by
    rw [show (l : ℝ) * Real.logb 2 3 - m - ((l : ℝ) * σ - m) = l * (Real.logb 2 3 - σ) by ring,
      abs_mul, abs_of_nonneg hl0, abs_sub_comm]
    exact mul_le_mul hl hσ.le (abs_nonneg _) (by norm_num)
  have htri := abs_sub_abs_le_abs_sub ((l : ℝ) * Real.logb 2 3 - m) ((l : ℝ) * σ - m)
  have hb : (1 : ℝ) / 20000 - 900 * (2 / 10 ^ 9) < |(l : ℝ) * σ - m| := by linarith
  nlinarith [abs_nonneg ((l : ℝ) * σ - m)]

end CollatzConjecture.TwoLevelSigma
