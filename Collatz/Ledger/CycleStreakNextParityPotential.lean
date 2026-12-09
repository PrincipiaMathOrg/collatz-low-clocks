import Collatz.Ledger.CycleNativeEpisodeStreak

namespace CollatzConjecture

/-- A rational upper bound for the slope exponent used in the next-run estimate. -/
theorem log_three_le_317_div_200_mul_log_two :
    Real.log 3 ≤ (317 / 200 : ℝ) * Real.log 2 := by
  have hpow : (3 : ℝ) ^ 200 ≤ (2 : ℝ) ^ 317 := by
    rw [show (317 : ℕ) = 200 + 117 by decide, pow_add]
    norm_num
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ (200 : ℕ)) hpow
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

/-- The next odd run constrains the potential increase of an expanding streak. -/
theorem nativeShortcutEpisode_expanding_nextParityPotential
    {H Hnext m mnext : ℝ} (e : ℕ) (he : 0 < e)
    (hm₀ : 0 ≤ m) (hmnext₀ : 0 ≤ mnext) (hm : m ≤ H) (hmnext : mnext ≤ Hnext)
    (hclock : (e : ℝ) * m + min m mnext ≤ (317 / 200 : ℝ) * m + H)
    (hheight : Hnext ≤ H + (117 / 200 : ℝ) * (e : ℝ) * m) :
    Hnext + (2 / 9 : ℝ) * mnext ≤ (97 / 50 : ℝ) * (H + (2 / 9 : ℝ) * m) := by
  have he₁ : (1 : ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by omega)
  by_cases horder : m ≤ mnext
  · rw [min_eq_left horder] at hclock
    have hslack : 0 ≤ (e : ℝ) / 360 + 1009 / 90000 := by linarith
    have hweighted : ((143 / 200 : ℝ) * (e : ℝ) - 97 / 225) * m ≤ (323 / 450 : ℝ) * H := by
      nlinarith [mul_nonneg hslack hm₀]
    nlinarith
  · rw [min_eq_right (le_of_not_ge horder)] at hclock
    have hweighted : ((653 / 1800 : ℝ) * (e : ℝ) - 71 / 900) * m ≤ (323 / 450 : ℝ) * H := by
      by_cases he₂ : e ≤ 2
      · have he₂' : (e : ℝ) ≤ 2 := by exact_mod_cast he₂
        nlinarith [mul_nonneg (sub_nonneg.mpr he₂') hm₀]
      · have he₃ : (3 : ℝ) ≤ e := by exact_mod_cast (show 3 ≤ e by omega)
        have hslack : 0 ≤ (639 / 1800 : ℝ) * (e : ℝ) - 95291 / 90000 := by linarith
        nlinarith [mul_nonneg hslack hm₀]
    nlinarith

/-- Integer repetition counts sharpen the expanding odd-clock bound. -/
theorem nativeShortcutEpisode_expanding_streak_clock_le
    {H m : ℝ} (e : ℕ) (hm₀ : 0 ≤ m) (hm : m ≤ H)
    (hclock : (e : ℝ) * m ≤ (317 / 200 : ℝ) * m + H) :
    (e : ℝ) * m ≤ (17 / 8 : ℝ) * H := by
  by_cases he₂ : e ≤ 2
  · have he₂' : (e : ℝ) ≤ 2 := by exact_mod_cast he₂
    nlinarith [mul_nonneg (sub_nonneg.mpr he₂') hm₀]
  · have he₃ : (3 : ℝ) ≤ e := by exact_mod_cast (show 3 ≤ e by omega)
    have hslack : 0 ≤ (9 / 8 : ℝ) * (e : ℝ) - 5389 / 1600 := by linarith
    nlinarith [mul_nonneg hslack hm₀]

/-- The exact numerical coefficient for 28 streaks with a final contraction. -/
theorem nativeShortcutEpisode_twentyEight_nextParity_factor_lt :
    (579 : ℝ) * ((11 / 9 : ℝ) *
      ((17 / 8 : ℝ) * (∑ i ∈ Finset.range 27, (97 / 50 : ℝ) ^ i) + (97 / 50 : ℝ) ^ 27) + 1) <
      137500000000 := by
  norm_num [Finset.sum_range_succ]

#print axioms log_three_le_317_div_200_mul_log_two
#print axioms nativeShortcutEpisode_expanding_nextParityPotential
#print axioms nativeShortcutEpisode_expanding_streak_clock_le
#print axioms nativeShortcutEpisode_twentyEight_nextParity_factor_lt

end CollatzConjecture
