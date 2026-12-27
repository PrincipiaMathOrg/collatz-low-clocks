import Mathlib

/-! Paired-Var/Frechet/corr-shift/autocorr-mean/beta-r/CIF finite
algebra (lean-d prep for lean-d33dfe01e6bb, thinking-f delegate).
Abstract finite algebra only: persistence, gamma, StepOnS and any
Collatz instantiation are NOT established. -/

namespace PairedVarFrechet

theorem var_diff_57 : 2 - 2 * (57 / 100 : ℝ) = 43 / 50 := by norm_num
theorem var_diff_89 : 2 - 2 * (89 / 100 : ℝ) = 11 / 50 := by norm_num
theorem var_diff_95 : 2 - 2 * (95 / 100 : ℝ) = 1 / 10 := by norm_num
theorem var_sum_95 : 2 + 2 * (95 / 100 : ℝ) = 39 / 10 := by norm_num
theorem var_ratio_39 : (39 / 10 : ℝ) / (1 / 10) = 39 := by norm_num
theorem var_sa2_sd1_half : (4 : ℝ) + 1 - 2 * (1 / 2) * 2 = 3 := by norm_num
theorem var_sa2_sd1_full : (4 : ℝ) + 1 - 4 = 1 := by norm_num

theorem frechet_sq : (1 / 10 : ℝ) ^ 2 = 1 / 100 := by norm_num
theorem frechet_min : min (1 / 10 : ℝ) (1 / 10) = 1 / 10 := by norm_num
theorem frechet_max : max (0 : ℝ) (1 / 10 + 1 / 10 - 1) = 0 := by norm_num
theorem frechet_cond_indep : (1 / 100 : ℝ) / (1 / 10) = 1 / 10 := by norm_num
theorem frechet_cond_full : (1 / 10 : ℝ) / (1 / 10) = 1 := by norm_num
theorem frechet_union : (1 / 10 : ℝ) + 1 / 10 - 1 / 100 = 19 / 100 := by norm_num

theorem corr_shift_counts :
    (({-1, 1} : Finset ℤ).filter (fun u => 0 < u)).card = 1
      ∧ (({-1, 1} : Finset ℤ).filter (fun u => 0 < u + 2)).card = 2
      ∧ (({-1, 1} : Finset ℤ).filter (fun u => 0 < u - 2)).card = 0 := by
  decide

theorem autocorr_mean_pos : (1 + 9 / 10 : ℝ) / 2 = 19 / 20 := by norm_num
theorem autocorr_mean_neg : (1 - 9 / 10 : ℝ) / 2 = 1 / 20 := by norm_num
theorem autocorr_ar1_n4 :
    (4 + 2 * (3 / 2 + 1 / 2 + 1 / 8) : ℝ) / 16 = 33 / 64 := by norm_num

theorem beta_r_1 : (3 / 5 : ℝ) * (1 / 10) = 3 / 50 := by norm_num
theorem beta_r_2 : (7 / 10 : ℝ) * (1 / 5) = 7 / 50 := by norm_num
theorem beta_r_sq_lo : (9 / 10 : ℝ) ^ 2 = 81 / 100 := by norm_num
theorem beta_r_sq_hi : (11 / 10 : ℝ) ^ 2 = 121 / 100 := by norm_num
theorem beta_r_3 : (2 / 5 : ℝ) * (1 / 2) = 1 / 5 := by norm_num

theorem cif_1 : (1 / 4 : ℝ) + (1 / 2) * (1 / 4) = 3 / 8 := by norm_num
theorem cif_sum : (3 / 8 : ℝ) + 3 / 8 + 1 / 4 = 1 := by norm_num
theorem cif_comp : 1 - (3 / 4 : ℝ) ^ 2 = 7 / 16 := by norm_num
theorem cif_cond : (1 / 4 : ℝ) / (1 / 2) = 1 / 2 := by norm_num

end PairedVarFrechet
