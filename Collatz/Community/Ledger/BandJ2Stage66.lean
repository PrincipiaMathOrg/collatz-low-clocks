import Mathlib
import Collatz.Community.Ledger.BandJ2Stage65

/-! Stage66 lean-282e40ac071f DO NOT SUBMIT until stage65 verdict:
concrete ACDE slope identities at j=2, i=2: the ACDE slope is
coeff*(1/t - alpha) with coeff = 13/8, 47/16, 157/32 for
d = 1, 2, 3 (since 2*Up-1-Yp*Up = coeff and pA = -coeff), so
its sign is exactly the sign of 1/t - alpha.  The
gap_other(hi2)<0 assembly, concrete predicate, persistence,
gamma and StepOnS are NOT established here. -/
namespace BandJ2Stage66

theorem acde_slope_2_1 (alpha t : ℝ) :
    (1 / t) * (2 * (3 / 2) - 1 - (1 / 4) * (3 / 2)) + alpha * (-13 / 8)
      = (13 / 8) * (1 / t - alpha) := by ring

theorem acde_slope_2_2 (alpha t : ℝ) :
    (1 / t) * (2 * (9 / 4) - 1 - (1 / 4) * (9 / 4)) + alpha * (-47 / 16)
      = (47 / 16) * (1 / t - alpha) := by ring

theorem acde_slope_2_3 (alpha t : ℝ) :
    (1 / t) * (2 * (27 / 8) - 1 - (1 / 4) * (27 / 8)) + alpha * (-157 / 32)
      = (157 / 32) * (1 / t - alpha) := by ring

theorem acde_slope_2_1_pos {alpha t : ℝ} (h : alpha < 1 / t) :
    0 < (1 / t) * (2 * (3 / 2) - 1 - (1 / 4) * (3 / 2))
      + alpha * (-13 / 8) := by
  rw [acde_slope_2_1]; positivity

theorem acde_slope_2_2_pos {alpha t : ℝ} (h : alpha < 1 / t) :
    0 < (1 / t) * (2 * (9 / 4) - 1 - (1 / 4) * (9 / 4))
      + alpha * (-47 / 16) := by
  rw [acde_slope_2_2]; positivity

theorem acde_slope_2_3_pos {alpha t : ℝ} (h : alpha < 1 / t) :
    0 < (1 / t) * (2 * (27 / 8) - 1 - (1 / 4) * (27 / 8))
      + alpha * (-157 / 32) := by
  rw [acde_slope_2_3]; positivity

theorem acde_slope_2_1_neg {alpha t : ℝ} (h : 1 / t < alpha) :
    (1 / t) * (2 * (3 / 2) - 1 - (1 / 4) * (3 / 2))
      + alpha * (-13 / 8) < 0 := by
  rw [acde_slope_2_1]
  exact mul_neg_of_pos_of_neg (by norm_num) (by linarith)

theorem acde_slope_2_2_neg {alpha t : ℝ} (h : 1 / t < alpha) :
    (1 / t) * (2 * (9 / 4) - 1 - (1 / 4) * (9 / 4))
      + alpha * (-47 / 16) < 0 := by
  rw [acde_slope_2_2]
  exact mul_neg_of_pos_of_neg (by norm_num) (by linarith)

theorem acde_slope_2_3_neg {alpha t : ℝ} (h : 1 / t < alpha) :
    (1 / t) * (2 * (27 / 8) - 1 - (1 / 4) * (27 / 8))
      + alpha * (-157 / 32) < 0 := by
  rw [acde_slope_2_3]
  exact mul_neg_of_pos_of_neg (by norm_num) (by linarith)

end BandJ2Stage66
