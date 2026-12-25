import Mathlib
import Collatz.Community.Ledger.BandJ2Stage66

/-! Stage67 lean-282e40ac071f DO NOT SUBMIT until stage66 verdict:
ACDE gap sign off the root at j=2, i=2: if alpha < 1/t the ACDE
gap is strictly increasing in c, negative below hi2 and positive
above hi2; if 1/t < alpha it is strictly decreasing.  The
gap_other(hi2)<0 assembly, concrete predicate, persistence,
gamma and StepOnS are NOT established here. -/
namespace BandJ2Stage67

open BandJ2Stage61 BandJ2Stage62 BandJ2Stage63 BandJ2Stage65
  BandJ2Stage66

theorem gapACDE_2_1_neg_below_hi2 {alpha t c : ℝ} (ht : t ≠ 0)
    (h : alpha < 1 / t) (hc : c < 22 / 13 - (32 / 13) * t) :
    gapACDE (-13 / 8) (1 / 4) (3 / 2) 1 alpha (alpha * t) (1 / t) c
      < 0 := by
  rw [gapACDE_2_1_eq_slope_mul ht, acde_slope_2_1]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

theorem gapACDE_2_2_neg_below_hi2 {alpha t c : ℝ} (ht : t ≠ 0)
    (h : alpha < 1 / t) (hc : c < 50 / 47 - (64 / 47) * t) :
    gapACDE (-47 / 16) (1 / 4) (9 / 4) 1 alpha (alpha * t) (1 / t) c
      < 0 := by
  rw [gapACDE_2_2_eq_slope_mul ht, acde_slope_2_2]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

theorem gapACDE_2_3_neg_below_hi2 {alpha t c : ℝ} (ht : t ≠ 0)
    (h : alpha < 1 / t) (hc : c < 118 / 157 - (128 / 157) * t) :
    gapACDE (-157 / 32) (1 / 4) (27 / 8) 1 alpha (alpha * t) (1 / t) c
      < 0 := by
  rw [gapACDE_2_3_eq_slope_mul ht, acde_slope_2_3]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

theorem gapACDE_2_1_pos_above_hi2 {alpha t c : ℝ} (ht : t ≠ 0)
    (h : alpha < 1 / t) (hc : 22 / 13 - (32 / 13) * t < c) :
    0 < gapACDE (-13 / 8) (1 / 4) (3 / 2) 1 alpha (alpha * t) (1 / t) c := by
  rw [gapACDE_2_1_eq_slope_mul ht, acde_slope_2_1]
  exact mul_pos (by positivity) (by linarith)

theorem gapACDE_2_2_pos_above_hi2 {alpha t c : ℝ} (ht : t ≠ 0)
    (h : alpha < 1 / t) (hc : 50 / 47 - (64 / 47) * t < c) :
    0 < gapACDE (-47 / 16) (1 / 4) (9 / 4) 1 alpha (alpha * t) (1 / t) c := by
  rw [gapACDE_2_2_eq_slope_mul ht, acde_slope_2_2]
  exact mul_pos (by positivity) (by linarith)

theorem gapACDE_2_3_pos_above_hi2 {alpha t c : ℝ} (ht : t ≠ 0)
    (h : alpha < 1 / t) (hc : 118 / 157 - (128 / 157) * t < c) :
    0 < gapACDE (-157 / 32) (1 / 4) (27 / 8) 1 alpha (alpha * t) (1 / t) c := by
  rw [gapACDE_2_3_eq_slope_mul ht, acde_slope_2_3]
  exact mul_pos (by positivity) (by linarith)

end BandJ2Stage67
