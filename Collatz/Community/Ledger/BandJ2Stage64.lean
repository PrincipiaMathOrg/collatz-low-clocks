import Mathlib
import Collatz.Community.Ledger.BandJ2Stage63

/-! Stage64 lean-282e40ac071f DO NOT SUBMIT until stage63 verdict:
concrete j=2, i=2 slope signs.  DEAC slopes are
-(3/2)alpha+3/4, -(21/8)alpha+3/4, -(69/16)alpha+3/4 (negative
for alpha > 1/2, 2/7, 4/23 respectively, exact thresholds);
EACD slopes are coeff*(1-alpha) with coeff = 13/8, 47/16,
157/32 (negative iff alpha > 1).  Hence for alpha > 1 all six
DEAC/EACD generic gaps are strictly decreasing in c.  The
gap_other(hi2)<0 assembly, concrete predicate, persistence,
gamma and StepOnS are NOT established here. -/
namespace BandJ2Stage64

open BandJ2Stage61 BandJ2Stage63

theorem deac_slope_2_1_neg {alpha : ℝ} (h : 1 / 2 < alpha) :
    alpha * (-3 / 2) + (1 - 1 / 4) < 0 := by linarith

theorem deac_slope_2_2_neg {alpha : ℝ} (h : 2 / 7 < alpha) :
    alpha * (-21 / 8) + (1 - 1 / 4) < 0 := by linarith

theorem deac_slope_2_3_neg {alpha : ℝ} (h : 4 / 23 < alpha) :
    alpha * (-69 / 16) + (1 - 1 / 4) < 0 := by linarith

theorem eacd_slope_2_1 (alpha : ℝ) :
    alpha * (-13 / 8) + 13 / 8 = (13 / 8) * (1 - alpha) := by ring

theorem eacd_slope_2_2 (alpha : ℝ) :
    alpha * (-47 / 16) + 47 / 16 = (47 / 16) * (1 - alpha) := by ring

theorem eacd_slope_2_3 (alpha : ℝ) :
    alpha * (-157 / 32) + 157 / 32 = (157 / 32) * (1 - alpha) := by ring

theorem eacd_slope_2_1_neg {alpha : ℝ} (h : 1 < alpha) :
    alpha * (-13 / 8) + 13 / 8 < 0 := by linarith

theorem eacd_slope_2_2_neg {alpha : ℝ} (h : 1 < alpha) :
    alpha * (-47 / 16) + 47 / 16 < 0 := by linarith

theorem eacd_slope_2_3_neg {alpha : ℝ} (h : 1 < alpha) :
    alpha * (-157 / 32) + 157 / 32 < 0 := by linarith

/-- For alpha > 1 the (2,1) DEAC gap is strictly decreasing in c. -/
theorem gapDEAC_2_1_strictAnti {alpha X c₁ c₂ : ℝ}
    (h : 1 < alpha) (hc : c₁ < c₂) :
    gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha X c₂
      < gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha X c₁ :=
  gapDEAC_lt_of_slope_neg (deac_slope_2_1_neg (by linarith)) hc

theorem gapDEAC_2_2_strictAnti {alpha X c₁ c₂ : ℝ}
    (h : 1 < alpha) (hc : c₁ < c₂) :
    gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha X c₂
      < gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha X c₁ :=
  gapDEAC_lt_of_slope_neg (deac_slope_2_2_neg (by linarith)) hc

theorem gapDEAC_2_3_strictAnti {alpha X c₁ c₂ : ℝ}
    (h : 1 < alpha) (hc : c₁ < c₂) :
    gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha X c₂
      < gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha X c₁ :=
  gapDEAC_lt_of_slope_neg (deac_slope_2_3_neg (by linarith)) hc

theorem gapEACD_2_1_strictAnti {alpha X c₁ c₂ : ℝ}
    (h : 1 < alpha) (hc : c₁ < c₂) :
    gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2) alpha X c₂
      < gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2)
          alpha X c₁ :=
  gapEACD_lt_of_slope_neg (eacd_slope_2_1_neg h) hc

theorem gapEACD_2_2_strictAnti {alpha X c₁ c₂ : ℝ}
    (h : 1 < alpha) (hc : c₁ < c₂) :
    gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4) alpha X c₂
      < gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4)
          alpha X c₁ :=
  gapEACD_lt_of_slope_neg (eacd_slope_2_2_neg h) hc

theorem gapEACD_2_3_strictAnti {alpha X c₁ c₂ : ℝ}
    (h : 1 < alpha) (hc : c₁ < c₂) :
    gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8)
        alpha X c₂
      < gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8)
          alpha X c₁ :=
  gapEACD_lt_of_slope_neg (eacd_slope_2_3_neg h) hc

end BandJ2Stage64
