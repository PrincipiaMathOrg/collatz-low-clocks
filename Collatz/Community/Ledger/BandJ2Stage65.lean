import Mathlib
import Collatz.Community.Ledger.BandJ2Stage64

/-! Stage65 lean-282e40ac071f DO NOT SUBMIT until stage64 verdict:
combined corner reduction at j=2, i=2: for alpha > 1 and
c <= hi2, each DEAC/EACD generic gap at hi2 is <= its value at c
(strict if c < hi2), i.e. hi2 is the favourable corner for the
other gaps once alpha > 1; and the ACDE gap at any c is its
slope times (c - hi2) by the stage62 root identities.  The
gap_other(hi2)<0 assembly over all pairs/i, concrete predicate,
persistence, gamma and StepOnS are NOT established here. -/
namespace BandJ2Stage65

open BandJ2Stage61 BandJ2Stage62 BandJ2Stage63 BandJ2Stage64

theorem gapDEAC_2_1_le_at_hi2 {alpha t c : ℝ}
    (h : 1 < alpha) (hc : c ≤ 22 / 13 - (32 / 13) * t) :
    gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t)
        (22 / 13 - (32 / 13) * t)
      ≤ gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (gapDEAC_2_1_strictAnti h hlt)

theorem gapEACD_2_1_le_at_hi2 {alpha t c : ℝ}
    (h : 1 < alpha) (hc : c ≤ 22 / 13 - (32 / 13) * t) :
    gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2) alpha
        (alpha * t) (22 / 13 - (32 / 13) * t)
      ≤ gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2)
          alpha (alpha * t) c := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (gapEACD_2_1_strictAnti h hlt)

theorem gapDEAC_2_2_le_at_hi2 {alpha t c : ℝ}
    (h : 1 < alpha) (hc : c ≤ 50 / 47 - (64 / 47) * t) :
    gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t)
        (50 / 47 - (64 / 47) * t)
      ≤ gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (gapDEAC_2_2_strictAnti h hlt)

theorem gapEACD_2_2_le_at_hi2 {alpha t c : ℝ}
    (h : 1 < alpha) (hc : c ≤ 50 / 47 - (64 / 47) * t) :
    gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4) alpha
        (alpha * t) (50 / 47 - (64 / 47) * t)
      ≤ gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4)
          alpha (alpha * t) c := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (gapEACD_2_2_strictAnti h hlt)

theorem gapDEAC_2_3_le_at_hi2 {alpha t c : ℝ}
    (h : 1 < alpha) (hc : c ≤ 118 / 157 - (128 / 157) * t) :
    gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t)
        (118 / 157 - (128 / 157) * t)
      ≤ gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (gapDEAC_2_3_strictAnti h hlt)

theorem gapEACD_2_3_le_at_hi2 {alpha t c : ℝ}
    (h : 1 < alpha) (hc : c ≤ 118 / 157 - (128 / 157) * t) :
    gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8)
        alpha (alpha * t) (118 / 157 - (128 / 157) * t)
      ≤ gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8)
          alpha (alpha * t) c := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (gapEACD_2_3_strictAnti h hlt)

theorem gapACDE_2_1_eq_slope_mul {alpha t c : ℝ} (ht : t ≠ 0) :
    gapACDE (-13 / 8) (1 / 4) (3 / 2) 1 alpha (alpha * t) (1 / t) c
      = ((1 / t) * (2 * (3 / 2) - 1 - (1 / 4) * (3 / 2))
          + alpha * (-13 / 8)) * (c - (22 / 13 - (32 / 13) * t)) :=
  gapACDE_eq_slope_mul_sub_root (gapACDE_2_1_root alpha t ht)

theorem gapACDE_2_2_eq_slope_mul {alpha t c : ℝ} (ht : t ≠ 0) :
    gapACDE (-47 / 16) (1 / 4) (9 / 4) 1 alpha (alpha * t) (1 / t) c
      = ((1 / t) * (2 * (9 / 4) - 1 - (1 / 4) * (9 / 4))
          + alpha * (-47 / 16)) * (c - (50 / 47 - (64 / 47) * t)) :=
  gapACDE_eq_slope_mul_sub_root (gapACDE_2_2_root alpha t ht)

theorem gapACDE_2_3_eq_slope_mul {alpha t c : ℝ} (ht : t ≠ 0) :
    gapACDE (-157 / 32) (1 / 4) (27 / 8) 1 alpha (alpha * t) (1 / t) c
      = ((1 / t) * (2 * (27 / 8) - 1 - (1 / 4) * (27 / 8))
          + alpha * (-157 / 32)) * (c - (118 / 157 - (128 / 157) * t)) :=
  gapACDE_eq_slope_mul_sub_root (gapACDE_2_3_root alpha t ht)

end BandJ2Stage65
