import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage29
import Collatz.Community.Ledger.BandJ2Stage33

/-! Stage35 lean-282e40ac071f DO NOT SUBMIT until stage34 verdict:
min and sum-ratio forms at concrete t = (2/3)^(m+2), m >= 6.
Per d = 1,2,3, stage29 gives min |gapD2_d| |gapE2_d| = |gapD2_d|
and stage33 gives |gapD2_d| + |gapE2_d| <= (1 + r_d) * |gapE2_d|
with r_d < 1. Concrete CDEA predicate identification and
redundancy gap_other assembly NOT in this file;
persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage35

open BandJ2Stage1 BandJ2Stage29 BandJ2Stage33

theorem gap_pair_min_eq_gapD2_1 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    min |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))|
        |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
      |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
  min_eq_left (gapD2_1_abs_le_gapE2_1 hm)

theorem gap_pair_sum_le_ratio_gapE2_1 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (141014/81965 : ℝ) * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have h := gapD2_1_abs_le_ratio_gapE2_1 (alpha := alpha) hm
  have h2 : (141014/81965 : ℝ) * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
      (59049/81965 : ℝ) * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by ring
  rw [h2]; linarith

theorem gap_pair_min_eq_gapD2_2 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    min |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))|
        |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
      |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
  min_eq_left (gapD2_2_abs_le_gapE2_2 hm)

theorem gap_pair_sum_le_ratio_gapE2_2 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (473482/296335 : ℝ) * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have h := gapD2_2_abs_le_ratio_gapE2_2 (alpha := alpha) hm
  have h2 : (473482/296335 : ℝ) * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
      (177147/296335 : ℝ) * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by ring
  rw [h2]; linarith

theorem gap_pair_min_eq_gapD2_3 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    min |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))|
        |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
      |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
  min_eq_left (gapD2_3_abs_le_gapE2_3 hm)

theorem gap_pair_sum_le_ratio_gapE2_3 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (1521326/989885 : ℝ) * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have h := gapD2_3_abs_le_ratio_gapE2_3 (alpha := alpha) hm
  have h2 : (1521326/989885 : ℝ) * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
      (531441/989885 : ℝ) * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by ring
  rw [h2]; linarith

end BandJ2Stage35
