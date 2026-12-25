import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage33

/-! Stage38 lean-282e40ac071f DO NOT SUBMIT until stage37 verdict:
product form at concrete t = (2/3)^(m+2), m >= 6. Per d = 1,2,3,
stage33 ratio r_d < 1 gives |gapD2_d| * |gapE2_d| <=
r_d * |gapE2_d| ^ 2. Concrete CDEA predicate identification and
redundancy gap_other assembly NOT in this file;
persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage38

open BandJ2Stage1 BandJ2Stage33

theorem gapD2_1_mul_gapE2_1_le {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| *
        |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (59049/81965 : ℝ) * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ^ 2 := by
  have h := gapD2_1_abs_le_ratio_gapE2_1 (alpha := alpha) hm
  have h2 := mul_le_mul_of_nonneg_right h
    (abs_nonneg (gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))))
  have h3 : (59049/81965 : ℝ) * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| *
        |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
      (59049/81965 : ℝ) * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ^ 2 := by ring
  exact h3 ▸ h2

theorem gapD2_2_mul_gapE2_2_le {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| *
        |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (177147/296335 : ℝ) * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ^ 2 := by
  have h := gapD2_2_abs_le_ratio_gapE2_2 (alpha := alpha) hm
  have h2 := mul_le_mul_of_nonneg_right h
    (abs_nonneg (gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))))
  have h3 : (177147/296335 : ℝ) * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| *
        |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
      (177147/296335 : ℝ) * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ^ 2 := by ring
  exact h3 ▸ h2

theorem gapD2_3_mul_gapE2_3_le {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| *
        |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (531441/989885 : ℝ) * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ^ 2 := by
  have h := gapD2_3_abs_le_ratio_gapE2_3 (alpha := alpha) hm
  have h2 := mul_le_mul_of_nonneg_right h
    (abs_nonneg (gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))))
  have h3 : (531441/989885 : ℝ) * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| *
        |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
      (531441/989885 : ℝ) * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ^ 2 := by ring
  exact h3 ▸ h2

end BandJ2Stage38
