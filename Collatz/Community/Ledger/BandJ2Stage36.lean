import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage33

/-! Stage36 lean-282e40ac071f DO NOT SUBMIT until stage35 verdict:
difference form at concrete t = (2/3)^(m+2), m >= 6. Per
d = 1,2,3, stage33 ratio r_d < 1 gives
(1 - r_d) * |gapE2_d| <= |gapE2_d| - |gapD2_d| <= |gapE2_d|.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage36

open BandJ2Stage1 BandJ2Stage33

theorem gapE2_1_sub_gapD2_1_bounds {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    (22916/81965 : ℝ) * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
          |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
          |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have h := gapD2_1_abs_le_ratio_gapE2_1 (alpha := alpha) hm
  constructor
  · have h2 : (22916/81965 : ℝ) * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
        |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
          (59049/81965 : ℝ) *
            |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by ring
    rw [h2]; linarith
  · have := abs_nonneg (gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)))
    linarith

theorem gapE2_2_sub_gapD2_2_bounds {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    (119188/296335 : ℝ) * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
          |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
          |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have h := gapD2_2_abs_le_ratio_gapE2_2 (alpha := alpha) hm
  constructor
  · have h2 : (119188/296335 : ℝ) * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
        |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
          (177147/296335 : ℝ) *
            |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by ring
    rw [h2]; linarith
  · have := abs_nonneg (gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)))
    linarith

theorem gapE2_3_sub_gapD2_3_bounds {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    (458444/989885 : ℝ) * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
          |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
          |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have h := gapD2_3_abs_le_ratio_gapE2_3 (alpha := alpha) hm
  constructor
  · have h2 : (458444/989885 : ℝ) * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
        |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
          (531441/989885 : ℝ) *
            |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by ring
    rw [h2]; linarith
  · have := abs_nonneg (gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)))
    linarith

end BandJ2Stage36
