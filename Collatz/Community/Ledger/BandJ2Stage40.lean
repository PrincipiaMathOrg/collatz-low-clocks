import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage29

/-! Stage40 lean-282e40ac071f DO NOT SUBMIT until stage39 verdict:
strict difference positivity at concrete t = (2/3)^(m+2),
m >= 6, alpha off threshold: 0 < |gapE2_d| - |gapD2_d|.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage40

open BandJ2Stage1 BandJ2Stage29

theorem gapE2_1_sub_gapD2_1_pos {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : alpha ≠ (8/3 : ℝ)) :
    (0 : ℝ) < |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
      |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have h := gapD2_1_abs_lt_gapE2_1 hm ha
  linarith

theorem gapE2_2_sub_gapD2_2_pos {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : alpha ≠ (16/9 : ℝ)) :
    (0 : ℝ) < |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
      |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have h := gapD2_2_abs_lt_gapE2_2 hm ha
  linarith

theorem gapE2_3_sub_gapD2_3_pos {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha : alpha ≠ (32/27 : ℝ)) :
    (0 : ℝ) < |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
      |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have h := gapD2_3_abs_lt_gapE2_3 hm ha
  linarith

end BandJ2Stage40
