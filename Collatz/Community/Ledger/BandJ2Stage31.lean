import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage29

/-! Stage31 lean-282e40ac071f DO NOT SUBMIT until stage29 verdict:
pair max/sum form of DEAC/EACD domination at concrete
t = (2/3)^(m+2), m >= 6. Per d = 1,2,3, stage29 gives
|gapD2_d| <= |gapE2_d|, hence max |gapD2_d| |gapE2_d| = |gapE2_d|
and |gapE2_d| <= |gapD2_d| + |gapE2_d| <= 2*|gapE2_d|.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage31

open BandJ2Stage1 BandJ2Stage29

theorem gap_pair_max_eq_gapE2_1 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    max |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))|
        |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
      |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
  max_eq_right (gapD2_1_abs_le_gapE2_1 hm)

theorem gap_pair_sum_bounds_1 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
          |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
          |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        2 * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have h := gapD2_1_abs_le_gapE2_1 (alpha := alpha) hm
  constructor <;> linarith [abs_nonneg (gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)))]

theorem gap_pair_max_eq_gapE2_2 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    max |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))|
        |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
      |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
  max_eq_right (gapD2_2_abs_le_gapE2_2 hm)

theorem gap_pair_sum_bounds_2 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
          |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
          |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        2 * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have h := gapD2_2_abs_le_gapE2_2 (alpha := alpha) hm
  constructor <;> linarith [abs_nonneg (gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)))]

theorem gap_pair_max_eq_gapE2_3 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    max |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))|
        |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| =
      |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| :=
  max_eq_right (gapD2_3_abs_le_gapE2_3 hm)

theorem gap_pair_sum_bounds_3 {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
          |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
          |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
        2 * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| := by
  have h := gapD2_3_abs_le_gapE2_3 (alpha := alpha) hm
  constructor <;> linarith [abs_nonneg (gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)))]

end BandJ2Stage31
