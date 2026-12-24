import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage36

/-! Stage44 lean-282e40ac071f DO NOT SUBMIT until stage43 verdict:
summed difference lower bound at concrete t = (2/3)^(m+2),
m >= 6: sum_d c_d |gapE2_d| <= sum_d (|gapE2_d| - |gapD2_d|),
from the stage36 per-d lower bounds.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage44

open BandJ2Stage1 BandJ2Stage36

theorem sum_sub_gap_bounds {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    (22916/81965 : ℝ) * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        (119188/296335 : ℝ) * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        (458444/989885 : ℝ) * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (|gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))|) +
        (|gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))|) +
        (|gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))|) := by
  have h1 := (gapE2_1_sub_gapD2_1_bounds (alpha := alpha) hm).1
  have h2 := (gapE2_2_sub_gapD2_2_bounds (alpha := alpha) hm).1
  have h3 := (gapE2_3_sub_gapD2_3_bounds (alpha := alpha) hm).1
  linarith

end BandJ2Stage44
