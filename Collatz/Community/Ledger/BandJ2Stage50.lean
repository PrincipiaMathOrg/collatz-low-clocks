import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage38

/-! Stage50 lean-282e40ac071f DO NOT SUBMIT until stage49 verdict:
summed product form at t = (2/3)^(m+2), m >= 6,
from stage38 per-d product bounds.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage50

open BandJ2Stage1 BandJ2Stage38

theorem sum_mul_le {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (59049/81965 : ℝ) * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ^ 2 +
        (177147/296335 : ℝ) * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ^ 2 +
        (531441/989885 : ℝ) * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ^ 2 := by
  have h1 := gapD2_1_mul_gapE2_1_le (alpha := alpha) hm
  have h2 := gapD2_2_mul_gapE2_2_le (alpha := alpha) hm
  have h3 := gapD2_3_mul_gapE2_3_le (alpha := alpha) hm
  linarith

end BandJ2Stage50
