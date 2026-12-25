import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage42

/-! Stage46 lean-282e40ac071f DO NOT SUBMIT until stage45 verdict:
summed reciprocal bound at concrete t = (2/3)^(m+2), m >= 6:
sum_d |gapE2_d| <= sum_d (1/(1-r_d)) * (|gapE2_d| - |gapD2_d|),
from the stage42 per-d reciprocal bounds.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage46

open BandJ2Stage1 BandJ2Stage42

theorem sum_abs_le_recip_sub {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (81965/22916 : ℝ) * (|gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))|) +
        (296335/119188 : ℝ) * (|gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))|) +
        (989885/458444 : ℝ) * (|gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))|) := by
  have h1 := gapE2_1_abs_le_recip_sub (alpha := alpha) hm
  have h2 := gapE2_2_abs_le_recip_sub (alpha := alpha) hm
  have h3 := gapE2_3_abs_le_recip_sub (alpha := alpha) hm
  linarith

end BandJ2Stage46
