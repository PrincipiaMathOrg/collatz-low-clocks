import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage36

/-! Stage42 lean-282e40ac071f DO NOT SUBMIT until stage41 verdict:
reciprocal difference form at concrete t = (2/3)^(m+2),
m >= 6: |gapE2_d| <= (1/(1-r_d)) * (|gapE2_d| - |gapD2_d|),
from the stage36 lower difference bound.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage42

open BandJ2Stage1 BandJ2Stage36

theorem gapE2_1_abs_le_recip_sub {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (81965/22916 : ℝ) * (|gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
        |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))|) := by
  have h := (gapE2_1_sub_gapD2_1_bounds (alpha := alpha) hm).1
  linarith

theorem gapE2_2_abs_le_recip_sub {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (296335/119188 : ℝ) * (|gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
        |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))|) := by
  have h := (gapE2_2_sub_gapD2_2_bounds (alpha := alpha) hm).1
  linarith

theorem gapE2_3_abs_le_recip_sub {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) :
    |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (989885/458444 : ℝ) * (|gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| -
        |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))|) := by
  have h := (gapE2_3_sub_gapD2_3_bounds (alpha := alpha) hm).1
  linarith

end BandJ2Stage42
