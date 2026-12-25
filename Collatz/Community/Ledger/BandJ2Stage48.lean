import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage40

/-! Stage48 lean-282e40ac071f DO NOT SUBMIT until stage47 verdict:
summed strict difference positivity at t = (2/3)^(m+2), m >= 6,
alpha off the three thresholds, from stage40 per-d positivity.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage48

open BandJ2Stage1 BandJ2Stage40

theorem sum_sub_pos {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha1 : alpha ≠ (8/3 : ℝ))
    (ha2 : alpha ≠ (16/9 : ℝ)) (ha3 : alpha ≠ (32/27 : ℝ)) :
    (0 : ℝ) < (|gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))|) +
        (|gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))|) +
        (|gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))|) := by
  have h1 := gapE2_1_sub_gapD2_1_pos (alpha := alpha) hm ha1
  have h2 := gapE2_2_sub_gapD2_2_pos (alpha := alpha) hm ha2
  have h3 := gapE2_3_sub_gapD2_3_pos (alpha := alpha) hm ha3
  linarith

end BandJ2Stage48
