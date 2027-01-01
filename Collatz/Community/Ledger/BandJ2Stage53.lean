import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage44
import Collatz.Community.Ledger.BandJ2Stage46
import Collatz.Community.Ledger.BandJ2Stage48
import Collatz.Community.Ledger.BandJ2Stage50

/-! Stage53 lean-282e40ac071f DO NOT SUBMIT until stage52 verdict:
alpha-general summed package: conjunction of stage44 summed
difference lower bound, stage46 summed reciprocal bound, stage48
summed strict positivity (alpha off thresholds), stage50 summed
product bound, at t = (2/3)^(m+2), m >= 6. Single consumer-ready
statement for arbitrary alpha.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage53

open BandJ2Stage1 BandJ2Stage44 BandJ2Stage46 BandJ2Stage48 BandJ2Stage50

theorem summed_package {alpha : ℝ} {m : ℕ}
    (hm : 6 ≤ m) (ha1 : alpha ≠ (8/3 : ℝ))
    (ha2 : alpha ≠ (16/9 : ℝ)) (ha3 : alpha ≠ (32/27 : ℝ)) :
    ((22916/81965 : ℝ) * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        (119188/296335 : ℝ) * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        (458444/989885 : ℝ) * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (|gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))|) +
        (|gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))|) +
        (|gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))|)) ∧
    (|gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (81965/22916 : ℝ) * (|gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))|) +
        (296335/119188 : ℝ) * (|gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))|) +
        (989885/458444 : ℝ) * (|gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))|)) ∧
    ((0 : ℝ) < (|gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))|) +
        (|gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))|) +
        (|gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| - |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))|)) ∧
    (|gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| +
        |gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (59049/81965 : ℝ) * |gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2))| ^ 2 +
        (177147/296335 : ℝ) * |gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2))| ^ 2 +
        (531441/989885 : ℝ) * |gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))| ^ 2) :=
  ⟨sum_sub_gap_bounds hm, sum_abs_le_recip_sub hm,
    sum_sub_pos hm ha1 ha2 ha3, sum_mul_le hm⟩

end BandJ2Stage53
