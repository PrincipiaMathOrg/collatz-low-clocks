import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage36

/-! Stage37 lean-282e40ac071f DO NOT SUBMIT until stage36 verdict:
concrete-alpha difference form, instantiating stage36 at alpha = (3/2)^(m+2) * (1/2)^a, t = (2/3)^(m+2), m >= 6. Per
d = 1,2,3, stage33 ratio r_d < 1 gives
(1 - r_d) * |gapE2_d| <= |gapE2_d| - |gapD2_d| <= |gapE2_d|.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage37

open BandJ2Stage1 BandJ2Stage36

theorem gapE2_1_sub_gapD2_1_bounds_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    (22916/81965 : ℝ) * |gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
          ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
            ((2 / 3 : ℝ) ^ (m + 2))| -
          |gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
            ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
            ((2 / 3 : ℝ) ^ (m + 2))| -
          |gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
            ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
          ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapE2_1_sub_gapD2_1_bounds hm

theorem gapE2_2_sub_gapD2_2_bounds_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    (119188/296335 : ℝ) * |gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
          ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
            ((2 / 3 : ℝ) ^ (m + 2))| -
          |gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
            ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
            ((2 / 3 : ℝ) ^ (m + 2))| -
          |gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
            ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
          ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapE2_2_sub_gapD2_2_bounds hm

theorem gapE2_3_sub_gapD2_3_bounds_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    (458444/989885 : ℝ) * |gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
          ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
            ((2 / 3 : ℝ) ^ (m + 2))| -
          |gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
            ((2 / 3 : ℝ) ^ (m + 2))| ∧
      |gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
            ((2 / 3 : ℝ) ^ (m + 2))| -
          |gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
            ((2 / 3 : ℝ) ^ (m + 2))| ≤
        |gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
          ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapE2_3_sub_gapD2_3_bounds hm

end BandJ2Stage37
