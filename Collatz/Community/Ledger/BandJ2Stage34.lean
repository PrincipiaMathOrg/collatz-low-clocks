import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage33

/-! Stage34 lean-282e40ac071f DO NOT SUBMIT until stage33 verdict:
concrete-alpha sharp ratio domination, instantiating stage33 at
alpha = (3/2)^(m+2) * (1/2)^a, t = (2/3)^(m+2), m >= 6:
|gapD2_d| <= r_d * |gapE2_d| with r_d < 1 from stage33.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage34

open BandJ2Stage1 BandJ2Stage33

theorem gapD2_1_abs_le_ratio_gapE2_1_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (59049/81965 : ℝ) * |gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapD2_1_abs_le_ratio_gapE2_1 hm

theorem gapD2_2_abs_le_ratio_gapE2_2_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (177147/296335 : ℝ) * |gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapD2_2_abs_le_ratio_gapE2_2 hm

theorem gapD2_3_abs_le_ratio_gapE2_3_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (531441/989885 : ℝ) * |gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapD2_3_abs_le_ratio_gapE2_3 hm

end BandJ2Stage34
