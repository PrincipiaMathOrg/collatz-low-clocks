import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage38

/-! Stage39 lean-282e40ac071f DO NOT SUBMIT until stage38 verdict:
concrete-alpha product form, instantiating stage38 at
alpha = (3/2)^(m+2) * (1/2)^a, t = (2/3)^(m+2), m >= 6.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage39

open BandJ2Stage1 BandJ2Stage38

theorem gapD2_1_mul_gapE2_1_le_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| *
        |gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (59049/81965 : ℝ) * |gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ^ 2 :=
  gapD2_1_mul_gapE2_1_le hm

theorem gapD2_2_mul_gapE2_2_le_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| *
        |gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (177147/296335 : ℝ) * |gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ^ 2 :=
  gapD2_2_mul_gapE2_2_le hm

theorem gapD2_3_mul_gapE2_3_le_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| *
        |gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ≤
      (531441/989885 : ℝ) * |gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| ^ 2 :=
  gapD2_3_mul_gapE2_3_le hm

end BandJ2Stage39
