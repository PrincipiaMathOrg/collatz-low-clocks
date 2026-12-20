import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage29

/-! Stage30 lean-282e40ac071f DO NOT SUBMIT until stage29 verdict:
concrete-alpha DEAC/EACD domination. Instantiating stage29 at
alpha = (3/2)^(m+2) * (1/2)^a, t = (2/3)^(m+2), m >= 6 gives
|gapD2_d| <= |gapE2_d| for d = 1,2,3, strict under the explicit
hypothesis alpha != T_d. Concrete CDEA predicate identification
and redundancy gap_other assembly NOT in this file;
persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage30

open BandJ2Stage1 BandJ2Stage29

theorem gapD2_1_abs_le_gapE2_1_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| ≤
      |gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapD2_1_abs_le_gapE2_1 hm

theorem gapD2_1_abs_lt_gapE2_1_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m)
    (ha : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≠ (8/3 : ℝ)) :
    |gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| <
      |gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapD2_1_abs_lt_gapE2_1 hm ha

theorem gapD2_2_abs_le_gapE2_2_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| ≤
      |gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapD2_2_abs_le_gapE2_2 hm

theorem gapD2_2_abs_lt_gapE2_2_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m)
    (ha : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≠ (16/9 : ℝ)) :
    |gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| <
      |gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapD2_2_abs_lt_gapE2_2 hm ha

theorem gapD2_3_abs_le_gapE2_3_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) :
    |gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| ≤
      |gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapD2_3_abs_le_gapE2_3 hm

theorem gapD2_3_abs_lt_gapE2_3_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m)
    (ha : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≠ (32/27 : ℝ)) :
    |gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| <
      |gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapD2_3_abs_lt_gapE2_3 hm ha

end BandJ2Stage30
