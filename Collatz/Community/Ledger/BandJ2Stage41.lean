import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage40

/-! Stage41 lean-282e40ac071f DO NOT SUBMIT until stage40 verdict:
concrete-alpha strict difference positivity, instantiating
stage40 at alpha = (3/2)^(m+2) * (1/2)^a, t = (2/3)^(m+2),
m >= 6, alpha off threshold (explicit hypothesis).
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage41

open BandJ2Stage1 BandJ2Stage40

theorem gapE2_1_sub_gapD2_1_pos_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) (ha : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≠ (8/3 : ℝ)) :
    (0 : ℝ) < |gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| -
      |gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapE2_1_sub_gapD2_1_pos hm ha

theorem gapE2_2_sub_gapD2_2_pos_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) (ha : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≠ (16/9 : ℝ)) :
    (0 : ℝ) < |gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| -
      |gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapE2_2_sub_gapD2_2_pos hm ha

theorem gapE2_3_sub_gapD2_3_pos_concrete_alpha {m a : ℕ}
    (hm : 6 ≤ m) (ha : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≠ (32/27 : ℝ)) :
    (0 : ℝ) < |gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| -
      |gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))| :=
  gapE2_3_sub_gapD2_3_pos hm ha

end BandJ2Stage41
