import Mathlib
import Collatz.Community.Ledger.BandJ2Stage12
import Collatz.Community.Ledger.BandJ2Stage19

/-! Stage20 lean-282e40ac071f DO NOT SUBMIT until stage19 verdict:
concrete-alpha iff characterizations. With
alpha = (3/2)^(m+2)*(1/2)^a, stage19 + stage12 give: all six j=2
gaps negative iff (8/3)*(2/3)^(m+2) < (1/2)^a; all six positive iff
(1/2)^a < (32/27)*(2/3)^(m+2); some gap zero iff (1/2)^a equals
T*(2/3)^(m+2) for T in {32/27, 16/9, 8/3} (m >= 6). Concrete CDEA
predicate identification and redundancy gap_other assembly NOT in
this file; persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage20

open BandJ2Stage1 BandJ2Stage12 BandJ2Stage19

theorem all_neg_concrete_iff {m a : ℕ} (hm : 6 ≤ m) :
    (gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0) ↔
      (8 / 3 : ℝ) * (2 / 3) ^ (m + 2) < (1 / 2) ^ a :=
  (all_neg_iff hm).trans (alpha_gt_iff m a)

theorem all_pos_concrete_iff {m a : ℕ} (hm : 6 ≤ m) :
    (0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2))) ↔
      (1 / 2 : ℝ) ^ a < (32 / 27) * (2 / 3) ^ (m + 2) :=
  (all_pos_iff hm).trans (alpha_lt_iff m a)

theorem some_zero_concrete_iff {m a : ℕ} (hm : 6 ≤ m) :
    (gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∨
      gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∨
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∨
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∨
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∨
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) = 0) ↔
      (1 / 2 : ℝ) ^ a = (32 / 27) * (2 / 3) ^ (m + 2) ∨
        (1 / 2 : ℝ) ^ a = (16 / 9) * (2 / 3) ^ (m + 2) ∨
        (1 / 2 : ℝ) ^ a = (8 / 3) * (2 / 3) ^ (m + 2) := by
  rw [some_zero_iff hm]
  constructor
  · rintro (h | h | h)
    · exact Or.inl ((alpha_eq_iff m a).mp h)
    · exact Or.inr (Or.inl ((alpha_eq_iff m a).mp h))
    · exact Or.inr (Or.inr ((alpha_eq_iff m a).mp h))
  · rintro (h | h | h)
    · exact Or.inl ((alpha_eq_iff m a).mpr h)
    · exact Or.inr (Or.inl ((alpha_eq_iff m a).mpr h))
    · exact Or.inr (Or.inr ((alpha_eq_iff m a).mpr h))

end BandJ2Stage20
