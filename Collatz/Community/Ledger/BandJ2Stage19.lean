import Mathlib
import Collatz.Community.Ledger.BandJ2Stage8

/-! Stage19 lean-282e40ac071f DO NOT SUBMIT until stage18 verdict:
iff characterizations assembling stage8. All six j=2 gaps negative
iff alpha > 8/3; all six positive iff alpha < 32/27; some gap zero
iff alpha is one of the three thresholds 32/27, 16/9, 8/3
(m >= 6, t = (2/3)^(m+2)). Concrete CDEA predicate identification
and redundancy gap_other assembly NOT in this file;
persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage19

open BandJ2Stage1 BandJ2Stage8

theorem all_neg_iff {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) < 0) ↔ (8 / 3 : ℝ) < alpha := by
  constructor
  · intro h
    exact (gapD2_1_sign_concrete alpha hm).1.mp h.1
  · intro h
    exact ⟨(gapD2_1_sign_concrete alpha hm).1.mpr h,
      (gapE2_1_sign_concrete alpha hm).1.mpr h,
      (gapD2_2_sign_concrete alpha hm).1.mpr (by linarith),
      (gapE2_2_sign_concrete alpha hm).1.mpr (by linarith),
      (gapD2_3_sign_concrete alpha hm).1.mpr (by linarith),
      (gapE2_3_sign_concrete alpha hm).1.mpr (by linarith)⟩

theorem all_pos_iff {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (0 < gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2))) ↔ alpha < (32 / 27 : ℝ) := by
  constructor
  · intro h
    exact (gapD2_3_sign_concrete alpha hm).2.2.mp h.2.2.2.2.1
  · intro h
    exact ⟨(gapD2_1_sign_concrete alpha hm).2.2.mpr (by linarith),
      (gapE2_1_sign_concrete alpha hm).2.2.mpr (by linarith),
      (gapD2_2_sign_concrete alpha hm).2.2.mpr (by linarith),
      (gapE2_2_sign_concrete alpha hm).2.2.mpr (by linarith),
      (gapD2_3_sign_concrete alpha hm).2.2.mpr h,
      (gapE2_3_sign_concrete alpha hm).2.2.mpr h⟩

theorem some_zero_iff {alpha : ℝ} {m : ℕ} (hm : 6 ≤ m) :
    (gapD2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∨
      gapE2_1 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∨
      gapD2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∨
      gapE2_2 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∨
      gapD2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0 ∨
      gapE2_3 alpha ((2 / 3 : ℝ) ^ (m + 2)) = 0) ↔
      alpha = (32 / 27 : ℝ) ∨ alpha = (16 / 9 : ℝ) ∨
        alpha = (8 / 3 : ℝ) := by
  constructor
  · rintro (h | h | h | h | h | h)
    · exact Or.inr (Or.inr ((gapD2_1_sign_concrete alpha hm).2.1.mp h))
    · exact Or.inr (Or.inr ((gapE2_1_sign_concrete alpha hm).2.1.mp h))
    · exact Or.inr (Or.inl ((gapD2_2_sign_concrete alpha hm).2.1.mp h))
    · exact Or.inr (Or.inl ((gapE2_2_sign_concrete alpha hm).2.1.mp h))
    · exact Or.inl ((gapD2_3_sign_concrete alpha hm).2.1.mp h)
    · exact Or.inl ((gapE2_3_sign_concrete alpha hm).2.1.mp h)
  · rintro (h | h | h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ((gapD2_3_sign_concrete alpha hm).2.1.mpr h)))))
    · exact Or.inr (Or.inr (Or.inl
        ((gapD2_2_sign_concrete alpha hm).2.1.mpr h)))
    · exact Or.inl ((gapD2_1_sign_concrete alpha hm).2.1.mpr h)

end BandJ2Stage19
