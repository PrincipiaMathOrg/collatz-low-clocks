import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage7
import Collatz.Community.Ledger.BandJ2Stage54

/-! Stage59 lean-282e40ac071f DO NOT SUBMIT until stage58 verdict:
middle-regime concrete sign patterns: 32/27 < alpha < 16/9
gives d=3 gaps negative, d=1,2 positive; 16/9 < alpha < 8/3
gives d=1 positive, d=2,3 negative.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage59

open BandJ2Stage1 BandJ2Stage7 BandJ2Stage54

theorem middle_low_sign_pattern {m a : ℕ} (hm : 6 ≤ m)
    (h1 : (32/27 : ℝ) < ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)) (h2 : ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) < (16/9 : ℝ)) :
    0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 := by
  have ht := t_lt_one_of_m_ge_six hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (gapD2_1_sign _ ht).2.2.mpr (by linarith)
  · exact (gapE2_1_sign _ ht).2.2.mpr (by linarith)
  · exact (gapD2_2_sign _ ht).2.2.mpr (by linarith)
  · exact (gapE2_2_sign _ ht).2.2.mpr (by linarith)
  · exact (gapD2_3_sign _ ht).1.mpr (by linarith)
  · exact (gapE2_3_sign _ ht).1.mpr (by linarith)

theorem middle_high_sign_pattern {m a : ℕ} (hm : 6 ≤ m)
    (h1 : (16/9 : ℝ) < ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)) (h2 : ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) < (8/3 : ℝ)) :
    0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 := by
  have ht := t_lt_one_of_m_ge_six hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (gapD2_1_sign _ ht).2.2.mpr (by linarith)
  · exact (gapE2_1_sign _ ht).2.2.mpr (by linarith)
  · exact (gapD2_2_sign _ ht).1.mpr (by linarith)
  · exact (gapE2_2_sign _ ht).1.mpr (by linarith)
  · exact (gapD2_3_sign _ ht).1.mpr (by linarith)
  · exact (gapE2_3_sign _ ht).1.mpr (by linarith)

end BandJ2Stage59
