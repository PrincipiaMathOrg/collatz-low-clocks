import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage7
import Collatz.Community.Ledger.BandJ2Stage54

/-! Stage58 lean-282e40ac071f DO NOT SUBMIT until stage57 verdict:
outer-regime concrete sign patterns: alpha > 8/3 gives all six
j=2 gaps negative; alpha < 32/27 gives all six positive
(stage1 sign characterizations at concrete t).
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage58

open BandJ2Stage1 BandJ2Stage7 BandJ2Stage54

theorem all_gaps_neg_of_alpha_gt {m a : ℕ} (hm : 6 ≤ m)
    (hα : (8/3 : ℝ) < ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)) :
    gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) < 0 := by
  have ht := t_lt_one_of_m_ge_six hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (gapD2_1_sign _ ht).1.mpr (by linarith)
  · exact (gapE2_1_sign _ ht).1.mpr (by linarith)
  · exact (gapD2_2_sign _ ht).1.mpr (by linarith)
  · exact (gapE2_2_sign _ ht).1.mpr (by linarith)
  · exact (gapD2_3_sign _ ht).1.mpr (by linarith)
  · exact (gapE2_3_sign _ ht).1.mpr (by linarith)

theorem all_gaps_pos_of_alpha_lt {m a : ℕ} (hm : 6 ≤ m)
    (hα : ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) < (32/27 : ℝ)) :
    0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ∧
      0 < gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) := by
  have ht := t_lt_one_of_m_ge_six hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (gapD2_1_sign _ ht).2.2.mpr (by linarith)
  · exact (gapE2_1_sign _ ht).2.2.mpr (by linarith)
  · exact (gapD2_2_sign _ ht).2.2.mpr (by linarith)
  · exact (gapE2_2_sign _ ht).2.2.mpr (by linarith)
  · exact (gapD2_3_sign _ ht).2.2.mpr (by linarith)
  · exact (gapE2_3_sign _ ht).2.2.mpr (by linarith)

end BandJ2Stage58
