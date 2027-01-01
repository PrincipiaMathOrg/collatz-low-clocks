import Mathlib
import Collatz.Community.Ledger.BandJ2Stage1
import Collatz.Community.Ledger.BandJ2Stage7
import Collatz.Community.Ledger.BandJ2Stage54

/-! Stage56 lean-282e40ac071f DO NOT SUBMIT until stage55 verdict:
all six j=2 gaps are nonzero at concrete
alpha = (3/2)^(m+2) * (1/2)^a, t = (2/3)^(m+2), m >= 6: stage1
sign characterizations (gap = 0 iff alpha = threshold) plus
stage54 threshold discharge (alpha never equals 8/3, 16/9, 32/27).
So the some-zero case of stage20 never occurs at concrete alpha.
Concrete CDEA predicate identification and redundancy gap_other
assembly NOT in this file; persistence/gamma/StepOnS NOT
established. -/
namespace BandJ2Stage56

open BandJ2Stage1 BandJ2Stage7 BandJ2Stage54

theorem all_gaps_ne_zero_concrete_alpha {m a : ℕ} (hm : 6 ≤ m) :
    gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) ≠ 0 := by
  have ht := t_lt_one_of_m_ge_six hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => alpha_ne_eight_thirds
      ((gapD2_1_sign _ ht).2.1.mp h)
  · exact fun h => alpha_ne_eight_thirds
      ((gapE2_1_sign _ ht).2.1.mp h)
  · exact fun h => alpha_ne_sixteen_ninths
      ((gapD2_2_sign _ ht).2.1.mp h)
  · exact fun h => alpha_ne_sixteen_ninths
      ((gapE2_2_sign _ ht).2.1.mp h)
  · exact fun h => alpha_ne_thirtytwo_twentysevenths
      ((gapD2_3_sign _ ht).2.1.mp h)
  · exact fun h => alpha_ne_thirtytwo_twentysevenths
      ((gapE2_3_sign _ ht).2.1.mp h)

end BandJ2Stage56
