import Mathlib
import Collatz.Community.Ledger.BandJ2Stage91
import Collatz.Community.Ledger.BandJ2Stage95

/-! Stage96 lean-282e40ac071f DO NOT SUBMIT until stage95 verdict:
concrete hi2(d=1,2,3) positivity package Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage96

open BandJ2Stage91 BandJ2Stage95
theorem hi2_all_concrete_pos {m : ℕ} (hm : 6 ≤ m) :
    0 < 22 / 13 - (32 / 13) * (2 / 3 : ℝ) ^ (m + 2)
      ∧ 0 < 50 / 47 - (64 / 47) * (2 / 3 : ℝ) ^ (m + 2)
      ∧ 0 < 118 / 157 - (128 / 157) * (2 / 3 : ℝ) ^ (m + 2) :=
  ⟨lt_trans (hi2_3_concrete_pos hm) (hi2_3_lt_hi2_1_concrete hm),
   lt_trans (hi2_3_concrete_pos hm) (hi2_3_lt_hi2_2_concrete hm),
   hi2_3_concrete_pos hm⟩

end BandJ2Stage96
