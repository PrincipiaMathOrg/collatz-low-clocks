import Mathlib
import Collatz.Community.Ledger.BandJ2Stage110
import Collatz.Community.Ledger.BandJ2Stage113

/-! Stage114 lean-282e40ac071f DO NOT SUBMIT until stage113 verdict:
all-regime LT c=0 projection with hi2 Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage114

open BandJ2Stage86 BandJ2Stage110
theorem cornerTriplesLT_zero_hi2_of_all {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (hc : c < 0) :
    CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) 0 ∧ (0 < 22 / 13 - (32 / 13) * (2 / 3 : ℝ) ^ (m + 2) ∧ 0 < 50 / 47 - (64 / 47) * (2 / 3 : ℝ) ^ (m + 2) ∧ 0 < 118 / 157 - (128 / 157) * (2 / 3 : ℝ) ^ (m + 2)) :=
  ⟨(cornerTriples_all_regimes_hi2 hm ha h1 hc).1.1.1.1, (cornerTriples_all_regimes_hi2 hm ha h1 hc).1.2⟩

end BandJ2Stage114
