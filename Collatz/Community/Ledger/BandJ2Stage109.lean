import Mathlib
import Collatz.Community.Ledger.BandJ2Stage96
import Collatz.Community.Ledger.BandJ2Stage106
import Collatz.Community.Ledger.BandJ2Stage108

/-! Stage109 lean-282e40ac071f DO NOT SUBMIT until stage108 verdict:
concrete c=0 c<0 triples with hi2 positivity package Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage109

open BandJ2Stage86 BandJ2Stage96 BandJ2Stage106
theorem cornerTriples_zero_neg_hi2 {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (hc : c < 0) :
    ((CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) 0 ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) 0)
      ∧ (CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c))
      ∧ (0 < 22 / 13 - (32 / 13) * (2 / 3 : ℝ) ^ (m + 2)
        ∧ 0 < 50 / 47 - (64 / 47) * (2 / 3 : ℝ) ^ (m + 2)
        ∧ 0 < 118 / 157 - (128 / 157) * (2 / 3 : ℝ) ^ (m + 2)) :=
  ⟨cornerTriples_zero_and_neg hm ha h1 hc, hi2_all_concrete_pos hm⟩

end BandJ2Stage109
