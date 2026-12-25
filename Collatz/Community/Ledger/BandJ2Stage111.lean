import Mathlib
import Collatz.Community.Ledger.BandJ2Stage104
import Collatz.Community.Ledger.BandJ2Stage110

/-! Stage111 lean-282e40ac071f DO NOT SUBMIT until stage110 verdict:
concrete c<0 triples and hi2 positivity projections package Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage111

open BandJ2Stage86 BandJ2Stage104
theorem cornerTriples_neg_hi2_package {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (hc : c < 0) :
    (CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c)
      ∧ (0 < 22 / 13 - (32 / 13) * (2 / 3 : ℝ) ^ (m + 2)
        ∧ 0 < 50 / 47 - (64 / 47) * (2 / 3 : ℝ) ^ (m + 2)
        ∧ 0 < 118 / 157 - (128 / 157) * (2 / 3 : ℝ) ^ (m + 2)) :=
  cornerTriples_neg_and_hi2_pos hm ha h1 hc

end BandJ2Stage111
