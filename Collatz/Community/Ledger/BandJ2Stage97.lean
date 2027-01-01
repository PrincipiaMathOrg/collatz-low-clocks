import Mathlib
import Collatz.Community.Ledger.BandJ2Stage95

/-! Stage97 lean-282e40ac071f DO NOT SUBMIT until stage96 verdict:
concrete c=0 CornerTriplesLT and LE package Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage97

open BandJ2Stage86 BandJ2Stage95
theorem cornerTriples_concrete_at_zero {m a : ℕ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) :
    CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) 0 ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) 0 :=
  cornerTriplesLT_concrete_of_nonpos_single hm ha h1 le_rfl

end BandJ2Stage97
