import Mathlib
import Collatz.Community.Ledger.BandJ2Stage97

/-! Stage98 lean-282e40ac071f DO NOT SUBMIT until stage97 verdict:
concrete c=0 CornerTriplesLT and LE projections Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage98

open BandJ2Stage86 BandJ2Stage97
theorem cornerTriplesLT_concrete_at_zero {m a : ℕ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) :
    CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) 0 :=
  (cornerTriples_concrete_at_zero hm ha h1).1

theorem cornerTriplesLE_concrete_at_zero {m a : ℕ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) :
    CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) 0 :=
  (cornerTriples_concrete_at_zero hm ha h1).2

end BandJ2Stage98
