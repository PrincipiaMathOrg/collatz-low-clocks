import Mathlib
import Collatz.Community.Ledger.BandJ2Stage92

/-! Stage93 lean-282e40ac071f DO NOT SUBMIT until stage92 verdict:
concrete strict single-bound CornerTriplesLE weakening of stage92 Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage93

open BandJ2Stage86 BandJ2Stage92
theorem cornerTriplesLE_concrete_of_strict_single_bound {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (hc : c < 118 / 157 - (128 / 157) * (2 / 3 : ℝ) ^ (m + 2)) :
    CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c :=
  cornerTriplesLE_of_LT (cornerTriplesLT_concrete_single_bound hm ha h1 hc)

end BandJ2Stage93
