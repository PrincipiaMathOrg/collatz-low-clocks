import Mathlib
import Collatz.Community.Ledger.BandJ2Stage93

/-! Stage94 lean-282e40ac071f DO NOT SUBMIT until stage93 verdict:
concrete strict single-bound CornerTriplesLT and LE conjunction Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage94

open BandJ2Stage86 BandJ2Stage92 BandJ2Stage93
theorem cornerTriplesLT_and_LE_concrete_single_bound {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (hc : c < 118 / 157 - (128 / 157) * (2 / 3 : ℝ) ^ (m + 2)) :
    CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c :=
  ⟨cornerTriplesLT_concrete_single_bound hm ha h1 hc,
   cornerTriplesLE_concrete_of_strict_single_bound hm ha h1 hc⟩

end BandJ2Stage94
