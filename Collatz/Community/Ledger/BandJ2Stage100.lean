import Mathlib
import Collatz.Community.Ledger.BandJ2Stage99

/-! Stage100 lean-282e40ac071f DO NOT SUBMIT until stage99 verdict:
concrete c<0 CornerTriplesLT and LE package Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage100

open BandJ2Stage86 BandJ2Stage99
theorem cornerTriples_concrete_of_neg {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (hc : c < 0) :
    CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c :=
  ⟨cornerTriplesLT_concrete_of_nonpos hm ha h1 hc.le,
   cornerTriplesLE_concrete_of_nonpos hm ha h1 hc.le⟩

end BandJ2Stage100
