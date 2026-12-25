import Mathlib
import Collatz.Community.Ledger.BandJ2Stage95
import Collatz.Community.Ledger.BandJ2Stage100
import Collatz.Community.Ledger.BandJ2Stage106

/-! Stage107 lean-282e40ac071f DO NOT SUBMIT until stage106 verdict:
concrete c<=0 and c<0 triples combined package Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage107

open BandJ2Stage86 BandJ2Stage95 BandJ2Stage100
theorem cornerTriples_nonpos_and_neg {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (hc : c < 0) :
    (CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c)
      ∧ (CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c) :=
  ⟨cornerTriplesLT_concrete_of_nonpos_single hm ha h1 hc.le, cornerTriples_concrete_of_neg hm ha h1 hc⟩

end BandJ2Stage107
