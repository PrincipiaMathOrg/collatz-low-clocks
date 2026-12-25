import Mathlib
import Collatz.Community.Ledger.BandJ2Stage95
import Collatz.Community.Ledger.BandJ2Stage98

/-! Stage99 lean-282e40ac071f DO NOT SUBMIT until stage98 verdict:
concrete c<=0 CornerTriplesLT and LE projections Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage99

open BandJ2Stage86 BandJ2Stage95
theorem cornerTriplesLT_concrete_of_nonpos {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (hc : c ≤ 0) :
    CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c :=
  (cornerTriplesLT_concrete_of_nonpos_single hm ha h1 hc).1

theorem cornerTriplesLE_concrete_of_nonpos {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (hc : c ≤ 0) :
    CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c :=
  (cornerTriplesLT_concrete_of_nonpos_single hm ha h1 hc).2

end BandJ2Stage99
