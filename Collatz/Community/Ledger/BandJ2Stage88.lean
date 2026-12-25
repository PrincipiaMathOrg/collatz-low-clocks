import Mathlib
import Collatz.Community.Ledger.BandJ2Stage85
import Collatz.Community.Ledger.BandJ2Stage87

/-! Stage88 lean-282e40ac071f DO NOT SUBMIT until stage87 verdict:
concrete-alpha/t CornerTriplesLE from the stage85 single-bound
hypotheses (m>=6, 1<=a, 1<alpha, c<=hi2(d=3)). Packaging only;
gap_other assembly, concrete CDEA predicate identification,
persistence, gamma, StepOnS NOT established. -/
namespace BandJ2Stage88

open BandJ2Stage85 BandJ2Stage86

theorem cornerTriplesLE_concrete_single_bound {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m) (ha : 1 ≤ a)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (hc : c ≤ 118 / 157 - (128 / 157) * (2 / 3 : ℝ) ^ (m + 2)) :
    CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
      ((2 / 3 : ℝ) ^ (m + 2)) c :=
  corner_triples_le_concrete_single_bound hm ha h1 hc

end BandJ2Stage88
