import Mathlib
import Collatz.Community.Ledger.BandJ2Stage83
import Collatz.Community.Ledger.BandJ2Stage88

/-! Stage89 lean-282e40ac071f DO NOT SUBMIT until stage88 verdict:
concrete-alpha/t CornerTriplesLT from stage83 hypotheses
(m>=6, 1<alpha, 1<=a, c<=0), plus its CornerTriplesLE weakening.
Packaging only; gap_other assembly, concrete CDEA predicate
identification, persistence, gamma, StepOnS NOT established. -/
namespace BandJ2Stage89

open BandJ2Stage83 BandJ2Stage86

theorem cornerTriplesLT_concrete_of_nonpos_a_pos {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (ha : 1 ≤ a) (hc : c ≤ 0) :
    CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
      ((2 / 3 : ℝ) ^ (m + 2)) c :=
  corner_triples_concrete_of_nonpos_a_pos hm h1 ha hc

theorem cornerTriplesLE_concrete_of_nonpos_a_pos {m a : ℕ} {c : ℝ}
    (hm : 6 ≤ m)
    (h1 : 1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
    (ha : 1 ≤ a) (hc : c ≤ 0) :
    CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
      ((2 / 3 : ℝ) ^ (m + 2)) c :=
  cornerTriplesLE_of_LT
    (cornerTriplesLT_concrete_of_nonpos_a_pos hm h1 ha hc)

end BandJ2Stage89
