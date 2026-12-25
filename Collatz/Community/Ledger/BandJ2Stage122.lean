import Mathlib
import Collatz.Community.Ledger.BandJ2Stage110
import Collatz.Community.Ledger.BandJ2Stage121

/-! Stage122 lean-282e40ac071f DO NOT SUBMIT until stage121 verdict:
forall LT c=0 and c<0 triples with hi2. Universally quantified consumer form of stage110.
Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage122

open BandJ2Stage86 BandJ2Stage110
theorem cornerTriples_forall_stage122 :
    ∀ (m a : ℕ) (c : ℝ), 6 ≤ m → 1 ≤ a →
      1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a → c < 0 →
      (CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) 0 ∧ CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c) ∧ (0 < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 0 < 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 0 < 118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (m + 2))) :=
  fun m a c hm ha h1 hc => ⟨⟨(cornerTriples_all_regimes_hi2 hm ha h1 hc).1.1.1.1, (cornerTriples_all_regimes_hi2 hm ha h1 hc).1.1.2.1⟩, (cornerTriples_all_regimes_hi2 hm ha h1 hc).1.2⟩

end BandJ2Stage122
