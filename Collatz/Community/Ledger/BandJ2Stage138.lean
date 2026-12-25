import Mathlib
import Collatz.Community.Ledger.BandJ2Stage137
import Collatz.Community.Ledger.BandJ2Stage81
import Collatz.Community.Ledger.BandJ2Stage128

/-! Stage138 lean-282e40ac071f DO NOT SUBMIT until stage137 verdict:
forall full corner package with alpha*t identity. Universally quantified consumer form.
Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage138

open BandJ2Stage81 BandJ2Stage86 BandJ2Stage128
theorem cornerTriples_forall_stage138 :
    ∀ (m a : ℕ) (c : ℝ), 6 ≤ m → 1 ≤ a →
      1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a → c < 0 →
      (((CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) 0 ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) 0) ∧ (CornerTriplesLT ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c ∧ CornerTriplesLE ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) ((2 / 3 : ℝ) ^ (m + 2)) c)) ∧ (0 < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 0 < 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 0 < 118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (m + 2)))) ∧ ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2)) = (1 / 2 : ℝ) ^ a :=
  fun m a c hm ha h1 hc => ⟨cornerTriples_forall_stage128 m a c hm ha h1 hc, alpha_mul_t_eq⟩

end BandJ2Stage138
