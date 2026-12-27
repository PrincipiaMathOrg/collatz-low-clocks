import Mathlib
import Collatz.Community.Ledger.BandJ2Stage132
import Collatz.Community.Ledger.BandJ2Stage91

/-! Stage133 lean-282e40ac071f DO NOT SUBMIT until stage132 verdict:
forall hi2 ordering with hi2 positivity. Universally quantified consumer form.
Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage133

open BandJ2Stage91 BandJ2Stage129
theorem cornerTriples_forall_stage133 :
    ∀ (m a : ℕ) (c : ℝ), 6 ≤ m → 1 ≤ a →
      1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a → c < 0 →
      (118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (m + 2)) < 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (m + 2)) < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (m + 2)) < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (m + 2))) ∧ (0 < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 0 < 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 0 < 118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (m + 2))) :=
  fun m a c hm ha h1 hc => ⟨⟨hi2_3_lt_hi2_2_concrete hm, hi2_2_lt_hi2_1_concrete hm, hi2_3_lt_hi2_1_concrete hm⟩, cornerTriples_forall_stage129 m a c hm ha h1 hc⟩

end BandJ2Stage133
