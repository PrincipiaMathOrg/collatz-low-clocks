import Mathlib
import Collatz.Community.Ledger.BandJ2Stage131
import Collatz.Community.Ledger.BandJ2Stage81

/-! Stage132 lean-282e40ac071f DO NOT SUBMIT until stage131 verdict:
forall alpha*t<=1 with hi2 positivity. Universally quantified consumer form.
Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage132

open BandJ2Stage81 BandJ2Stage129
theorem cornerTriples_forall_stage132 :
    ∀ (m a : ℕ) (c : ℝ), 6 ≤ m → 1 ≤ a →
      1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a → c < 0 →
      ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2)) ≤ 1 ∧ (0 < 22 / 13 - (32 / 13) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 0 < 50 / 47 - (64 / 47) * ((2 / 3 : ℝ) ^ (m + 2)) ∧ 0 < 118 / 157 - (128 / 157) * ((2 / 3 : ℝ) ^ (m + 2))) :=
  fun m a c hm ha h1 hc => ⟨alpha_mul_t_le_one, cornerTriples_forall_stage129 m a c hm ha h1 hc⟩

end BandJ2Stage132
