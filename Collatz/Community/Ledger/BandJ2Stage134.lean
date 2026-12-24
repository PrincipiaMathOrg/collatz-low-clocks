import Mathlib
import Collatz.Community.Ledger.BandJ2Stage133
import Collatz.Community.Ledger.BandJ2Stage81
import Collatz.Community.Ledger.BandJ2Stage82

/-! Stage134 lean-282e40ac071f DO NOT SUBMIT until stage133 verdict:
forall alpha*t identity and alpha*t<1. Universally quantified consumer form.
Packaging/stage only; gap_other assembly over all pairs/i,
concrete CDEA predicate identification, persistence, gamma, StepOnS
NOT established. -/
namespace BandJ2Stage134

open BandJ2Stage81 BandJ2Stage82
theorem cornerTriples_forall_stage134 :
    ∀ (m a : ℕ) (c : ℝ), 6 ≤ m → 1 ≤ a →
      1 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a → c < 0 →
      ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2)) = (1 / 2 : ℝ) ^ a ∧ ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * ((2 / 3 : ℝ) ^ (m + 2)) < 1 :=
  fun m a c hm ha h1 hc => ⟨alpha_mul_t_eq, alpha_mul_t_lt_one_of_a_pos ha⟩

end BandJ2Stage134
