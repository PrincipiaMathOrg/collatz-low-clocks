import Mathlib
import Collatz.Community.Ledger.BandJ2Stage80

/-! Stage81 lean-282e40ac071f DO NOT SUBMIT until stage80 verdict:
alpha*t identity at concrete alpha=(3/2)^(m+2)*(1/2)^a,
t=(2/3)^(m+2): alpha*t = (1/2)^a exactly. gap_other assembly,
concrete predicate, persistence, gamma, StepOnS NOT established. -/
namespace BandJ2Stage81

theorem alpha_mul_t_eq {m a : ℕ} :
    ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * (2 / 3 : ℝ) ^ (m + 2)
      = (1 / 2 : ℝ) ^ a := by
  have h : ((3 / 2 : ℝ) * (2 / 3)) ^ (m + 2) = 1 := by
    rw [show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, one_pow]
  calc ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * (2 / 3 : ℝ) ^ (m + 2)
      = ((3 / 2 : ℝ) * (2 / 3)) ^ (m + 2) * (1 / 2) ^ a := by
        rw [mul_pow]; ring
    _ = (1 / 2 : ℝ) ^ a := by rw [h, one_mul]

theorem alpha_mul_t_le_one {m a : ℕ} :
    ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * (2 / 3 : ℝ) ^ (m + 2) ≤ 1 := by
  rw [alpha_mul_t_eq]
  exact pow_le_one₀ (by norm_num) (by norm_num)

end BandJ2Stage81
