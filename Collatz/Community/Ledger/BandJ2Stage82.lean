import Mathlib
import Collatz.Community.Ledger.BandJ2Stage81

/-! Stage82 lean-282e40ac071f DO NOT SUBMIT until stage81 verdict:
alpha*t < 1 at concrete alpha,t whenever 1<=a (alpha*t=(1/2)^a
<=1/2). Discharges the h2 hypothesis of stage80. gap_other
assembly, concrete predicate, persistence, gamma, StepOnS NOT
established. -/
namespace BandJ2Stage82

open BandJ2Stage81

theorem alpha_mul_t_lt_one_of_a_pos {m a : ℕ} (ha : 1 ≤ a) :
    ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * (2 / 3 : ℝ) ^ (m + 2) < 1 := by
  rw [alpha_mul_t_eq]
  have h := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num) ha
  have h2 : (1 / 2 : ℝ) ^ a ≤ 1 / 2 := by simpa using h
  linarith

end BandJ2Stage82
