import Mathlib
import Collatz.Community.Ledger.BandJ2Stage83

/-! Stage84 lean-282e40ac071f DO NOT SUBMIT until stage83 verdict:
concrete alpha positivity/nonvanishing and hi2(d=3) positivity at
t=(2/3)^(m+2), m>=6. gap_other assembly, concrete predicate,
persistence, gamma, StepOnS NOT established. -/
namespace BandJ2Stage84

open BandJ2Stage7

theorem alpha_pos {m a : ℕ} :
    0 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a := by positivity

theorem alpha_ne_zero {m a : ℕ} :
    (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≠ 0 :=
  ne_of_gt alpha_pos

theorem hi2_3_pos_concrete {m : ℕ} (hm : 6 ≤ m) :
    0 < 118 / 157 - (128 / 157) * (2 / 3 : ℝ) ^ (m + 2) := by
  have h := t_le_of_m_ge_six hm
  have h2 : (128 / 157 : ℝ) * (2 / 3) ^ (m + 2) ≤ (128 / 157) * (2 / 3) ^ 8 :=
    mul_le_mul_of_nonneg_left h (by norm_num)
  norm_num at h2 ⊢
  linarith

end BandJ2Stage84
