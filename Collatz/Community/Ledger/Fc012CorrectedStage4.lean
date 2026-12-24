import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage3

/-! Fc012CorrectedStage4 for lean-b5a0e173fb47: coefficient
simplifications of gapAlpha/gapBeta at i = s+2 (pair r) and i = s
(pair s), in terms of U = (3/2)^(t+2), V = (3/2)^s,
w = (1/2)^(s+2+delta). These feed stage3 pairAvg_r_eq_Fr /
pairAvg_s_eq_Fs and stage2 Epeak_le_pairAvg for corrected hid_le
(consumer lean-0f0d6887cae1). Slope signs and assembly next. -/
namespace Fc012CorrectedStage4

open Fc012CorrectedStage1 Fc012CorrectedStage2 Fc012CorrectedStage3

theorem gapAlpha_r_acde (s delta t : ℕ) :
    gapAlpha s delta t (s + 2) 0 = 2 - 3 * (3 / 2 : ℝ) ^ (t + 2) / 2 := by
  have hp : (3 / 2 : ℝ) ^ (s + 2) / (3 / 2 : ℝ) ^ s = 9 / 4 := by
    rw [pow_add]
    field_simp
    ring
  unfold gapAlpha
  simp [hp]
  ring

theorem gapBeta_r_acde (s delta t : ℕ) :
    gapBeta s delta t (s + 2) 0 = 4 - 3 / (3 / 2 : ℝ) ^ s := by
  have hp : (3 / 2 : ℝ) ^ (s + 2) / (3 / 2 : ℝ) ^ s = 9 / 4 := by
    rw [pow_add]
    field_simp
    ring
  unfold gapBeta
  simp [hp]
  ring

theorem gapAlpha_r_deac (s delta t : ℕ) :
    gapAlpha s delta t (s + 2) 1
      = (2 * (3 / 2 : ℝ) ^ (t + 2) - 1) / 4
        - 2 * (3 / 2 : ℝ) ^ (t + 2) * (1 / 2 : ℝ) ^ (s + 2 + delta)
        + 9 * (1 / 2 : ℝ) ^ (s + 2 + delta) / 4
        - (1 - (1 / 2 : ℝ) ^ (s + 2 + delta)) / (3 / 2 : ℝ) ^ s := by
  have hp : (3 / 2 : ℝ) ^ (s + 2) / (3 / 2 : ℝ) ^ s = 9 / 4 := by
    rw [pow_add]
    field_simp
    ring
  unfold gapAlpha
  simp [hp, div_pow, pow_add]
  field_simp
  ring

theorem gapBeta_r_deac (s delta t : ℕ) :
    gapBeta s delta t (s + 2) 1
      = -1 / 2 - 1 / (3 / 2 : ℝ) ^ s
        + 9 * (1 / 2 : ℝ) ^ (s + 2 + delta) / 2
        - 2 * (1 / 2 : ℝ) ^ (s + 2 + delta) / (3 / 2 : ℝ) ^ s := by
  have hp : (3 / 2 : ℝ) ^ (s + 2) / (3 / 2 : ℝ) ^ s = 9 / 4 := by
    rw [pow_add]
    field_simp
    ring
  unfold gapBeta
  simp [hp, div_pow, pow_add]
  field_simp
  ring

theorem gapAlpha_s_acde (s delta t : ℕ) :
    gapAlpha s delta t s 0
      = -(6 * (3 / 2 : ℝ) ^ (t + 2) + 1) / 4
        + 3 * (3 / 2 : ℝ) ^ (t + 2) * (1 / 2 : ℝ) ^ (s + 2 + delta)
        + 1 := by
  unfold gapAlpha
  simp [div_pow, pow_add]
  ring

theorem gapBeta_s_acde (s delta t : ℕ) :
    gapBeta s delta t s 0
      = 3 / 2 + 6 * (1 / 2 : ℝ) ^ (s + 2 + delta)
          * (3 / 2 : ℝ) ^ (t + 2)
        - 3 / (3 / 2 : ℝ) ^ s := by
  unfold gapBeta
  simp [div_pow, pow_add]
  ring

theorem gapAlpha_s_deac (s delta t : ℕ) :
    gapAlpha s delta t s 1
      = (2 * (3 / 2 : ℝ) ^ (t + 2) - 1) / 4
        - 2 * (3 / 2 : ℝ) ^ (t + 2) * (1 / 2 : ℝ) ^ (s + 2 + delta)
        + (1 / 2 : ℝ) ^ (s + 2 + delta)
        - (1 - 4 * (1 / 2 : ℝ) ^ (s + 2 + delta)) / (3 / 2 : ℝ) ^ s := by
  unfold gapAlpha
  simp [div_pow, pow_add]
  ring

theorem gapBeta_s_deac (s delta t : ℕ) :
    gapBeta s delta t s 1
      = -1 / 2 - 1 / (3 / 2 : ℝ) ^ s
        + 2 * (1 / 2 : ℝ) ^ (s + 2 + delta)
        + 4 * (1 / 2 : ℝ) ^ (s + 2 + delta) / (3 / 2 : ℝ) ^ s := by
  unfold gapBeta
  simp [div_pow, pow_add]
  ring

end Fc012CorrectedStage4
