import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage4

/-! Fc012CorrectedStage5 for lean-b5a0e173fb47: slope signs at
i = s+2 and i = s for s >= 4, delta >= 2 (consumer
lean-0f0d6887cae1, corrected hid_le). Bounds used:
U = (3/2)^(t+2) >= 9/4, V = (3/2)^s >= 81/16,
w = (1/2)^(s+2+delta) <= 1/256, hence U*w <= U/256. -/
namespace Fc012CorrectedStage5

open Fc012CorrectedStage1 Fc012CorrectedStage4

theorem slope_signs_r {s delta t : ℕ} (hs : 4 ≤ s) (hd : 2 ≤ delta) :
    gapAlpha s delta t (s + 2) 0 < 0
      ∧ 0 < gapAlpha s delta t (s + 2) 1 := by
  rw [gapAlpha_r_acde, gapAlpha_r_deac]
  have hU : (9 : ℝ) / 4 ≤ (3 / 2 : ℝ) ^ (t + 2) := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)
      (Nat.le_add_left 2 t)
    calc (9 : ℝ) / 4 = (3 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ (t + 2) := by
          apply pow_le_pow_right₀ (by norm_num)
          omega
  have hV : (81 : ℝ) / 16 ≤ (3 / 2 : ℝ) ^ s := by
    calc (81 : ℝ) / 16 = (3 / 2 : ℝ) ^ 4 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ s :=
          pow_le_pow_right₀ (by norm_num) hs
  have hw : (0 : ℝ) < (1 / 2 : ℝ) ^ (s + 2 + delta)
      ∧ (1 / 2 : ℝ) ^ (s + 2 + delta) ≤ 1 / 256 := by
    constructor
    · positivity
    · calc (1 / 2 : ℝ) ^ (s + 2 + delta) ≤ (1 / 2 : ℝ) ^ 8 := by
            apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
            omega
        _ = 1 / 256 := by norm_num
  have hUw : (3 / 2 : ℝ) ^ (t + 2) * (1 / 2 : ℝ) ^ (s + 2 + delta)
      ≤ (3 / 2 : ℝ) ^ (t + 2) / 256 := by
    have hmul : (3 / 2 : ℝ) ^ (t + 2) * (1 / 2 : ℝ) ^ (s + 2 + delta)
        ≤ (3 / 2 : ℝ) ^ (t + 2) * (1 / 256) :=
      mul_le_mul_of_nonneg_left hw.2
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (t + 2))
    linarith [hmul]
  have hVinv : (1 : ℝ) / (3 / 2 : ℝ) ^ s ≤ 16 / 81 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ s)]
    linarith [hV]
  have hterm : (1 - (1 / 2 : ℝ) ^ (s + 2 + delta)) / (3 / 2 : ℝ) ^ s
      ≤ 16 / 81 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ s)]
    nlinarith [hV, hw.1]
  constructor <;> nlinarith [hU, hV, hw.1, hw.2, hUw, hVinv, hterm,
    pow_pos (by norm_num : (0 : ℝ) < 3 / 2) s,
    pow_pos (by norm_num : (0 : ℝ) < 3 / 2) (t + 2)]

theorem slope_signs_s {s delta t : ℕ} (hs : 4 ≤ s) (hd : 2 ≤ delta) :
    gapAlpha s delta t s 0 < 0
      ∧ 0 < gapAlpha s delta t s 1 := by
  rw [gapAlpha_s_acde, gapAlpha_s_deac]
  have hU : (9 : ℝ) / 4 ≤ (3 / 2 : ℝ) ^ (t + 2) := by
    calc (9 : ℝ) / 4 = (3 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ (t + 2) := by
          apply pow_le_pow_right₀ (by norm_num)
          omega
  have hV : (81 : ℝ) / 16 ≤ (3 / 2 : ℝ) ^ s := by
    calc (81 : ℝ) / 16 = (3 / 2 : ℝ) ^ 4 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ s :=
          pow_le_pow_right₀ (by norm_num) hs
  have hw : (0 : ℝ) < (1 / 2 : ℝ) ^ (s + 2 + delta)
      ∧ (1 / 2 : ℝ) ^ (s + 2 + delta) ≤ 1 / 256 := by
    constructor
    · positivity
    · calc (1 / 2 : ℝ) ^ (s + 2 + delta) ≤ (1 / 2 : ℝ) ^ 8 := by
            apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
            omega
        _ = 1 / 256 := by norm_num
  have hUw : (3 / 2 : ℝ) ^ (t + 2) * (1 / 2 : ℝ) ^ (s + 2 + delta)
      ≤ (3 / 2 : ℝ) ^ (t + 2) / 256 := by
    have hmul : (3 / 2 : ℝ) ^ (t + 2) * (1 / 2 : ℝ) ^ (s + 2 + delta)
        ≤ (3 / 2 : ℝ) ^ (t + 2) * (1 / 256) :=
      mul_le_mul_of_nonneg_left hw.2
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (t + 2))
    linarith [hmul]
  have hVinv : (1 : ℝ) / (3 / 2 : ℝ) ^ s ≤ 16 / 81 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ s)]
    linarith [hV]
  have hterm : (1 - 4 * (1 / 2 : ℝ) ^ (s + 2 + delta)) / (3 / 2 : ℝ) ^ s
      ≤ 16 / 81 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ s)]
    nlinarith [hV, hw.1]
  constructor <;> nlinarith [hU, hV, hw.1, hw.2, hUw, hVinv, hterm,
    pow_pos (by norm_num : (0 : ℝ) < 3 / 2) s,
    pow_pos (by norm_num : (0 : ℝ) < 3 / 2) (t + 2)]

end Fc012CorrectedStage5
