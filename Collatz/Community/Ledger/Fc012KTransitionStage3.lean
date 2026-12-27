import Mathlib
import Collatz.Community.Ledger.Fc012KTransitionStage2

/-! Fc012KTransitionStage3 for lean-63beab3e1f1d: coefficient bound
|coeff - 3/2| < 1/50, i.e. coeff in (1.48, 1.52), from the exact
identity of Stage2. Abstract hypotheses only: 1 <= K <= 3, V >= 656,
256 * V <= Uc (concretely V = (3/2)^s, Uc >= 2^(s+2), s >= 16 gives
V/Uc <= 1/399), 0 <= Tstar <= 13/10000, 0 <= Y <= 1/4,
0 <= Yc * P / 4 <= 1/1000, plus the Stage2 nonvanishing hypotheses.
Nothing here establishes E or Gamma. -/
namespace Fc012KTransitionStage3

open Fc012KTransitionStage1 Fc012KTransitionStage2

/-- Numerator bound for the Stage2 fraction, abstract in T and e. -/
theorem num_abs_le {K V Uc Y T e : ℝ}
    (hK1 : 1 ≤ K) (hK3 : K ≤ 3) (hV : 656 ≤ V) (hUc0 : 0 ≤ Uc)
    (hT0 : 0 ≤ T) (hT : T ≤ 13 / 10000)
    (hY0 : 0 ≤ Y) (hY : Y ≤ 1 / 4)
    (he0 : 0 ≤ e) (he : e ≤ 1 / 1000) :
    |(-5 * K ^ 2 * V ^ 2 - 8 * K * T * V - 28 * K * V ^ 2
        + 12 * K * V * Y + 12 * K * V * e + 8 * K * V
        + 48 * T * Uc * V - 40 * T * V
        + 12 * V ^ 2 + 72 * V * Y + 72 * V * e - 80 * V
        - 48 * Y - 48 * e + 48)|
      ≤ 141 * V ^ 2 + Uc * V / 10 + 200 * V + 100 := by
  have hV0 : (0 : ℝ) ≤ V := by linarith
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hK2 : K ^ 2 ≤ 9 := by nlinarith
  have hK2V2 : K ^ 2 * V ^ 2 ≤ 9 * V ^ 2 :=
    mul_le_mul_of_nonneg_right hK2 (sq_nonneg V)
  have hKV : K * V ≤ 3 * V := mul_le_mul_of_nonneg_right hK3 hV0
  have hKV0 : (0 : ℝ) ≤ K * V := mul_nonneg hK0 hV0
  have hKVY : K * V * Y ≤ 3 * V / 4 := by
    have := mul_le_mul hKV hY hY0 (by linarith : (0:ℝ) ≤ 3 * V); linarith
  have hKVe : K * V * e ≤ 3 * V / 1000 := by
    have := mul_le_mul hKV he he0 (by linarith : (0:ℝ) ≤ 3 * V); linarith
  have hUcV0 : (0 : ℝ) ≤ Uc * V := mul_nonneg hUc0 hV0
  have hTUcV : T * Uc * V ≤ 13 * (Uc * V) / 10000 := by
    have h1 : T * (Uc * V) ≤ 13 / 10000 * (Uc * V) :=
      mul_le_mul_of_nonneg_right hT hUcV0
    linarith [h1]
  have hTV : T * V ≤ 13 * V / 10000 := by
    have := mul_le_mul_of_nonneg_right hT hV0; linarith
  rw [abs_le]
  constructor <;> nlinarith [hK2V2, hKV, hKVY, hKVe, hTUcV, hTV,
    mul_nonneg hK0 hV0, mul_nonneg hT0 hV0, mul_nonneg hY0 hV0,
    mul_nonneg he0 hV0, sq_nonneg V, hUcV0,
    mul_le_mul_of_nonneg_right hY hV0,
    mul_le_mul_of_nonneg_right he hV0]

theorem coeff_sub_three_half_abs_lt {Uc K Yc Y P V : ℝ}
    (hV656 : 656 ≤ V) (hUc : 256 * V ≤ Uc)
    (hK1 : 1 ≤ K) (hK3 : K ≤ 3) (hK : K = Yc * Uc)
    (hT0 : 0 ≤ Tstar P Yc Y) (hT : Tstar P Yc Y ≤ 13 / 10000)
    (hY0 : 0 ≤ Y) (hY : Y ≤ 1 / 4)
    (he0 : 0 ≤ Yc * P / 4) (he : Yc * P / 4 ≤ 1 / 1000)
    (hD : aD Uc Yc Y P V - aA Uc K ≠ 0)
    (hden : -3 * K * V + 8 * Uc * V - 6 * V + 4 * Y + 4 * (Yc * P / 4) - 4 ≠ 0) :
    |V * (1 / 4 + K / 8 - (aA Uc K * cstar Uc K Yc Y P V + bA K V)) - 3 / 2|
      < 1 / 50 := by
  have hV0 : (0 : ℝ) < V := by linarith
  have hUc0 : (0 : ℝ) < Uc := by linarith
  rw [coeff_eq (ne_of_gt hV0) hK hD hden]
  have hDpos : (0 : ℝ)
      < -3 * K * V + 8 * Uc * V - 6 * V + 4 * Y + 4 * (Yc * P / 4) - 4 := by
    nlinarith [mul_pos hUc0 hV0, mul_le_mul_of_nonneg_right hUc (le_of_lt hV0)]
  have hnum := num_abs_le hK1 hK3 hV656 (le_of_lt hUc0) hT0 hT hY0 hY he0 he
  have hV2 : V ^ 2 ≤ Uc * V / 256 := by
    nlinarith [mul_le_mul_of_nonneg_right hUc (le_of_lt hV0)]
  have hUcV : 656 * V ≤ Uc * V := by nlinarith [mul_pos hUc0 hV0]
  rw [show (3 : ℝ) / 2 - _ - 3 / 2
      = -(-5 * K ^ 2 * V ^ 2 - 8 * K * Tstar P Yc Y * V - 28 * K * V ^ 2
            + 12 * K * V * Y + 12 * K * V * (Yc * P / 4) + 8 * K * V
            + 48 * Tstar P Yc Y * Uc * V - 40 * Tstar P Yc Y * V
            + 12 * V ^ 2 + 72 * V * Y + 72 * V * (Yc * P / 4) - 80 * V
            - 48 * Y - 48 * (Yc * P / 4) + 48)
          / (8 * (-3 * K * V + 8 * Uc * V - 6 * V + 4 * Y
              + 4 * (Yc * P / 4) - 4)) by ring]
  have h8D : (0 : ℝ) < 8 * (-3 * K * V + 8 * Uc * V - 6 * V + 4 * Y
      + 4 * (Yc * P / 4) - 4) := mul_pos (by norm_num) hDpos
  have hDd : 8 * Uc * V - 15 * V - 4
      ≤ -3 * K * V + 8 * Uc * V - 6 * V + 4 * Y + 4 * (Yc * P / 4) - 4 := by
    have hKV : K * V ≤ 3 * V :=
      mul_le_mul_of_nonneg_right hK3 (le_of_lt hV0)
    linarith
  have hUcV2 : (430336 : ℝ) ≤ Uc * V := by
    nlinarith [mul_le_mul_of_nonneg_right hUc (le_of_lt hV0)]
  rw [abs_div, abs_neg, abs_of_pos h8D, div_lt_iff₀ h8D]
  nlinarith [hnum, hV2, hUcV, hUcV2, hDd, hDpos]

end Fc012KTransitionStage3
