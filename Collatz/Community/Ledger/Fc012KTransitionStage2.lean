import Mathlib
import Collatz.Community.Ledger.Fc012KTransitionStage1

/-! Fc012KTransitionStage2 for lean-63beab3e1f1d: exact coefficient
identity coeff = V * (1/4 + K/8 - E_pair) = 3/2 - num/den, with
e = Yc * P / 4 and T = Tstar P Yc Y. The bound |coeff - 3/2| < 1/50
under 1 <= K <= 3, V >= 656, Uc >= 262144, 0 <= T <= 13/10000,
0 <= Y <= 1/4, 0 <= e <= 1/1000 is the next stage. Nothing here
establishes E or Gamma. -/
namespace Fc012KTransitionStage2

open Fc012KTransitionStage1

theorem coeff_eq {Uc K Yc Y P V : ℝ} (hV : V ≠ 0) (hK : K = Yc * Uc)
    (hD : aD Uc Yc Y P V - aA Uc K ≠ 0)
    (hden : -3 * K * V + 8 * Uc * V - 6 * V + 4 * Y + 4 * (Yc * P / 4) - 4 ≠ 0) :
    V * (1 / 4 + K / 8 - (aA Uc K * cstar Uc K Yc Y P V + bA K V))
      = 3 / 2
        - (-5 * K ^ 2 * V ^ 2 - 8 * K * Tstar P Yc Y * V - 28 * K * V ^ 2
            + 12 * K * V * Y + 12 * K * V * (Yc * P / 4) + 8 * K * V
            + 48 * Tstar P Yc Y * Uc * V - 40 * Tstar P Yc Y * V
            + 12 * V ^ 2 + 72 * V * Y + 72 * V * (Yc * P / 4) - 80 * V
            - 48 * Y - 48 * (Yc * P / 4) + 48)
          / (8 * (-3 * K * V + 8 * Uc * V - 6 * V + 4 * Y
              + 4 * (Yc * P / 4) - 4)) := by
  subst hK
  set E : ℝ := -3 * (Yc * Uc) * V + 8 * Uc * V - 6 * V + 4 * Y
      + 4 * (Yc * P / 4) - 4 with hE
  have hDd : aD Uc Yc Y P V - aA Uc (Yc * Uc) = E / (4 * V) := by
    unfold aD aA
    rw [hE]
    field_simp [hV]
    ring
  have h8 : (8 : ℝ) * E ≠ 0 := mul_ne_zero (by norm_num) hden
  rw [pair_value hD, hDd]
  unfold aA bA aD bD Tstar
  field_simp [hV, hden, h8]
  rw [hE]
  ring
end Fc012KTransitionStage2
