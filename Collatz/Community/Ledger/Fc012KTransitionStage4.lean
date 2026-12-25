import Mathlib
import Collatz.Community.Ledger.Fc012KTransitionStage3

/-! Fc012KTransitionStage4 for lean-63beab3e1f1d: pair value bounds
1/4 + K/8 - (38/25)/V < E_pair < 1/4 + K/8 - (37/25)/V from the
Stage3 coefficient bound |coeff - 3/2| < 1/50. Abstract hypotheses
only; ACDE/DEAC/EACD dominance and E identification are later
stages. Nothing here establishes E or Gamma. -/
namespace Fc012KTransitionStage4

open Fc012KTransitionStage1 Fc012KTransitionStage2
  Fc012KTransitionStage3

theorem pair_value_bounds {Uc K Yc Y P V : ℝ}
    (hV656 : 656 ≤ V) (hUc : 256 * V ≤ Uc)
    (hK1 : 1 ≤ K) (hK3 : K ≤ 3) (hK : K = Yc * Uc)
    (hT0 : 0 ≤ Tstar P Yc Y) (hT : Tstar P Yc Y ≤ 13 / 10000)
    (hY0 : 0 ≤ Y) (hY : Y ≤ 1 / 4)
    (he0 : 0 ≤ Yc * P / 4) (he : Yc * P / 4 ≤ 1 / 1000)
    (hD : aD Uc Yc Y P V - aA Uc K ≠ 0)
    (hden : -3 * K * V + 8 * Uc * V - 6 * V + 4 * Y
      + 4 * (Yc * P / 4) - 4 ≠ 0) :
    1 / 4 + K / 8 - (38 / 25) / V
        < aA Uc K * cstar Uc K Yc Y P V + bA K V
      ∧ aA Uc K * cstar Uc K Yc Y P V + bA K V
        < 1 / 4 + K / 8 - (37 / 25) / V := by
  have hV0 : (0 : ℝ) < V := by linarith
  have h := coeff_sub_three_half_abs_lt hV656 hUc hK1 hK3 hK hT0 hT
    hY0 hY he0 he hD hden
  rw [abs_lt] at h
  constructor
  · have h1 : V * (1 / 4 + K / 8
        - (aA Uc K * cstar Uc K Yc Y P V + bA K V)) < 38 / 25 := by
      linarith [h.2]
    have h2 : 1 / 4 + K / 8
        - (aA Uc K * cstar Uc K Yc Y P V + bA K V) < (38 / 25) / V := by
      rw [lt_div_iff₀ hV0, mul_comm]
      exact h1
    linarith [h2]
  · have h1 : (37 : ℝ) / 25 < V * (1 / 4 + K / 8
        - (aA Uc K * cstar Uc K Yc Y P V + bA K V)) := by
      linarith [h.1]
    have h2 : (37 / 25) / V < 1 / 4 + K / 8
        - (aA Uc K * cstar Uc K Yc Y P V + bA K V) := by
      rw [div_lt_iff₀ hV0, mul_comm]
      exact h1
    linarith [h2]

end Fc012KTransitionStage4
