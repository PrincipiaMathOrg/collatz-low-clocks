import Mathlib
import Collatz.Community.Ledger.Fc012KTransitionStage4

/-! Fc012KTransitionStage5 for lean-63beab3e1f1d: cstar sign and
size, dominance prep. Under the Stage3/4 abstract bounds,
0 < cstar <= 9/(2*Uc): numerator bA-bD = 3+K/2-(2+Tstar)/V
in (0, 9/2), denominator aD-aA >= Uc. Abstract only; ACDE/DEAC/
EACD dominance at cstar and E identification remain. Nothing
here establishes E or Gamma. -/
namespace Fc012KTransitionStage5

open Fc012KTransitionStage1 Fc012KTransitionStage2

theorem cstar_pos_and_le {Uc K Yc Y P V : ℝ}
    (hV656 : 656 ≤ V) (hUc : 256 * V ≤ Uc)
    (hK1 : 1 ≤ K) (hK3 : K ≤ 3) (hK : K = Yc * Uc)
    (hT0 : 0 ≤ Tstar P Yc Y) (hT : Tstar P Yc Y ≤ 13 / 10000)
    (hY0 : 0 ≤ Y) (hY : Y ≤ 1 / 4)
    (he0 : 0 ≤ Yc * P / 4) (he : Yc * P / 4 ≤ 1 / 1000) :
    0 < cstar Uc K Yc Y P V
      ∧ cstar Uc K Yc Y P V ≤ 9 / (2 * Uc) := by
  have hV0 : (0 : ℝ) < V := by linarith
  have hUc0 : (0 : ℝ) < Uc := by linarith
  have hnum_eq : bA K V - bD P Yc Y V
      = 3 + K / 2 - (2 + Tstar P Yc Y) / V :=
    bA_sub_bD (ne_of_gt hV0)
  have hden_eq : aD Uc Yc Y P V - aA Uc K
      = 2 * Uc - 3 * K / 4 - 3 / 2 - (1 - Y) / V
        + Yc * P / (4 * V) := aD_sub_aA hK
  have ht1 : (2 + Tstar P Yc Y) / V ≤ 1 / 100 := by
    rw [div_le_iff₀ hV0]
    nlinarith [hT, hV656]
  have ht1pos : (0 : ℝ) < (2 + Tstar P Yc Y) / V := by
    apply div_pos _ hV0
    linarith [hT0]
  have ht2 : (1 - Y) / V ≤ 1 / 100 := by
    rw [div_le_iff₀ hV0]
    nlinarith [hY0, hV656]
  have heV : (0 : ℝ) ≤ Yc * P / (4 * V) := by
    have h4V : (0 : ℝ) < 4 * V := by linarith
    have heq : Yc * P / (4 * V) = (Yc * P / 4) / V := by ring
    rw [heq]
    exact div_nonneg he0 hV0.le
  have hnum_pos : (0 : ℝ) < bA K V - bD P Yc Y V := by
    rw [hnum_eq]; linarith [ht1, hK1]
  have hnum_lt : bA K V - bD P Yc Y V < 9 / 2 := by
    rw [hnum_eq]; linarith [ht1pos, hK3]
  have hden_ge : Uc ≤ aD Uc Yc Y P V - aA Uc K := by
    rw [hden_eq]; nlinarith [hUc, hK3, ht2, heV, hV656]
  have hden_pos : (0 : ℝ) < aD Uc Yc Y P V - aA Uc K := by
    linarith [hden_ge, hUc0]
  constructor
  · unfold cstar
    exact div_pos hnum_pos hden_pos
  · unfold cstar
    rw [div_le_iff₀ hden_pos]
    have hprod : (9 / 2 : ℝ) ≤ 9 / (2 * Uc)
        * (aD Uc Yc Y P V - aA Uc K) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0:ℝ) < 2 * Uc)]
      nlinarith [hden_ge, hUc0,
        mul_le_mul_of_nonneg_left hden_ge (by norm_num : (0:ℝ) ≤ 9)]
    linarith [hnum_lt, hprod]

end Fc012KTransitionStage5
