import Mathlib

/-! Fc012UpperAlgebra stage2 for lean-0f0d6887cae1 (thinking-k fc012).
Slope signs + F_r upper algebra, abstract U V w. Stage1 pair identities
landed e0bf8a4f (Fc012PairIdentities, not imported: standalone algebra).
E_peak identification and items (2)(3) NOT established by this file. -/

namespace Fc012UpperAlgebra

theorem pairS_slope_pos {U V w : ℝ} (hU : 1 ≤ U) (hV : 81 / 16 ≤ V)
    (hw0 : 0 ≤ w) (hw : w ≤ 1 / 256) :
    0 < (2 * U - 1) / 4 - 2 * U * w + w - (1 - 4 * w) / V := by
  have hV0 : (0 : ℝ) < V := by linarith
  have h1 : (1 - 4 * w) / V ≤ 16 / 81 := by
    rw [div_le_iff₀ hV0]
    linarith
  have h2 : (1 : ℝ) / 2 - 2 * w ≤ U * (1 / 2 - 2 * w) := by
    apply le_mul_of_one_le_left _ hU
    linarith
  linarith

theorem pairS_slope_neg {U w : ℝ} (hU : 1 ≤ U) (hw : w ≤ 1 / 256) :
    -(6 * U + 1) / 4 + 3 * U * w + 1 < 0 := by
  have h : U * w ≤ U / 256 := by
    have := mul_le_mul_of_nonneg_left hw (by linarith : (0 : ℝ) ≤ U)
    linarith
  linarith

theorem pairR_slope_neg {U : ℝ} (hU : 9 / 4 ≤ U) :
    -3 * U / 2 + 2 ≤ -11 / 8 := by linarith

theorem pairR_upper {U V : ℝ} (hV : 81 / 16 ≤ V) (hU : 3 * V / 2 ≤ U) :
    (5 * V - 12) * (U * V - 1) / (V * (8 * U * V - 9 * V - 4))
      ≤ 5 / 8 - 1 / V := by
  have hV0 : (0 : ℝ) < V := by linarith
  have hUV : 3 * V ^ 2 / 2 ≤ U * V := by
    have h := mul_le_mul_of_nonneg_right hU (le_of_lt hV0)
    nlinarith
  have hV2 : 81 / 16 * V ≤ V ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hV (le_of_lt hV0)
    nlinarith
  have hden : 0 < V * (8 * U * V - 9 * V - 4) := by
    apply mul_pos hV0
    nlinarith
  rw [div_le_iff₀ hden]
  have hdiff : (5 / 8 - 1 / V) * (V * (8 * U * V - 9 * V - 4))
      - (5 * V - 12) * (U * V - 1)
      = 4 * (U * V) - 45 / 8 * V ^ 2 + 23 / 2 * V - 8 := by
    field_simp
    ring
  nlinarith

end Fc012UpperAlgebra
