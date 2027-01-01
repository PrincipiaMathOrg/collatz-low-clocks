import Mathlib
import Collatz.Community.Ledger.CdeaGapTailCbound

/-! [lean-c] Stage6 for lean-febf58d527c2: affine root
inequalities for the three gaps and monotonicity of gapA in c
(slope nonnegative in the parametrisation range).
Full delta=4..9 components NOT established. -/
namespace CollatzConjecture.CdeaGap

theorem gapA_root_lt {X Y U V c : ℝ} (h : gapA X Y U V c < 0) :
    c * ((1 - X) * (V * U * (2 - Y) - V))
      < -((1 - X) * (-2 * Y * (V * U) - 2 * V + 4)) := by
  rw [gapA_affine] at h
  linarith

theorem gapD_root_lt {X Y U V c : ℝ} (h : gapD X Y U V c < 0) :
    c * ((1 - Y) * (1 + V * X * (1 - 2 * U)))
      < -((1 - Y) * (2 - 4 * X + 2 * V * X)) := by
  rw [gapD_affine] at h
  linarith

theorem gapM_root_lt {X U V P c : ℝ} (h : gapM X U V P c < 0) :
    c * ((1 - X) * (2 * (V * U)) - V * (P - X))
      < -((1 - X) * 4 - 2 * V * (P - X)) := by
  rw [gapM_affine] at h
  linarith

theorem gapA_slope_nonneg {X Y U V : ℝ} (hX : X ≤ 1) (hY : Y ≤ 1)
    (hU : 1 ≤ U) (hV : 0 ≤ V) :
    0 ≤ (1 - X) * (V * U * (2 - Y) - V) := by
  apply mul_nonneg (by linarith)
  have h1 : (1 : ℝ) ≤ U * (2 - Y) := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ U * (2 - Y) :=
          mul_le_mul hU (by linarith) (by norm_num) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hV]

theorem gapA_mono {X Y U V c1 c2 : ℝ} (hX : X ≤ 1) (hY : Y ≤ 1)
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hc : c1 ≤ c2) :
    gapA X Y U V c1 ≤ gapA X Y U V c2 := by
  rw [gapA_affine, gapA_affine]
  have hs := gapA_slope_nonneg hX hY hU hV
  have := mul_le_mul_of_nonneg_right hc hs
  linarith

end CollatzConjecture.CdeaGap
