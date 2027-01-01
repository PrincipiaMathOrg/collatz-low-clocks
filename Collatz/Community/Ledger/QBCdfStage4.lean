import Mathlib

/- [lean-b] lean-bc542e5fa252 stage4 abstract core (DRAFT).
   Quantile closed form y=(b r+a k)/(k+r) returns the exact branch
   breakpoints at the join R values; CDF F=ln R/ln(3/2) is strictly
   monotone in R and maps R in [1,3/2] into [0,1]; density scaling
   by 1/ln(3/2) preserves the stage2 endpoint jump order.
   M-piece formula and log-uniform measure are caller hypotheses:
   CDF/density of the actual measure NOT established. -/

namespace QBCdfStage4

/-- Quantile endpoint identities per branch (rational, exact):
    (k,a,b) branches with join r values 1, 92/83, 290/249,
    3030/2153, 3/2 return breakpoints 245/1296, 263/1368, 81/416,
    1907/9280, 7229/34992. -/
theorem quantile_endpoint_values :
    ((1/4 : ℚ) * 1 + (1/8) * (79/83)) / (79/83 + 1) = 245/1296 ∧
    ((1/4 : ℚ) * (92/83) + (1/8) * (79/83)) / (79/83 + 92/83)
      = 263/1368 ∧
    ((3/8 : ℚ) * (92/83) + (1/8) * (250/83)) / (250/83 + 92/83)
      = 263/1368 ∧
    ((3/8 : ℚ) * (290/249) + (1/8) * (250/83)) / (250/83 + 290/249)
      = 81/416 ∧
    ((7/16 : ℚ) * (290/249) + (1/8) * (1010/249))
      / (1010/249 + 290/249) = 81/416 ∧
    ((7/16 : ℚ) * (3030/2153) + (1/8) * (1010/249))
      / (1010/249 + 3030/2153) = 1907/9280 ∧
    ((7/16 : ℚ) * (3030/2153) + (3/16) * (3030/167))
      / (3030/167 + 3030/2153) = 1907/9280 ∧
    ((7/16 : ℚ) * (3/2) + (3/16) * (3030/167))
      / (3030/167 + 3/2) = 7229/34992 := by
  norm_num

/-- CDF strictly monotone in R on positive R. -/
theorem cdf_strictMono_R (R₁ R₂ : ℝ) (h1 : 0 < R₁) (h2 : R₁ < R₂) :
    Real.log R₁ / Real.log (3/2) < Real.log R₂ / Real.log (3/2) := by
  have hpos : (0 : ℝ) < Real.log (3/2) := Real.log_pos (by norm_num)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right (Real.log_lt_log h1 h2) (inv_pos.mpr hpos)

/-- CDF range: R in [1, 3/2] gives F in [0,1]. -/
theorem cdf_mem_of_R_mem (R : ℝ) (h1 : 1 ≤ R) (h2 : R ≤ 3/2) :
    0 ≤ Real.log R / Real.log (3/2) ∧
    Real.log R / Real.log (3/2) ≤ 1 := by
  have hpos : (0 : ℝ) < Real.log (3/2) := Real.log_pos (by norm_num)
  constructor
  · exact div_nonneg (Real.log_nonneg h1) hpos.le
  · rw [div_le_one hpos]
    exact Real.log_le_log (by linarith) h2

/-- Density scale 1/ln(3/2) is positive and preserves order, so the
    stage2 up-jump at 1907/9280 (left factor 26912000/1608291 <
    right factor 21529600/359551) is an up-jump of the density. -/
theorem density_scale_pos_and_jump :
    (0 : ℝ) < 1 / Real.log (3/2) ∧
    (26912000/1608291 : ℝ) / Real.log (3/2)
      < (21529600/359551 : ℝ) / Real.log (3/2) := by
  have hpos : (0 : ℝ) < Real.log (3/2) := Real.log_pos (by norm_num)
  exact ⟨by positivity,
    by rw [div_eq_mul_inv, div_eq_mul_inv];
       exact mul_lt_mul_of_pos_right (by norm_num : (26912000/1608291 : ℝ) < 21529600/359551) (inv_pos.mpr hpos)⟩

end QBCdfStage4
