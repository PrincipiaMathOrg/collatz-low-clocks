import Mathlib

/- [lean-b] lean-bc542e5fa252 stage10 abstract core (DRAFT, gated
   behind chain2200; do not submit manually).
   Product bound behind stage9 AM-GM: (y-a)(b-y) <= ((b-a)/2)^2 on
   (a,b), reciprocal-of-density-factor bound, midpoint product.
   M-piece formula and log-uniform measure are caller hypotheses:
   CDF/density of the actual measure NOT established. -/

namespace QBCdfStage10

theorem prod_pos (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    0 < (y - a) * (b - y) := by
  exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)

theorem prod_le (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    (y - a) * (b - y) ≤ ((b - a) / 2) ^ 2 := by
  nlinarith [sq_nonneg (2 * y - a - b)]

theorem prod_midpoint (a b : ℝ) :
    ((a + b) / 2 - a) * (b - (a + b) / 2) = ((b - a) / 2) ^ 2 := by
  ring

/-- Reciprocal of the stage8/9 density factor is at most (b-a)/4. -/
theorem recip_factor_le (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    ((y - a) * (b - y)) / (b - a) ≤ (b - a) / 4 := by
  have hba : (0 : ℝ) < b - a := by linarith
  rw [div_le_iff₀ hba]
  have h := prod_le a b y h1 h2
  nlinarith [h]

theorem recip_factor_pos (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    0 < ((y - a) * (b - y)) / (b - a) := by
  have hba : (0 : ℝ) < b - a := by linarith
  exact div_pos (prod_pos a b y h1 h2) hba

end QBCdfStage10
