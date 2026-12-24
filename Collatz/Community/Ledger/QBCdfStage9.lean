import Mathlib

/- [lean-b] lean-bc542e5fa252 stage9 abstract core (DRAFT, gated
   behind chain2100; do not submit manually).
   Density factor lower bound: 1/(y-a) + 1/(b-y) >= 4/(b-a) on
   (a,b), equality at the midpoint y = (a+b)/2 (AM-GM).
   M-piece formula and log-uniform measure are caller hypotheses:
   CDF/density of the actual measure NOT established. -/

namespace QBCdfStage9

theorem density_factor_ge (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    4 / (b - a) ≤ 1 / (y - a) + 1 / (b - y) := by
  have hu : (0 : ℝ) < y - a := sub_pos.mpr h1
  have hv : (0 : ℝ) < b - y := sub_pos.mpr h2
  have hba : (0 : ℝ) < b - a := by linarith
  have hid : 1 / (y - a) + 1 / (b - y) = (b - a) / ((y - a) * (b - y)) := by
    field_simp
    ring
  rw [hid, le_div_iff₀ (mul_pos hu hv), div_mul_eq_mul_div,
    div_le_iff₀ hba]
  nlinarith [sq_nonneg (2 * y - a - b)]

theorem density_factor_midpoint (a b : ℝ) (hab : a < b) :
    1 / ((a + b) / 2 - a) + 1 / (b - (a + b) / 2) = 4 / (b - a) := by
  have hba : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have e1 : (a + b) / 2 - a = (b - a) / 2 := by ring
  have e2 : b - (a + b) / 2 = (b - a) / 2 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem scaled_density_ge (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    (4 / (b - a)) / Real.log (3 / 2)
      ≤ (1 / (y - a) + 1 / (b - y)) / Real.log (3 / 2) := by
  have hlog : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  exact div_le_div_of_nonneg_right (density_factor_ge a b y h1 h2)
    (le_of_lt hlog)

end QBCdfStage9
