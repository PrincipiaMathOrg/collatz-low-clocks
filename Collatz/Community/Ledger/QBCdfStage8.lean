import Mathlib

/- [lean-b] lean-bc542e5fa252 stage8 abstract core (DRAFT, gated
   behind chain2010; do not submit manually).
   Density factor algebra: 1/(y-a) + 1/(b-y) = (b-a)/((y-a)(b-y)),
   positive inside (a,b), each summand below the sum.
   M-piece formula and log-uniform measure are caller hypotheses:
   CDF/density of the actual measure NOT established. -/

namespace QBCdfStage8

theorem density_factor_eq (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    1 / (y - a) + 1 / (b - y) = (b - a) / ((y - a) * (b - y)) := by
  have hu : (0 : ℝ) < y - a := sub_pos.mpr h1
  have hv : (0 : ℝ) < b - y := sub_pos.mpr h2
  field_simp
  ring

theorem density_factor_pos (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    0 < 1 / (y - a) + 1 / (b - y) := by
  have hu : (0 : ℝ) < y - a := sub_pos.mpr h1
  have hv : (0 : ℝ) < b - y := sub_pos.mpr h2
  positivity

theorem density_factor_gt_left (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    1 / (y - a) < 1 / (y - a) + 1 / (b - y) := by
  have hv : (0 : ℝ) < b - y := sub_pos.mpr h2
  have : (0 : ℝ) < 1 / (b - y) := by positivity
  linarith

theorem density_factor_gt_right (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    1 / (b - y) < 1 / (y - a) + 1 / (b - y) := by
  have hu : (0 : ℝ) < y - a := sub_pos.mpr h1
  have : (0 : ℝ) < 1 / (y - a) := by positivity
  linarith

/-- Scaled density (stage7 derivative) is positive: log(3/2) > 0. -/
theorem scaled_density_pos (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    0 < (1 / (y - a) + 1 / (b - y)) / Real.log (3 / 2) := by
  have hlog : (0 : ℝ) < Real.log (3 / 2) := by
    apply Real.log_pos
    norm_num
  exact div_pos (density_factor_pos a b y h1 h2) hlog

end QBCdfStage8
