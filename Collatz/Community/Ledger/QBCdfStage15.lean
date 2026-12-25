import Mathlib

/- [lean-b] lean-bc542e5fa252 stage15 abstract core (DRAFT, gated
   behind chain0300; do not submit manually).
   Density factor reflection invariance and midpoint value.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage15

theorem density_factor_reflect (a b y : ℝ) :
    1 / ((a + b - y) - a) + 1 / (b - (a + b - y))
      = 1 / (y - a) + 1 / (b - y) := by
  have e1 : (a + b - y) - a = b - y := by ring
  have e2 : b - (a + b - y) = y - a := by ring
  rw [e1, e2]
  ring

theorem density_factor_midpoint (a b : ℝ) (h : a < b) :
    1 / ((a + b) / 2 - a) + 1 / (b - (a + b) / 2) = 4 / (b - a) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (a + b) / 2 - a = (b - a) / 2 := by ring
  have e2 : b - (a + b) / 2 = (b - a) / 2 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_ge_midpoint (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    4 / (b - a) ≤ 1 / (y - a) + 1 / (b - y) := by
  have hu : (0 : ℝ) < y - a := sub_pos.mpr h1
  have hv : (0 : ℝ) < b - y := sub_pos.mpr h2
  have hd : (0 : ℝ) < b - a := by linarith
  have hpos : (0 : ℝ) < (y - a) * (b - y) := mul_pos hu hv
  have h1' : 1 / (y - a) + 1 / (b - y) = (b - a) / ((y - a) * (b - y)) := by
    field_simp
    ring
  rw [h1', le_div_iff₀ hpos, div_mul_eq_mul_div, div_le_iff₀ hd]
  have hsq : (0 : ℝ) ≤ ((y - a) - (b - y)) ^ 2 := sq_nonneg _
  nlinarith [hsq]

end QBCdfStage15
