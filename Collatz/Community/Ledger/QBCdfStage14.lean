import Mathlib

/- [lean-b] lean-bc542e5fa252 stage14 abstract core (DRAFT, gated
   behind chain0200; do not submit manually).
   Density factor product identity and reflection positivity.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage14

theorem density_factor_mul_prod (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    (1 / (y - a) + 1 / (b - y)) * ((y - a) * (b - y)) = b - a := by
  have hu : (y - a) ≠ 0 := ne_of_gt (sub_pos.mpr h1)
  have hv : (b - y) ≠ 0 := ne_of_gt (sub_pos.mpr h2)
  field_simp
  ring

theorem density_factor_reflect_pos (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    0 < 1 / ((a + b - y) - a) + 1 / (b - (a + b - y)) := by
  have e1 : (a + b - y) - a = b - y := by ring
  have e2 : b - (a + b - y) = y - a := by ring
  rw [e1, e2]
  have hu : (0 : ℝ) < y - a := sub_pos.mpr h1
  have hv : (0 : ℝ) < b - y := sub_pos.mpr h2
  positivity

theorem reflect_midpoint (a b : ℝ) : a + b - (a + b) / 2 = (a + b) / 2 := by
  ring

end QBCdfStage14
