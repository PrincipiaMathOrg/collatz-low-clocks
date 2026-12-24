import Mathlib

/- [lean-b] lean-bc542e5fa252 stage55 abstract core (DRAFT, gated;
   do not submit manually).
   Density factor fortieth point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage55

theorem density_factor_fortieth (a b : ℝ) (h : a < b) :
    1 / ((39 * a + b) / 40 - a) + 1 / (b - (39 * a + b) / 40)
      = 1600 / (39 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (39 * a + b) / 40 - a = (b - a) / 40 := by ring
  have e2 : b - (39 * a + b) / 40 = 39 * (b - a) / 40 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_fortieth_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((39 * a + b) / 40 - a) + 1 / (b - (39 * a + b) / 40)
      = 1 / ((a + 39 * b) / 40 - a) + 1 / (b - (a + 39 * b) / 40) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (39 * a + b) / 40 - a = (b - a) / 40 := by ring
  have e2 : b - (39 * a + b) / 40 = 39 * (b - a) / 40 := by ring
  have e3 : (a + 39 * b) / 40 - a = 39 * (b - a) / 40 := by ring
  have e4 : b - (a + 39 * b) / 40 = (b - a) / 40 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage55
