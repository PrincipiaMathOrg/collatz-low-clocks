import Mathlib

/- [lean-b] lean-bc542e5fa252 stage58 abstract core (DRAFT, gated;
   do not submit manually).
   Density factor fortythird point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage58

theorem density_factor_fortythird (a b : ℝ) (h : a < b) :
    1 / ((42 * a + b) / 43 - a) + 1 / (b - (42 * a + b) / 43)
      = 1849 / (42 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (42 * a + b) / 43 - a = (b - a) / 43 := by ring
  have e2 : b - (42 * a + b) / 43 = 42 * (b - a) / 43 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_fortythird_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((42 * a + b) / 43 - a) + 1 / (b - (42 * a + b) / 43)
      = 1 / ((a + 42 * b) / 43 - a) + 1 / (b - (a + 42 * b) / 43) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (42 * a + b) / 43 - a = (b - a) / 43 := by ring
  have e2 : b - (42 * a + b) / 43 = 42 * (b - a) / 43 := by ring
  have e3 : (a + 42 * b) / 43 - a = 42 * (b - a) / 43 := by ring
  have e4 : b - (a + 42 * b) / 43 = (b - a) / 43 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage58
