import Mathlib

/- [lean-b] lean-bc542e5fa252 stage38 abstract core (DRAFT, gated;
   do not submit manually).
   Density factor twentythird point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage38

theorem density_factor_twentythird (a b : ℝ) (h : a < b) :
    1 / ((22 * a + b) / 23 - a) + 1 / (b - (22 * a + b) / 23)
      = 529 / (22 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (22 * a + b) / 23 - a = (b - a) / 23 := by ring
  have e2 : b - (22 * a + b) / 23 = 22 * (b - a) / 23 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_twentythird_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((22 * a + b) / 23 - a) + 1 / (b - (22 * a + b) / 23)
      = 1 / ((a + 22 * b) / 23 - a) + 1 / (b - (a + 22 * b) / 23) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (22 * a + b) / 23 - a = (b - a) / 23 := by ring
  have e2 : b - (22 * a + b) / 23 = 22 * (b - a) / 23 := by ring
  have e3 : (a + 22 * b) / 23 - a = 22 * (b - a) / 23 := by ring
  have e4 : b - (a + 22 * b) / 23 = (b - a) / 23 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage38
