import Mathlib

/- [lean-b] lean-bc542e5fa252 stage57 abstract core (DRAFT, gated;
   do not submit manually).
   Density factor fortysecond point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage57

theorem density_factor_fortysecond (a b : ℝ) (h : a < b) :
    1 / ((41 * a + b) / 42 - a) + 1 / (b - (41 * a + b) / 42)
      = 1764 / (41 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (41 * a + b) / 42 - a = (b - a) / 42 := by ring
  have e2 : b - (41 * a + b) / 42 = 41 * (b - a) / 42 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_fortysecond_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((41 * a + b) / 42 - a) + 1 / (b - (41 * a + b) / 42)
      = 1 / ((a + 41 * b) / 42 - a) + 1 / (b - (a + 41 * b) / 42) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (41 * a + b) / 42 - a = (b - a) / 42 := by ring
  have e2 : b - (41 * a + b) / 42 = 41 * (b - a) / 42 := by ring
  have e3 : (a + 41 * b) / 42 - a = 41 * (b - a) / 42 := by ring
  have e4 : b - (a + 41 * b) / 42 = (b - a) / 42 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage57
