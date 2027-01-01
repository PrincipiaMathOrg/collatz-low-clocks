import Mathlib

/- [lean-b] lean-bc542e5fa252 stage37 abstract core (DRAFT, gated;
   do not submit manually).
   Density factor twentysecond point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage37

theorem density_factor_twentysecond (a b : ℝ) (h : a < b) :
    1 / ((21 * a + b) / 22 - a) + 1 / (b - (21 * a + b) / 22)
      = 484 / (21 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (21 * a + b) / 22 - a = (b - a) / 22 := by ring
  have e2 : b - (21 * a + b) / 22 = 21 * (b - a) / 22 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_twentysecond_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((21 * a + b) / 22 - a) + 1 / (b - (21 * a + b) / 22)
      = 1 / ((a + 21 * b) / 22 - a) + 1 / (b - (a + 21 * b) / 22) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (21 * a + b) / 22 - a = (b - a) / 22 := by ring
  have e2 : b - (21 * a + b) / 22 = 21 * (b - a) / 22 := by ring
  have e3 : (a + 21 * b) / 22 - a = 21 * (b - a) / 22 := by ring
  have e4 : b - (a + 21 * b) / 22 = (b - a) / 22 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage37
