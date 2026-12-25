import Mathlib

/- [lean-b] lean-bc542e5fa252 stage60 abstract core (DRAFT, gated;
   do not submit manually).
   Density factor fortyfifth point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage60

theorem density_factor_fortyfifth (a b : ℝ) (h : a < b) :
    1 / ((44 * a + b) / 45 - a) + 1 / (b - (44 * a + b) / 45)
      = 2025 / (44 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (44 * a + b) / 45 - a = (b - a) / 45 := by ring
  have e2 : b - (44 * a + b) / 45 = 44 * (b - a) / 45 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_fortyfifth_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((44 * a + b) / 45 - a) + 1 / (b - (44 * a + b) / 45)
      = 1 / ((a + 44 * b) / 45 - a) + 1 / (b - (a + 44 * b) / 45) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (44 * a + b) / 45 - a = (b - a) / 45 := by ring
  have e2 : b - (44 * a + b) / 45 = 44 * (b - a) / 45 := by ring
  have e3 : (a + 44 * b) / 45 - a = 44 * (b - a) / 45 := by ring
  have e4 : b - (a + 44 * b) / 45 = (b - a) / 45 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage60
