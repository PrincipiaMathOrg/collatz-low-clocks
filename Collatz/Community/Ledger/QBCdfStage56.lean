import Mathlib

/- [lean-b] lean-bc542e5fa252 stage56 abstract core (DRAFT, gated;
   do not submit manually).
   Density factor fortyfirst point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage56

theorem density_factor_fortyfirst (a b : ℝ) (h : a < b) :
    1 / ((40 * a + b) / 41 - a) + 1 / (b - (40 * a + b) / 41)
      = 1681 / (40 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (40 * a + b) / 41 - a = (b - a) / 41 := by ring
  have e2 : b - (40 * a + b) / 41 = 40 * (b - a) / 41 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_fortyfirst_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((40 * a + b) / 41 - a) + 1 / (b - (40 * a + b) / 41)
      = 1 / ((a + 40 * b) / 41 - a) + 1 / (b - (a + 40 * b) / 41) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (40 * a + b) / 41 - a = (b - a) / 41 := by ring
  have e2 : b - (40 * a + b) / 41 = 40 * (b - a) / 41 := by ring
  have e3 : (a + 40 * b) / 41 - a = 40 * (b - a) / 41 := by ring
  have e4 : b - (a + 40 * b) / 41 = (b - a) / 41 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage56
