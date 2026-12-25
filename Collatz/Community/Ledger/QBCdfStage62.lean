import Mathlib

/- [lean-b] lean-bc542e5fa252 stage62 abstract core (DRAFT, gated;
   do not submit manually).
   Density factor fortyseventh point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage62

theorem density_factor_fortyseventh (a b : ℝ) (h : a < b) :
    1 / ((46 * a + b) / 47 - a) + 1 / (b - (46 * a + b) / 47)
      = 2209 / (46 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (46 * a + b) / 47 - a = (b - a) / 47 := by ring
  have e2 : b - (46 * a + b) / 47 = 46 * (b - a) / 47 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_fortyseventh_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((46 * a + b) / 47 - a) + 1 / (b - (46 * a + b) / 47)
      = 1 / ((a + 46 * b) / 47 - a) + 1 / (b - (a + 46 * b) / 47) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (46 * a + b) / 47 - a = (b - a) / 47 := by ring
  have e2 : b - (46 * a + b) / 47 = 46 * (b - a) / 47 := by ring
  have e3 : (a + 46 * b) / 47 - a = 46 * (b - a) / 47 := by ring
  have e4 : b - (a + 46 * b) / 47 = (b - a) / 47 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage62
