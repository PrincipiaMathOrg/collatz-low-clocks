import Mathlib

/- [lean-b] lean-bc542e5fa252 stage61 abstract core (DRAFT, gated;
   do not submit manually).
   Density factor fortysixth point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage61

theorem density_factor_fortysixth (a b : ℝ) (h : a < b) :
    1 / ((45 * a + b) / 46 - a) + 1 / (b - (45 * a + b) / 46)
      = 2116 / (45 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (45 * a + b) / 46 - a = (b - a) / 46 := by ring
  have e2 : b - (45 * a + b) / 46 = 45 * (b - a) / 46 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_fortysixth_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((45 * a + b) / 46 - a) + 1 / (b - (45 * a + b) / 46)
      = 1 / ((a + 45 * b) / 46 - a) + 1 / (b - (a + 45 * b) / 46) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (45 * a + b) / 46 - a = (b - a) / 46 := by ring
  have e2 : b - (45 * a + b) / 46 = 45 * (b - a) / 46 := by ring
  have e3 : (a + 45 * b) / 46 - a = 45 * (b - a) / 46 := by ring
  have e4 : b - (a + 45 * b) / 46 = (b - a) / 46 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage61
