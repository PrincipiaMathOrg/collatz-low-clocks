import Mathlib

/- [lean-b] lean-bc542e5fa252 stage59 abstract core (DRAFT, gated;
   do not submit manually).
   Density factor fortyfourth point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage59

theorem density_factor_fortyfourth (a b : ℝ) (h : a < b) :
    1 / ((43 * a + b) / 44 - a) + 1 / (b - (43 * a + b) / 44)
      = 1936 / (43 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (43 * a + b) / 44 - a = (b - a) / 44 := by ring
  have e2 : b - (43 * a + b) / 44 = 43 * (b - a) / 44 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_fortyfourth_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((43 * a + b) / 44 - a) + 1 / (b - (43 * a + b) / 44)
      = 1 / ((a + 43 * b) / 44 - a) + 1 / (b - (a + 43 * b) / 44) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (43 * a + b) / 44 - a = (b - a) / 44 := by ring
  have e2 : b - (43 * a + b) / 44 = 43 * (b - a) / 44 := by ring
  have e3 : (a + 43 * b) / 44 - a = 43 * (b - a) / 44 := by ring
  have e4 : b - (a + 43 * b) / 44 = (b - a) / 44 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage59
