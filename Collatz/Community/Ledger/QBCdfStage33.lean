import Mathlib

/- [lean-b] lean-bc542e5fa252 stage33 abstract core (DRAFT, gated
   behind chain1500; do not submit manually).
   Density factor eighteenth point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage33

theorem density_factor_eighteenth (a b : ℝ) (h : a < b) :
    1 / ((17 * a + b) / 18 - a) + 1 / (b - (17 * a + b) / 18)
      = 324 / (17 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (17 * a + b) / 18 - a = (b - a) / 18 := by ring
  have e2 : b - (17 * a + b) / 18 = 17 * (b - a) / 18 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_eighteenth_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((17 * a + b) / 18 - a) + 1 / (b - (17 * a + b) / 18)
      = 1 / ((a + 17 * b) / 18 - a) + 1 / (b - (a + 17 * b) / 18) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (17 * a + b) / 18 - a = (b - a) / 18 := by ring
  have e2 : b - (17 * a + b) / 18 = 17 * (b - a) / 18 := by ring
  have e3 : (a + 17 * b) / 18 - a = 17 * (b - a) / 18 := by ring
  have e4 : b - (a + 17 * b) / 18 = (b - a) / 18 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage33
