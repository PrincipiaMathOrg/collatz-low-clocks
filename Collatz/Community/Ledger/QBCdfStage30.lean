import Mathlib

/- [lean-b] lean-bc542e5fa252 stage30 abstract core (DRAFT, gated
   behind chain1310; do not submit manually).
   Density factor fifteenth point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage30

theorem density_factor_fifteenth (a b : ℝ) (h : a < b) :
    1 / ((14 * a + b) / 15 - a) + 1 / (b - (14 * a + b) / 15)
      = 225 / (14 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (14 * a + b) / 15 - a = (b - a) / 15 := by ring
  have e2 : b - (14 * a + b) / 15 = 14 * (b - a) / 15 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_fifteenth_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((14 * a + b) / 15 - a) + 1 / (b - (14 * a + b) / 15)
      = 1 / ((a + 14 * b) / 15 - a) + 1 / (b - (a + 14 * b) / 15) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (14 * a + b) / 15 - a = (b - a) / 15 := by ring
  have e2 : b - (14 * a + b) / 15 = 14 * (b - a) / 15 := by ring
  have e3 : (a + 14 * b) / 15 - a = 14 * (b - a) / 15 := by ring
  have e4 : b - (a + 14 * b) / 15 = (b - a) / 15 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage30
