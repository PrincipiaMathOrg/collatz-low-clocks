import Mathlib

/- [lean-b] lean-bc542e5fa252 stage34 abstract core (DRAFT, gated
   behind chain1510; do not submit manually).
   Density factor nineteenth point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage34

theorem density_factor_nineteenth (a b : ℝ) (h : a < b) :
    1 / ((18 * a + b) / 19 - a) + 1 / (b - (18 * a + b) / 19)
      = 361 / (18 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (18 * a + b) / 19 - a = (b - a) / 19 := by ring
  have e2 : b - (18 * a + b) / 19 = 18 * (b - a) / 19 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_nineteenth_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((18 * a + b) / 19 - a) + 1 / (b - (18 * a + b) / 19)
      = 1 / ((a + 18 * b) / 19 - a) + 1 / (b - (a + 18 * b) / 19) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (18 * a + b) / 19 - a = (b - a) / 19 := by ring
  have e2 : b - (18 * a + b) / 19 = 18 * (b - a) / 19 := by ring
  have e3 : (a + 18 * b) / 19 - a = 18 * (b - a) / 19 := by ring
  have e4 : b - (a + 18 * b) / 19 = (b - a) / 19 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage34
