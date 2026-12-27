import Mathlib

/- [lean-b] lean-bc542e5fa252 stage19 abstract core (DRAFT, gated
   behind chain0610; do not submit manually).
   Density factor three-quarter point value and quarter/
   three-quarter reflection equality. Caller hypotheses only:
   CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage19

theorem density_factor_three_quarter (a b : ℝ) (h : a < b) :
    1 / ((a + 3 * b) / 4 - a) + 1 / (b - (a + 3 * b) / 4)
      = 16 / (3 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (a + 3 * b) / 4 - a = 3 * (b - a) / 4 := by ring
  have e2 : b - (a + 3 * b) / 4 = (b - a) / 4 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_quarter_eq_three_quarter (a b : ℝ) (h : a < b) :
    1 / ((3 * a + b) / 4 - a) + 1 / (b - (3 * a + b) / 4)
      = 1 / ((a + 3 * b) / 4 - a) + 1 / (b - (a + 3 * b) / 4) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (3 * a + b) / 4 - a = (b - a) / 4 := by ring
  have e2 : b - (3 * a + b) / 4 = 3 * (b - a) / 4 := by ring
  have e3 : (a + 3 * b) / 4 - a = 3 * (b - a) / 4 := by ring
  have e4 : b - (a + 3 * b) / 4 = (b - a) / 4 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage19
