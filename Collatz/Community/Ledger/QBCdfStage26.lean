import Mathlib

/- [lean-b] lean-bc542e5fa252 stage26 abstract core (DRAFT, gated
   behind chain1100; do not submit manually).
   Density factor eleventh point value and eleventh/ten-eleventh
   reflection equality. Caller hypotheses only:
   CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage26

theorem density_factor_eleventh (a b : ℝ) (h : a < b) :
    1 / ((10 * a + b) / 11 - a) + 1 / (b - (10 * a + b) / 11)
      = 121 / (10 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (10 * a + b) / 11 - a = (b - a) / 11 := by ring
  have e2 : b - (10 * a + b) / 11 = 10 * (b - a) / 11 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_eleventh_eq_ten_eleventh (a b : ℝ) (h : a < b) :
    1 / ((10 * a + b) / 11 - a) + 1 / (b - (10 * a + b) / 11)
      = 1 / ((a + 10 * b) / 11 - a) + 1 / (b - (a + 10 * b) / 11) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (10 * a + b) / 11 - a = (b - a) / 11 := by ring
  have e2 : b - (10 * a + b) / 11 = 10 * (b - a) / 11 := by ring
  have e3 : (a + 10 * b) / 11 - a = 10 * (b - a) / 11 := by ring
  have e4 : b - (a + 10 * b) / 11 = (b - a) / 11 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage26
