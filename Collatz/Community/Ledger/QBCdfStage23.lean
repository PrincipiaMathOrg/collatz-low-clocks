import Mathlib

/- [lean-b] lean-bc542e5fa252 stage23 abstract core (DRAFT, gated
   behind chain0900; do not submit manually).
   Density factor seventh point value and seventh/six-seventh
   reflection equality. Caller hypotheses only:
   CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage23

theorem density_factor_seventh (a b : ℝ) (h : a < b) :
    1 / ((6 * a + b) / 7 - a) + 1 / (b - (6 * a + b) / 7)
      = 49 / (6 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (6 * a + b) / 7 - a = (b - a) / 7 := by ring
  have e2 : b - (6 * a + b) / 7 = 6 * (b - a) / 7 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_seventh_eq_six_seventh (a b : ℝ) (h : a < b) :
    1 / ((6 * a + b) / 7 - a) + 1 / (b - (6 * a + b) / 7)
      = 1 / ((a + 6 * b) / 7 - a) + 1 / (b - (a + 6 * b) / 7) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (6 * a + b) / 7 - a = (b - a) / 7 := by ring
  have e2 : b - (6 * a + b) / 7 = 6 * (b - a) / 7 := by ring
  have e3 : (a + 6 * b) / 7 - a = 6 * (b - a) / 7 := by ring
  have e4 : b - (a + 6 * b) / 7 = (b - a) / 7 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage23
