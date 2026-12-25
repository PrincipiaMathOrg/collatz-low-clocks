import Mathlib

/- [lean-b] lean-bc542e5fa252 stage24 abstract core (DRAFT, gated
   behind chain0900; do not submit manually).
   Density factor ninth point value and ninth/eight-ninth
   reflection equality. Caller hypotheses only:
   CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage24

theorem density_factor_ninth (a b : ℝ) (h : a < b) :
    1 / ((8 * a + b) / 9 - a) + 1 / (b - (8 * a + b) / 9)
      = 81 / (8 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (8 * a + b) / 9 - a = (b - a) / 9 := by ring
  have e2 : b - (8 * a + b) / 9 = 8 * (b - a) / 9 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_ninth_eq_eight_ninth (a b : ℝ) (h : a < b) :
    1 / ((8 * a + b) / 9 - a) + 1 / (b - (8 * a + b) / 9)
      = 1 / ((a + 8 * b) / 9 - a) + 1 / (b - (a + 8 * b) / 9) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (8 * a + b) / 9 - a = (b - a) / 9 := by ring
  have e2 : b - (8 * a + b) / 9 = 8 * (b - a) / 9 := by ring
  have e3 : (a + 8 * b) / 9 - a = 8 * (b - a) / 9 := by ring
  have e4 : b - (a + 8 * b) / 9 = (b - a) / 9 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage24
