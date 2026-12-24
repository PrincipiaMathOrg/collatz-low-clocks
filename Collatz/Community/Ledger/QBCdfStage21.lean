import Mathlib

/- [lean-b] lean-bc542e5fa252 stage21 abstract core (DRAFT, gated
   behind chain0800; do not submit manually).
   Density factor fifth point value and fifth/four-fifth
   reflection equality. Caller hypotheses only:
   CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage21

theorem density_factor_fifth (a b : ℝ) (h : a < b) :
    1 / ((4 * a + b) / 5 - a) + 1 / (b - (4 * a + b) / 5)
      = 25 / (4 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (4 * a + b) / 5 - a = (b - a) / 5 := by ring
  have e2 : b - (4 * a + b) / 5 = 4 * (b - a) / 5 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_fifth_eq_four_fifth (a b : ℝ) (h : a < b) :
    1 / ((4 * a + b) / 5 - a) + 1 / (b - (4 * a + b) / 5)
      = 1 / ((a + 4 * b) / 5 - a) + 1 / (b - (a + 4 * b) / 5) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (4 * a + b) / 5 - a = (b - a) / 5 := by ring
  have e2 : b - (4 * a + b) / 5 = 4 * (b - a) / 5 := by ring
  have e3 : (a + 4 * b) / 5 - a = 4 * (b - a) / 5 := by ring
  have e4 : b - (a + 4 * b) / 5 = (b - a) / 5 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage21
