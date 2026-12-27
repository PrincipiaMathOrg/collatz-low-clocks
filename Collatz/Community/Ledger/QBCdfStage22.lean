import Mathlib

/- [lean-b] lean-bc542e5fa252 stage22 abstract core (DRAFT, gated
   behind chain0800; do not submit manually).
   Density factor sixth point value and sixth/five-sixth
   reflection equality. Caller hypotheses only:
   CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage22

theorem density_factor_sixth (a b : ℝ) (h : a < b) :
    1 / ((5 * a + b) / 6 - a) + 1 / (b - (5 * a + b) / 6)
      = 36 / (5 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (5 * a + b) / 6 - a = (b - a) / 6 := by ring
  have e2 : b - (5 * a + b) / 6 = 5 * (b - a) / 6 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_sixth_eq_five_sixth (a b : ℝ) (h : a < b) :
    1 / ((5 * a + b) / 6 - a) + 1 / (b - (5 * a + b) / 6)
      = 1 / ((a + 5 * b) / 6 - a) + 1 / (b - (a + 5 * b) / 6) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (5 * a + b) / 6 - a = (b - a) / 6 := by ring
  have e2 : b - (5 * a + b) / 6 = 5 * (b - a) / 6 := by ring
  have e3 : (a + 5 * b) / 6 - a = 5 * (b - a) / 6 := by ring
  have e4 : b - (a + 5 * b) / 6 = (b - a) / 6 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage22
