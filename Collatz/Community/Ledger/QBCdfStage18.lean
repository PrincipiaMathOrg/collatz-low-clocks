import Mathlib

/- [lean-b] lean-bc542e5fa252 stage18 abstract core (DRAFT, gated
   behind chain0510; do not submit manually).
   Density factor two-thirds-point value, third/two-thirds
   reflection equality, and third-point exceeds midpoint value.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage18

theorem density_factor_two_thirds (a b : ℝ) (h : a < b) :
    1 / ((a + 2 * b) / 3 - a) + 1 / (b - (a + 2 * b) / 3)
      = 9 / (2 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (a + 2 * b) / 3 - a = 2 * (b - a) / 3 := by ring
  have e2 : b - (a + 2 * b) / 3 = (b - a) / 3 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_third_eq_two_thirds (a b : ℝ) (h : a < b) :
    1 / ((2 * a + b) / 3 - a) + 1 / (b - (2 * a + b) / 3)
      = 1 / ((a + 2 * b) / 3 - a) + 1 / (b - (a + 2 * b) / 3) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (2 * a + b) / 3 - a = (b - a) / 3 := by ring
  have e2 : b - (2 * a + b) / 3 = 2 * (b - a) / 3 := by ring
  have e3 : (a + 2 * b) / 3 - a = 2 * (b - a) / 3 := by ring
  have e4 : b - (a + 2 * b) / 3 = (b - a) / 3 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

theorem density_factor_third_gt_midpoint (a b : ℝ) (h : a < b) :
    4 / (b - a)
      < 1 / ((2 * a + b) / 3 - a) + 1 / (b - (2 * a + b) / 3) := by
  have hd : (0 : ℝ) < b - a := sub_pos.mpr h
  have e1 : (2 * a + b) / 3 - a = (b - a) / 3 := by ring
  have e2 : b - (2 * a + b) / 3 = 2 * (b - a) / 3 := by ring
  rw [e1, e2]
  have hpos : (0 : ℝ) < b - a := hd
  field_simp
  nlinarith [hpos]

end QBCdfStage18
