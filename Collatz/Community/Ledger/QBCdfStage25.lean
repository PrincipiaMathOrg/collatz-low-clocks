import Mathlib

/- [lean-b] lean-bc542e5fa252 stage25 abstract core (DRAFT, gated
   behind chain1000; do not submit manually).
   Density factor tenth point value and tenth/nine-tenth
   reflection equality. Caller hypotheses only:
   CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage25

theorem density_factor_tenth (a b : ℝ) (h : a < b) :
    1 / ((9 * a + b) / 10 - a) + 1 / (b - (9 * a + b) / 10)
      = 100 / (9 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (9 * a + b) / 10 - a = (b - a) / 10 := by ring
  have e2 : b - (9 * a + b) / 10 = 9 * (b - a) / 10 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_tenth_eq_nine_tenth (a b : ℝ) (h : a < b) :
    1 / ((9 * a + b) / 10 - a) + 1 / (b - (9 * a + b) / 10)
      = 1 / ((a + 9 * b) / 10 - a) + 1 / (b - (a + 9 * b) / 10) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (9 * a + b) / 10 - a = (b - a) / 10 := by ring
  have e2 : b - (9 * a + b) / 10 = 9 * (b - a) / 10 := by ring
  have e3 : (a + 9 * b) / 10 - a = 9 * (b - a) / 10 := by ring
  have e4 : b - (a + 9 * b) / 10 = (b - a) / 10 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage25
