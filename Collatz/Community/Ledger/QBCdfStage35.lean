import Mathlib

/- [lean-b] lean-bc542e5fa252 stage35 abstract core (DRAFT, gated
   behind chain1600; do not submit manually).
   Density factor twentieth point value and reflection equality.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage35

theorem density_factor_twentieth (a b : ℝ) (h : a < b) :
    1 / ((19 * a + b) / 20 - a) + 1 / (b - (19 * a + b) / 20)
      = 400 / (19 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (19 * a + b) / 20 - a = (b - a) / 20 := by ring
  have e2 : b - (19 * a + b) / 20 = 19 * (b - a) / 20 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_twentieth_eq_reflect (a b : ℝ) (h : a < b) :
    1 / ((19 * a + b) / 20 - a) + 1 / (b - (19 * a + b) / 20)
      = 1 / ((a + 19 * b) / 20 - a) + 1 / (b - (a + 19 * b) / 20) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (19 * a + b) / 20 - a = (b - a) / 20 := by ring
  have e2 : b - (19 * a + b) / 20 = 19 * (b - a) / 20 := by ring
  have e3 : (a + 19 * b) / 20 - a = 19 * (b - a) / 20 := by ring
  have e4 : b - (a + 19 * b) / 20 = (b - a) / 20 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage35
