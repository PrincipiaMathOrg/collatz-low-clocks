import Mathlib

/- [lean-b] lean-bc542e5fa252 stage20 abstract core (DRAFT, gated
   behind chain0700; do not submit manually).
   Density factor eighth point value and eighth/seven-eighth
   reflection equality. Caller hypotheses only:
   CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage20

theorem density_factor_eighth (a b : ℝ) (h : a < b) :
    1 / ((7 * a + b) / 8 - a) + 1 / (b - (7 * a + b) / 8)
      = 64 / (7 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (7 * a + b) / 8 - a = (b - a) / 8 := by ring
  have e2 : b - (7 * a + b) / 8 = 7 * (b - a) / 8 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_eighth_eq_seven_eighth (a b : ℝ) (h : a < b) :
    1 / ((7 * a + b) / 8 - a) + 1 / (b - (7 * a + b) / 8)
      = 1 / ((a + 7 * b) / 8 - a) + 1 / (b - (a + 7 * b) / 8) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (7 * a + b) / 8 - a = (b - a) / 8 := by ring
  have e2 : b - (7 * a + b) / 8 = 7 * (b - a) / 8 := by ring
  have e3 : (a + 7 * b) / 8 - a = 7 * (b - a) / 8 := by ring
  have e4 : b - (a + 7 * b) / 8 = (b - a) / 8 := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

end QBCdfStage20
