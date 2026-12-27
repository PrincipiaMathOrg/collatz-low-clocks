import Mathlib

/- [lean-b] lean-bc542e5fa252 stage16 abstract core (DRAFT, gated
   behind chain0400; do not submit manually).
   Density factor equality case and quarter-point values.
   Caller hypotheses only: CDF/Q(B)/Gamma NOT established. -/

namespace QBCdfStage16

theorem density_factor_eq_midpoint_iff (a b y : ℝ)
    (h1 : a < y) (h2 : y < b) :
    1 / (y - a) + 1 / (b - y) = 4 / (b - a)
      ↔ y = (a + b) / 2 := by
  have hu : (0 : ℝ) < y - a := sub_pos.mpr h1
  have hv : (0 : ℝ) < b - y := sub_pos.mpr h2
  have hd : (0 : ℝ) < b - a := by linarith
  have hpos : (0 : ℝ) < (y - a) * (b - y) := mul_pos hu hv
  have h1' : 1 / (y - a) + 1 / (b - y) = (b - a) / ((y - a) * (b - y)) := by
    field_simp
    ring
  rw [h1', div_eq_div_iff hpos.ne' hd.ne']
  constructor
  · intro h
    have hsq : ((y - a) - (b - y)) ^ 2 = 0 := by nlinarith [h]
    have : (y - a) - (b - y) = 0 := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hsq
    linarith
  · intro h
    rw [h]
    ring

theorem density_factor_quarter (a b : ℝ) (h : a < b) :
    1 / ((3 * a + b) / 4 - a) + 1 / (b - (3 * a + b) / 4)
      = 16 / (3 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (3 * a + b) / 4 - a = (b - a) / 4 := by ring
  have e2 : b - (3 * a + b) / 4 = 3 * (b - a) / 4 := by ring
  rw [e1, e2]
  field_simp
  ring

end QBCdfStage16
