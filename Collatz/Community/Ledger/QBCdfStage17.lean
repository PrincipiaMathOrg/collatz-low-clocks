import Mathlib

/- [lean-b] lean-bc542e5fa252 stage17 abstract core (DRAFT, gated
   behind chain0500; do not submit manually).
   Density factor third-point value and strict midpoint bound
   off midpoint. Caller hypotheses only: CDF/Q(B)/Gamma NOT
   established. -/

namespace QBCdfStage17

theorem density_factor_third (a b : ℝ) (h : a < b) :
    1 / ((2 * a + b) / 3 - a) + 1 / (b - (2 * a + b) / 3)
      = 9 / (2 * (b - a)) := by
  have hd : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have e1 : (2 * a + b) / 3 - a = (b - a) / 3 := by ring
  have e2 : b - (2 * a + b) / 3 = 2 * (b - a) / 3 := by ring
  rw [e1, e2]
  field_simp
  ring

theorem density_factor_gt_midpoint (a b y : ℝ)
    (h1 : a < y) (h2 : y < b) (hne : y ≠ (a + b) / 2) :
    4 / (b - a) < 1 / (y - a) + 1 / (b - y) := by
  have hu : (0 : ℝ) < y - a := sub_pos.mpr h1
  have hv : (0 : ℝ) < b - y := sub_pos.mpr h2
  have hd : (0 : ℝ) < b - a := by linarith
  have hpos : (0 : ℝ) < (y - a) * (b - y) := mul_pos hu hv
  have h1' : 1 / (y - a) + 1 / (b - y) = (b - a) / ((y - a) * (b - y)) := by
    field_simp
    ring
  rw [h1', lt_div_iff₀ hpos, div_mul_eq_mul_div, div_lt_iff₀ hd]
  have hne' : (y - a) - (b - y) ≠ 0 := by
    intro hz; apply hne; linarith
  nlinarith [sq_pos_of_ne_zero hne']

end QBCdfStage17
