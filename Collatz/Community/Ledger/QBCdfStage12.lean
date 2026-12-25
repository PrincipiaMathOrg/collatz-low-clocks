import Mathlib

/- [lean-b] lean-bc542e5fa252 stage12 abstract core (DRAFT, gated
   behind chain0000; do not submit manually).
   Strict midpoint minimality: density factor exceeds midpoint
   value off midpoint, equality iff y is midpoint. Caller
   hypotheses only: CDF/density NOT established. -/

namespace QBCdfStage12

theorem density_factor_eq_midpoint_iff (a b y : ℝ) (h1 : a < y) (h2 : y < b) :
    1 / (y - a) + 1 / (b - y) = 4 / (b - a) ↔ y = (a + b) / 2 := by
  have hu : (0 : ℝ) < y - a := sub_pos.mpr h1
  have hv : (0 : ℝ) < b - y := sub_pos.mpr h2
  have hba : (0 : ℝ) < b - a := by linarith
  have hid : 1 / (y - a) + 1 / (b - y) = (b - a) / ((y - a) * (b - y)) := by
    field_simp
    ring
  rw [hid]
  constructor
  · intro h
    have h2 : (b - a) * (b - a) = 4 * ((y - a) * (b - y)) := by
      field_simp at h
      linarith [h]
    have hsq : (2 * y - a - b) ^ 2 = 0 := by nlinarith [h2]
    have : 2 * y - a - b = 0 := pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hsq
    linarith
  · intro h
    rw [h]
    have e1 : (a + b) / 2 - a = (b - a) / 2 := by ring
    have e2 : b - (a + b) / 2 = (b - a) / 2 := by ring
    rw [e1, e2]
    field_simp
    ring

theorem density_factor_gt_midpoint (a b y : ℝ) (h1 : a < y) (h2 : y < b)
    (hne : y ≠ (a + b) / 2) :
    4 / (b - a) < 1 / (y - a) + 1 / (b - y) := by
  have hu : (0 : ℝ) < y - a := sub_pos.mpr h1
  have hv : (0 : ℝ) < b - y := sub_pos.mpr h2
  have hba : (0 : ℝ) < b - a := by linarith
  have hid : 1 / (y - a) + 1 / (b - y) = (b - a) / ((y - a) * (b - y)) := by
    field_simp
    ring
  rw [hid, lt_div_iff₀ (mul_pos hu hv), div_mul_eq_mul_div,
    div_lt_iff₀ hba]
  have hsq : (0 : ℝ) < (2 * y - a - b) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro hz
    apply hne
    linarith
  nlinarith [hsq]

end QBCdfStage12
