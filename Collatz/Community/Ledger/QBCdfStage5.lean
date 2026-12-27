import Mathlib

/- [lean-b] lean-bc542e5fa252 stage5 abstract core (DRAFT).
   Quantile inverse bridge: y = (b r + a k)/(k + r) iff
   r = k (y - a)/(b - y) (stage3 R form), and CDF inverse
   R = (3/2) ^ (log R / log (3/2)) for R > 0 (rpow).
   M-piece formula and log-uniform measure are caller hypotheses:
   CDF/density of the actual measure NOT established. -/

namespace QBCdfStage5

/-- Forward: quantile formula gives stage3 R value. -/
theorem R_of_quantile (k a b r : ℝ) (hk : 0 < k) (hr : 0 < r)
    (hab : a < b) :
    k * (((b * r + a * k) / (k + r)) - a)
        / (b - (b * r + a * k) / (k + r)) = r := by
  have hkr : (0 : ℝ) < k + r := by linarith
  have h1 : (b * r + a * k) / (k + r) - a = (b - a) * r / (k + r) := by
    field_simp
    ring
  have h2 : b - (b * r + a * k) / (k + r) = (b - a) * k / (k + r) := by
    field_simp
    ring
  rw [h1, h2]
  field_simp

/-- Inverse: stage3 R value r at y in (a,b) gives quantile formula. -/
theorem quantile_of_R (k a b y r : ℝ) (hk : 0 < k)
    (h1 : a < y) (h2 : y < b)
    (hr : r = k * (y - a) / (b - y)) :
    y = (b * r + a * k) / (k + r) := by
  have hby : (0 : ℝ) < b - y := by linarith
  have hrpos : 0 < r := by
    rw [hr]
    exact div_pos (mul_pos hk (sub_pos.mpr h1)) hby
  have hkr : (0 : ℝ) < k + r := by linarith
  rw [hr]
  field_simp
  ring

/-- Quantile lies strictly inside (a, b). -/
theorem quantile_mem (k a b r : ℝ) (hk : 0 < k) (hr : 0 < r)
    (hab : a < b) :
    a < (b * r + a * k) / (k + r) ∧
    (b * r + a * k) / (k + r) < b := by
  have hkr : (0 : ℝ) < k + r := by linarith
  constructor
  · rw [lt_div_iff₀ hkr]
    nlinarith
  · rw [div_lt_iff₀ hkr]
    nlinarith

/-- CDF inverse: (3/2) ^ F = R where F = log R / log (3/2), R > 0. -/
theorem rpow_cdf (R : ℝ) (hR : 0 < R) :
    (3 / 2 : ℝ) ^ (Real.log R / Real.log (3 / 2)) = R := by
  have hpos : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  rw [mul_div_cancel₀ _ hpos.ne']
  exact Real.exp_log hR

end QBCdfStage5
