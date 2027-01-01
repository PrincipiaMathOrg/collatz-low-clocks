import Mathlib

/- [lean-b] lean-bc542e5fa252 stage6 abstract core (DRAFT, do not
   submit until chain1705/1715 finish).
   CDF F(y) = log(k(y-a)/(b-y)) / log(3/2) composed with the
   quantile y = (b r + a k)/(k + r) is log r / log(3/2); F is
   strictly monotone on (a,b); quantile is strictly monotone in r.
   M-piece formula and log-uniform measure are caller hypotheses:
   CDF/density of the actual measure NOT established. -/

namespace QBCdfStage6

/-- CDF at the quantile: F((b r + a k)/(k + r)) = log r / log (3/2). -/
theorem cdf_quantile (k a b r : ℝ) (hk : 0 < k) (hr : 0 < r)
    (hab : a < b) :
    Real.log (k * (((b * r + a * k) / (k + r)) - a)
        / (b - (b * r + a * k) / (k + r))) / Real.log (3 / 2)
      = Real.log r / Real.log (3 / 2) := by
  have hkr : (0 : ℝ) < k + r := by linarith
  have h1 : (b * r + a * k) / (k + r) - a = (b - a) * r / (k + r) := by
    field_simp
    ring
  have h2 : b - (b * r + a * k) / (k + r) = (b - a) * k / (k + r) := by
    field_simp
    ring
  have hR : k * (((b * r + a * k) / (k + r)) - a)
      / (b - (b * r + a * k) / (k + r)) = r := by
    rw [h1, h2]
    field_simp
  rw [hR]

/-- R(y) = k(y-a)/(b-y) is strictly monotone on (a, b). -/
theorem R_strictMonoOn (k a b : ℝ) (hk : 0 < k) :
    StrictMonoOn (fun y => k * (y - a) / (b - y)) (Set.Ioo a b) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hb1 : (0 : ℝ) < b - y₁ := by linarith [hy₁.2]
  have hb2 : (0 : ℝ) < b - y₂ := by linarith [hy₂.2]
  show k * (y₁ - a) / (b - y₁) < k * (y₂ - a) / (b - y₂)
  rw [lt_div_iff₀ hb2, div_mul_eq_mul_div, div_lt_iff₀ hb1]
  have hba : (0 : ℝ) < b - a := by linarith [hy₁.1, hy₁.2]
  nlinarith [mul_pos (mul_pos hk hba) (sub_pos.mpr hlt)]

/-- CDF F(y) = log R(y) / log (3/2) is strictly monotone on (a, b). -/
theorem cdf_strictMonoOn (k a b : ℝ) (hk : 0 < k) :
    StrictMonoOn
      (fun y => Real.log (k * (y - a) / (b - y)) / Real.log (3 / 2))
      (Set.Ioo a b) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hR := R_strictMonoOn k a b hk hy₁ hy₂ hlt
  have hpos1 : (0 : ℝ) < k * (y₁ - a) / (b - y₁) :=
    div_pos (mul_pos hk (sub_pos.mpr hy₁.1)) (sub_pos.mpr hy₁.2)
  have hlog : Real.log (k * (y₁ - a) / (b - y₁))
      < Real.log (k * (y₂ - a) / (b - y₂)) :=
    Real.log_lt_log hpos1 hR
  have hL : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  show Real.log (k * (y₁ - a) / (b - y₁)) / Real.log (3 / 2)
      < Real.log (k * (y₂ - a) / (b - y₂)) / Real.log (3 / 2)
  rw [lt_div_iff₀ hL, div_mul_cancel₀ _ (ne_of_gt hL)]
  exact hlog

/-- Quantile y(r) = (b r + a k)/(k + r) is strictly monotone in r > 0. -/
theorem quantile_strictMono (k a b r₁ r₂ : ℝ) (hk : 0 < k)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hab : a < b) (hlt : r₁ < r₂) :
    (b * r₁ + a * k) / (k + r₁) < (b * r₂ + a * k) / (k + r₂) := by
  have h1 : (0 : ℝ) < k + r₁ := by linarith
  have h2 : (0 : ℝ) < k + r₂ := by linarith
  rw [lt_div_iff₀ h2, div_mul_eq_mul_div, div_lt_iff₀ h1]
  nlinarith [mul_pos (mul_pos hk (sub_pos.mpr hab)) (sub_pos.mpr hlt)]

end QBCdfStage6
