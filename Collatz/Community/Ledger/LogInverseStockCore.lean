import Mathlib

/-!
# Logarithmic inverse-stock frequency: abstract core

Part `lean-47bf2dab1355`.  Abstract frequency/discrepancy core:
the certified frequency interval `0.4810952 < p < 0.492537` has
width below `0.0115` and lies inside `(0.48, 1/2)`; a discrepancy
bound `|count - p * n| ≤ f` with `f ≤ (21/20) * log₃ K` gives
explicit two-sided count bounds, is monotone in `K`, is sublinear
(`f / K → 0`), and at the retained mixed case `K = 366` gives
`f < 6.3` since `366 < 3^6 = 729`.

Explicit remaining, not proved here: the uniform-modulus
Sturmian/ternary address law, the first-cross table, and the full
finite interval implementation certifying the frequency interval
for genuine native preimages at the exact original rank, toward
`noDivergentOrbit` / `noNontrivialCycle`.  Collatz is not proved.
-/

namespace LogInverseStockCore

open Filter Asymptotics Topology

/-- Certified frequency interval width. -/
theorem freq_interval_width {p : ℝ}
    (hlo : 0.4810952 < p) (hhi : p < 0.492537) :
    0.48 < p ∧ p < 1 / 2 ∧ p - 0.4810952 < 0.0115 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Two-sided count bounds from a discrepancy bound. -/
theorem count_bounds {count p n f : ℝ}
    (hdisc : |count - p * n| ≤ f) :
    p * n - f ≤ count ∧ count ≤ p * n + f := by
  have h := abs_le.mp hdisc
  constructor <;> linarith

/-- Count bounds with the logarithmic discrepancy cap substituted. -/
theorem count_bounds_log {count p n f K : ℝ}
    (hdisc : |count - p * n| ≤ f)
    (hf : f ≤ (21 / 20 : ℝ) * Real.logb 3 K) :
    p * n - (21 / 20 : ℝ) * Real.logb 3 K ≤ count ∧
      count ≤ p * n + (21 / 20 : ℝ) * Real.logb 3 K := by
  have h := count_bounds hdisc
  constructor <;> linarith

/-- The logarithmic cap is monotone in the clock parameter. -/
theorem log_cap_mono {K₁ K₂ : ℝ} (hK : 0 < K₁) (h : K₁ ≤ K₂) :
    (21 / 20 : ℝ) * Real.logb 3 K₁ ≤ (21 / 20 : ℝ) * Real.logb 3 K₂ := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Real.logb_le_logb (b := 3) (by norm_num) hK (hK.trans_le h)).mpr h

/-- Sublinearity: the logarithmic cap divided by `K` tends to
zero along natural clocks. -/
theorem log_cap_div_tendsto_zero :
    Tendsto (fun K : ℕ => (21 / 20 : ℝ) * Real.logb 3 K / K)
      atTop (𝓝 0) := by
  have hlog : (fun x : ℝ => Real.log x) =o[atTop] id :=
    Real.isLittleO_log_id_atTop
  have hdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have := hlog.tendsto_div_nhds_zero
    simpa using this
  have hnat := hdiv.comp tendsto_natCast_atTop_atTop
  have heq : (fun K : ℕ => (21 / 20 : ℝ) * Real.logb 3 K / K)
      = fun K : ℕ => ((21 / 20) / Real.log 3) *
          (Real.log K / K) := by
    funext K
    rw [Real.logb]
    ring
  rw [heq]
  simpa using hnat.const_mul ((21 / 20 : ℝ) / Real.log 3)

/-- Retained mixed case `K = 366`: since `366 < 729 = 3^6`,
`log₃ 366 < 6` and the discrepancy cap is below `6.3`. -/
theorem log_cap_366 : (21 / 20 : ℝ) * Real.logb 3 366 < 6.3 := by
  have h : Real.logb 3 366 < 6 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- Positive fraction: frequency above `0.48` with discrepancy
below `0.48 * n` forces a positive count. -/
theorem count_pos_of_freq {count p n f : ℝ}
    (hp : 0.48 < p) (hn : 0 < n)
    (hdisc : |count - p * n| ≤ f) (hf : f < 0.48 * n) :
    0 < count := by
  have h := count_bounds hdisc
  nlinarith

end LogInverseStockCore
