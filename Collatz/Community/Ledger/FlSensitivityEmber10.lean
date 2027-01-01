import Mathlib

namespace CollatzConjecture.FLSensitivityEmber10

/-- Two-point reweighted mean: extremal law with mass `a` at `hi` and
mass `1 - a` at `lo`, with the `lo` point reweighted by factor `t`
relative to the `hi` point (n-1acfecff5f §2). -/
def reweightedMean (a lo hi t : ℚ) : ℚ :=
  (a * hi + (1 - a) * t * lo) / (a + (1 - a) * t)

/-- Range of the two-point reweighted mean: for `0 < a < 1`, `lo ≤ hi`,
`0 < R`, and relative reweighting `t` with `R⁻¹ ≤ t ≤ R`, the mean lies
between the endpoints at `t = R` (low point weighted up) and `t = R⁻¹`
(high point weighted up). The cleared difference is
`a * (1 - a) * (hi - lo) * (R - t) ≥ 0`. -/
theorem reweightedMean_range {a lo hi R t : ℚ} (ha0 : 0 < a) (ha1 : a < 1)
    (hloh : lo ≤ hi) (hR : 0 < R) (ht1 : R⁻¹ ≤ t) (ht2 : t ≤ R) :
    reweightedMean a lo hi R ≤ reweightedMean a lo hi t
      ∧ reweightedMean a lo hi t ≤ reweightedMean a lo hi R⁻¹ := by
  have h1a : (0 : ℚ) < 1 - a := by linarith
  have ht0 : (0 : ℚ) ≤ t := le_trans (inv_nonneg.mpr hR.le) ht1
  have hden : ∀ u : ℚ, 0 ≤ u → (0 : ℚ) < a + (1 - a) * u := by
    intro u hu
    have := mul_nonneg h1a.le hu
    linarith
  have hfactor1 : (0 : ℚ) ≤ a * (1 - a) * (hi - lo) * (R - t) := by
    apply mul_nonneg _ (sub_nonneg.mpr ht2)
    exact mul_nonneg (mul_nonneg ha0.le h1a.le) (sub_nonneg.mpr hloh)
  have hfactor2 : (0 : ℚ) ≤ a * (1 - a) * (hi - lo) * (t - R⁻¹) := by
    apply mul_nonneg _ (sub_nonneg.mpr ht1)
    exact mul_nonneg (mul_nonneg ha0.le h1a.le) (sub_nonneg.mpr hloh)
  constructor
  · unfold reweightedMean
    rw [div_le_iff₀ (hden R hR.le), div_mul_eq_mul_div, le_div_iff₀ (hden t ht0)]
    nlinarith [hfactor1]
  · unfold reweightedMean
    rw [div_le_iff₀ (hden t ht0), div_mul_eq_mul_div,
      le_div_iff₀ (hden R⁻¹ (inv_nonneg.mpr hR.le))]
    nlinarith [hfactor2]

/-- The extremal two-point law of n-1acfecff5f §2 has incident mean
`μ = 908/1000`: mass `307/374` at `975/1000`, mass `67/374` at `601/1000`. -/
theorem extremal_mean :
    (307 / 374 : ℚ) * (975 / 1000) + (67 / 374) * (601 / 1000) = 908 / 1000 := by
  norm_num

/-- Exact endpoint fractions of n-1acfecff5f §2: at the extremal law
(`a = 307/374`, `lo = 601/1000`, `hi = 975/1000`), the reweighted means
at `t = R` (lower endpoint) and `t = R⁻¹` (upper endpoint) for
`R = 3/2, 2, 3, 4, 10`. Decimales match the note's ranges
`[0.88276, 0.92750]`, `[0.86136, 0.93820]`, `[0.82702, 0.94964]`,
`[0.80068, 0.95565]`, `[0.71852, 0.96701]`. No census claim. -/
theorem endpoint_values :
    reweightedMean (307 / 374) (601 / 1000) (975 / 1000) (3 / 2 : ℚ)
        = 719451 / 815000
      ∧ reweightedMean (307 / 374) (601 / 1000) (975 / 1000) ((3 / 2 : ℚ)⁻¹)
        = 978509 / 1055000
      ∧ reweightedMean (307 / 374) (601 / 1000) (975 / 1000) (2 : ℚ)
        = 379859 / 441000
      ∧ reweightedMean (307 / 374) (601 / 1000) (975 / 1000) ((2 : ℚ)⁻¹)
        = 638917 / 681000
      ∧ reweightedMean (307 / 374) (601 / 1000) (975 / 1000) (3 : ℚ)
        = 210063 / 254000
      ∧ reweightedMean (307 / 374) (601 / 1000) (975 / 1000) ((3 : ℚ)⁻¹)
        = 469121 / 494000
      ∧ reweightedMean (307 / 374) (601 / 1000) (975 / 1000) (4 : ℚ)
        = 460393 / 575000
      ∧ reweightedMean (307 / 374) (601 / 1000) (975 / 1000) ((4 : ℚ)⁻¹)
        = 1237567 / 1295000
      ∧ reweightedMean (307 / 374) (601 / 1000) (975 / 1000) (10 : ℚ)
        = 140399 / 195400
      ∧ reweightedMean (307 / 374) (601 / 1000) (975 / 1000) ((10 : ℚ)⁻¹)
        = 3033517 / 3137000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [reweightedMean]

end CollatzConjecture.FLSensitivityEmber10
