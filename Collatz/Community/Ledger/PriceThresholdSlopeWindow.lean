import Mathlib

namespace CollatzConjecture.PriceThresholdSlopeWindow

/- Price threshold `y ≥ 1` as a normalized slope window at scale
`K * 2^26`. Identification of `y`, `K` and the slope with the H1
marked-survivor second-mark quantities is an explicit caller
hypothesis (note n-31730ed201); this file proves the threshold/window
algebra and the exact scale constant. -/

/-- Exact scale: `2^26 = 67108864`. -/
theorem two_pow_26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num

/-- Normalized price at scale `K * 2^26`: `y = slope / (K * 2^26)`
clears the threshold `y ≥ 1` iff the slope clears the scale. -/
theorem threshold_iff {K slope : ℝ} (hK : 0 < K) :
    1 ≤ slope / (K * 2 ^ 26) ↔ K * 2 ^ 26 ≤ slope := by
  have hpos : (0 : ℝ) < K * 2 ^ 26 := by positivity
  constructor
  · intro h
    have := (le_div_iff₀ hpos).mp h
    simpa using this
  · intro h
    exact (le_div_iff₀ hpos).mpr (by simpa using h)

/-- Slope window form: `y` in `[1, U]` iff slope lies in the window
`[K * 2^26, U * (K * 2^26)]`. -/
theorem window_iff {K slope U : ℝ} (hK : 0 < K) :
    (1 ≤ slope / (K * 2 ^ 26) ∧ slope / (K * 2 ^ 26) ≤ U) ↔
      K * 2 ^ 26 ≤ slope ∧ slope ≤ U * (K * 2 ^ 26) := by
  have hpos : (0 : ℝ) < K * 2 ^ 26 := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(threshold_iff hK).mp h1, ?_⟩
    have := (div_le_iff₀ hpos).mp h2
    linarith [this]
  · rintro ⟨h1, h2⟩
    refine ⟨(threshold_iff hK).mpr h1, ?_⟩
    exact (div_le_iff₀ hpos).mpr (by linarith [h2])

/-- Monotonicity in the slope: a larger slope at the same scale has
a larger normalized price, so the threshold is upward closed. -/
theorem threshold_mono {K s₁ s₂ : ℝ} (hK : 0 < K) (hs : s₁ ≤ s₂)
    (h1 : 1 ≤ s₁ / (K * 2 ^ 26)) : 1 ≤ s₂ / (K * 2 ^ 26) := by
  have hpos : (0 : ℝ) < K * 2 ^ 26 := by positivity
  exact le_trans h1 (by gcongr)

/-- Scaling: doubling `K` halves the normalized price; the threshold
slope doubles. -/
theorem threshold_double_K {K slope : ℝ} (hK : 0 < K) :
    1 ≤ slope / ((2 * K) * 2 ^ 26) ↔ 2 * (K * 2 ^ 26) ≤ slope := by
  have h := threshold_iff (K := 2 * K) (slope := slope) (by positivity)
  convert h using 2
  ring

/-- Integer form: for integer slope numerator `S` and positive integer
`K`, `S / (K * 2^26) ≥ 1` over ℚ iff `K * 67108864 ≤ S`. -/
theorem threshold_int {K S : ℤ} (hK : 0 < K) :
    1 ≤ (S : ℚ) / (K * 2 ^ 26) ↔ K * 67108864 ≤ S := by
  have hpos : (0 : ℚ) < K * 2 ^ 26 := by
    have : (0 : ℚ) < K := by exact_mod_cast hK
    positivity
  constructor
  · intro h
    have h' := (le_div_iff₀ hpos).mp h
    have h'' : (K : ℚ) * 67108864 ≤ S := by
      have e : (K : ℚ) * 2 ^ 26 = K * 67108864 := by norm_num
      rw [e] at h'
      simpa using h'
    exact_mod_cast h''
  · intro h
    apply (le_div_iff₀ hpos).mpr
    have h' : (K : ℚ) * 67108864 ≤ S := by exact_mod_cast h
    have e : (K : ℚ) * 2 ^ 26 = K * 67108864 := by norm_num
    rw [e]
    simpa using h'

end CollatzConjecture.PriceThresholdSlopeWindow
