import Mathlib

/-!
# E_peak `fac` sharp abstract bounds

Abstract real-variable form of the delegated `E_peak` factor estimate:
for `m ≥ 4`, `G ∈ [1/3, 1]`, `x = (1+G)(2/3)^m`, `K = G/3^m`,
`r = K/x`, and `Uc ≥ 9/4` with `x < 2*Uc`, the factor
`fac = (1-r/2)(1+K-x)/(1-x/(2*Uc))` satisfies `175/288 < fac < 1`.

The proof is the delegated route: `r ≤ 1/32`, `x-K ≤ 31/81`
(`m = 4` versus `m ≥ 5` split), denominator in `(0,1)`, and
`1+K-x ≤ 1-31x/32`.  Abstract only: no census/`E` identification,
no `Q(B)`/ChartAsk claim is made here.
-/

namespace EPeakFacSharp

/-- Abstract core: the factor bounds from the three numerical inputs
`r ≤ 1/32`, `x-K ≤ 31/81`, `Uc ≥ 9/4` (plus positivity/`x < 2*Uc`). -/
theorem fac_bounds_of {x K r Uc : ℝ}
    (hx : 0 < x) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 32)
    (hK : K = r * x) (hxK : x - K ≤ 31 / 81)
    (hUc : 9 / 4 ≤ Uc) (hxUc : x < 2 * Uc) :
    175 / 288 < (1 - r / 2) * (1 + K - x) / (1 - x / (2 * Uc)) ∧
      (1 - r / 2) * (1 + K - x) / (1 - x / (2 * Uc)) < 1 := by
  have hUcpos : 0 < Uc := by linarith
  have hden_pos : 0 < 1 - x / (2 * Uc) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hden_lt : 1 - x / (2 * Uc) < 1 := by
    have : 0 < x / (2 * Uc) := by positivity
    linarith
  have hA_ge : 63 / 64 ≤ 1 - r / 2 := by linarith
  have hA_le : 1 - r / 2 ≤ 1 := by linarith
  have hB_ge : 50 / 81 ≤ 1 + K - x := by linarith
  have hprod_ge : 175 / 288 ≤ (1 - r / 2) * (1 + K - x) := by
    have h := mul_le_mul hA_ge hB_ge (by norm_num) (by linarith)
    norm_num at h ⊢
    linarith
  constructor
  · rw [lt_div_iff₀ hden_pos]
    have h1 : 175 / 288 * (1 - x / (2 * Uc)) < 175 / 288 := by
      have := mul_lt_mul_of_pos_left hden_lt (show (0 : ℝ) < 175 / 288 by norm_num)
      simpa using this
    linarith
  · rw [div_lt_one hden_pos]
    have hK_le : K ≤ x / 32 := by
      rw [hK]
      have := mul_le_mul_of_nonneg_right hr hx.le
      linarith
    have hB_le : 1 + K - x ≤ 1 - 31 * x / 32 := by linarith
    have hprod_le : (1 - r / 2) * (1 + K - x) ≤ 1 - 31 * x / 32 := by
      calc (1 - r / 2) * (1 + K - x) ≤ 1 + K - x :=
            mul_le_of_le_one_left (by linarith) hA_le
        _ ≤ 1 - 31 * x / 32 := hB_le
    have hfrac : x / (2 * Uc) < 31 * x / 32 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hx, hUc]
    linarith

/-- Delegated statement: `175/288 < fac < 1` in the
`m ≥ 4`, `G ∈ [1/3,1]`, `Uc ≥ 9/4`, `x < 2*Uc` setup. -/
theorem fac_bounds {m : ℕ} {G Uc : ℝ}
    (hm : 4 ≤ m) (hG0 : 1 / 3 ≤ G) (hG1 : G ≤ 1)
    (hUc : 9 / 4 ≤ Uc)
    (hxUc : (1 + G) * (2 / 3 : ℝ) ^ m < 2 * Uc) :
    175 / 288 <
        (1 - (G / 3 ^ m) / ((1 + G) * (2 / 3 : ℝ) ^ m) / 2) *
          (1 + G / 3 ^ m - (1 + G) * (2 / 3 : ℝ) ^ m) /
          (1 - (1 + G) * (2 / 3 : ℝ) ^ m / (2 * Uc)) ∧
      (1 - (G / 3 ^ m) / ((1 + G) * (2 / 3 : ℝ) ^ m) / 2) *
          (1 + G / 3 ^ m - (1 + G) * (2 / 3 : ℝ) ^ m) /
          (1 - (1 + G) * (2 / 3 : ℝ) ^ m / (2 * Uc)) < 1 := by
  set x : ℝ := (1 + G) * (2 / 3 : ℝ) ^ m with hx_def
  set K : ℝ := G / 3 ^ m with hK_def
  have hGpos : 0 < G := by linarith
  have hx : 0 < x := by positivity
  have hKpos : 0 < K := by positivity
  have h2m : (16 : ℝ) ≤ 2 ^ m := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hm
    norm_num at h
    exact h
  -- `32 * K ≤ x`, i.e. `r = K / x ≤ 1 / 32`.
  have h32K : 32 * K ≤ x := by
    rw [hx_def, hK_def, div_pow]
    rw [show (32 : ℝ) * (G / 3 ^ m) = 32 * G / 3 ^ m by ring]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 ^ m), mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero m (by norm_num : (3 : ℝ) ≠ 0))]
    have h1 : (16 : ℝ) * (1 + G) ≤ 2 ^ m * (1 + G) :=
      mul_le_mul_of_nonneg_right h2m (by linarith)
    nlinarith [hG1, h1]
  have hr : K / x ≤ 1 / 32 := by
    rw [div_le_iff₀ hx]
    linarith
  have hr0 : 0 ≤ K / x := div_nonneg hKpos.le hx.le
  -- `x - K ≤ 31 / 81`, split `m = 4` versus `m ≥ 5`.
  have hxK : x - K ≤ 31 / 81 := by
    by_cases hm4 : m = 4
    · subst hm4
      rw [hx_def, hK_def]
      norm_num
      linarith
    · have hm5 : 5 ≤ m := by omega
      have hpow : (2 / 3 : ℝ) ^ m ≤ 32 / 243 := by
        obtain ⟨k, hk⟩ : ∃ k, m = 5 + k := ⟨m - 5, by omega⟩
        rw [hk, pow_add]
        have hle : (2 / 3 : ℝ) ^ k ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        have h := mul_le_mul_of_nonneg_left hle
          (show (0 : ℝ) ≤ (2 / 3) ^ 5 by positivity)
        norm_num at h ⊢
        linarith
      have hx_le : x ≤ 64 / 243 := by
        rw [hx_def]
        have h := mul_le_mul_of_nonneg_right hpow
          (show (0 : ℝ) ≤ 1 + G by linarith)
        nlinarith [h, hG1, hpow]
      linarith [hKpos.le]
  exact fac_bounds_of hx hr0 hr (div_mul_cancel₀ K hx.ne').symm hxK hUc hxUc

end EPeakFacSharp
