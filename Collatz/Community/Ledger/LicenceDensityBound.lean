import Mathlib

namespace CollatzConjecture.LicenceDensityBound

open Finset

/-- Per-word `h`-class uniqueness: two covered `h` values for fixed
`(word, r, e)` lie in the same class modulo `3^(r+o)`. -/
theorem h_class_unique {c h₁ h₂ : ℤ} {r o : ℕ}
    (h₁' : h₁ ≡ c [ZMOD 3 ^ (r + o)])
    (h₂' : h₂ ≡ c [ZMOD 3 ^ (r + o)]) :
    h₁ ≡ h₂ [ZMOD 3 ^ (r + o)] :=
  h₁'.trans h₂'.symm

/-- Weight cap, shallow case: `r ≤ 3` forces `r + o ≥ 14`
(explicit pricing hypothesis), so weight `3^-(r+o) ≤ 3^-14`. -/
theorem weight_le_shallow {r o : ℕ} (h : 14 ≤ r + o) :
    (1 : ℝ) / 3 ^ (r + o) ≤ 1 / 3 ^ 14 := by
  have hpow : (3 : ℝ) ^ 14 ≤ 3 ^ (r + o) :=
    pow_le_pow_right₀ (by norm_num) h
  have hpos : (0 : ℝ) < 3 ^ (r + o) := by positivity
  rw [div_le_div_iff₀ hpos (by positivity)]
  simp only [one_mul]
  exact hpow

/-- Weight cap, deep case: `r ≥ 4` forces `r + o ≥ 42`. -/
theorem weight_le_deep {r o : ℕ} (h : 42 ≤ r + o) :
    (1 : ℝ) / 3 ^ (r + o) ≤ 1 / 3 ^ 42 := by
  have hpow : (3 : ℝ) ^ 42 ≤ 3 ^ (r + o) :=
    pow_le_pow_right₀ (by norm_num) h
  have hpos : (0 : ℝ) < 3 ^ (r + o) := by positivity
  rw [div_le_div_iff₀ hpos (by positivity)]
  simp only [one_mul]
  exact hpow

/-- All-depth licence density bound from counting: if shallow terms
number `N₁`, deep terms `N₂`, and the explicit counting estimate
`N₁/3^14 + N₂/3^42 < 19/100` holds (forced-prefix word count
`C(o+v-9, o-4)` and e-congruences are inputs to that estimate),
then total licence density `< 0.19`. -/
theorem density_lt {ι : Type*} (I₁ I₂ : Finset ι) (w : ι → ℝ)
    (hw₁ : ∀ i ∈ I₁, w i ≤ 1 / 3 ^ 14)
    (hw₂ : ∀ i ∈ I₂, w i ≤ 1 / 3 ^ 42)
    (hcount : (I₁.card : ℝ) / 3 ^ 14 + I₂.card / 3 ^ 42 < 19 / 100) :
    ∑ i ∈ I₁, w i + ∑ i ∈ I₂, w i < 19 / 100 := by
  have h₁ : ∑ i ∈ I₁, w i ≤ (I₁.card : ℝ) / 3 ^ 14 := by
    calc ∑ i ∈ I₁, w i ≤ ∑ _i ∈ I₁, (1 / 3 ^ 14 : ℝ) :=
          Finset.sum_le_sum hw₁
      _ = (I₁.card : ℝ) / 3 ^ 14 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have h₂ : ∑ i ∈ I₂, w i ≤ (I₂.card : ℝ) / 3 ^ 42 := by
    calc ∑ i ∈ I₂, w i ≤ ∑ _i ∈ I₂, (1 / 3 ^ 42 : ℝ) :=
          Finset.sum_le_sum hw₂
      _ = (I₂.card : ℝ) / 3 ^ 42 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

/-- Licence mechanism cannot cover the ray: density `< 19/100`
is incompatible with full coverage density `1`. -/
theorem cannot_cover_ray {density : ℝ}
    (h : density < 19 / 100) (hcover : density = 1) : False := by
  rw [hcover] at h
  norm_num at h

end CollatzConjecture.LicenceDensityBound
