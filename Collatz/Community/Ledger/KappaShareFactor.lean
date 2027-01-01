import Mathlib

/-!
# κ-weighted share bound with factor 1/μ (20/17 at μ = 17/20)

For a finite set `s` of atoms with weights `κ i ∈ [0,1]` and mean weight at least `μ > 0`,
the κ-weighted share of any subset `A ⊆ s` is at most `(1/μ)` times its counting share.
At `μ = 17/20 = 0.85` the factor is `20/17 < 6/5`. The factor `1/μ` is attained
(weight 1 on `A` and total weight exactly `μ·|s|`), so it cannot be lowered; in particular
`1/μ < 6/5` holds exactly when `μ > 5/6`.

Part lean-cc56c6e1cf5d. This is a counting/average lemma: it gives `Q` at no single caller.
-/

namespace KappaShareFactor

open Finset

variable {ι : Type*}

/-- Hits carry at most one unit of weight each: `∑_A κ ≤ |A|`. -/
theorem sum_le_card (A : Finset ι) (κ : ι → ℝ) (h1 : ∀ i ∈ A, κ i ≤ 1) :
    ∑ i ∈ A, κ i ≤ A.card := by
  calc ∑ i ∈ A, κ i ≤ ∑ _i ∈ A, (1 : ℝ) := Finset.sum_le_sum h1
    _ = A.card := by simp

/-- General form: mean weight `≥ μ > 0` gives κ-share `≤ (1/μ)·(|A|/|s|)`. -/
theorem share_le {s A : Finset ι} (hA : A ⊆ s) (κ : ι → ℝ)
    (h1 : ∀ i ∈ s, κ i ≤ 1) {μ : ℝ} (hμ : 0 < μ) (hs : 0 < s.card)
    (hmean : μ * s.card ≤ ∑ i ∈ s, κ i) :
    (∑ i ∈ A, κ i) / (∑ i ∈ s, κ i) ≤ (1 / μ) * ((A.card : ℝ) / s.card) := by
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs
  have hT : 0 < ∑ i ∈ s, κ i := lt_of_lt_of_le (mul_pos hμ hN) hmean
  have hAk : ∑ i ∈ A, κ i ≤ A.card := sum_le_card A κ (fun i hi => h1 i (hA hi))
  have hrhs : (1 / μ) * ((A.card : ℝ) / s.card) = (A.card : ℝ) / (μ * s.card) := by
    field_simp
  rw [hrhs, div_le_div_iff₀ hT (mul_pos hμ hN)]
  have hAc : (0 : ℝ) ≤ A.card := by positivity
  have hpos : (0 : ℝ) ≤ μ * s.card := (mul_pos hμ hN).le
  nlinarith [mul_le_mul_of_nonneg_left hmean hAc, mul_le_mul_of_nonneg_right hAk hpos]

/-- The stated case `μ = 17/20`: κ-share `≤ (20/17)·(|A|/N)`. -/
theorem share_le_twenty_seventeenths {s A : Finset ι} (hA : A ⊆ s) (κ : ι → ℝ)
    (h1 : ∀ i ∈ s, κ i ≤ 1) (hs : 0 < s.card)
    (hmean : (17 / 20 : ℝ) * s.card ≤ ∑ i ∈ s, κ i) :
    (∑ i ∈ A, κ i) / (∑ i ∈ s, κ i) ≤ (20 / 17) * ((A.card : ℝ) / s.card) := by
  have := share_le hA κ h1 (by norm_num : (0 : ℝ) < 17 / 20) hs hmean
  simpa [one_div] using this

/-- And `(20/17)·(|A|/N) < (6/5)·(|A|/N)` whenever `A` is nonempty. -/
theorem share_lt_six_fifths {s A : Finset ι} (hA : A ⊆ s) (κ : ι → ℝ)
    (h1 : ∀ i ∈ s, κ i ≤ 1) (hs : 0 < s.card) (hAne : 0 < A.card)
    (hmean : (17 / 20 : ℝ) * s.card ≤ ∑ i ∈ s, κ i) :
    (∑ i ∈ A, κ i) / (∑ i ∈ s, κ i) < (6 / 5) * ((A.card : ℝ) / s.card) := by
  have h := share_le_twenty_seventeenths hA κ h1 hs hmean
  have hq : (0 : ℝ) < (A.card : ℝ) / s.card := by
    have : (0 : ℝ) < A.card := by exact_mod_cast hAne
    have : (0 : ℝ) < s.card := by exact_mod_cast hs
    positivity
  linarith

/-- Sharpness: with weight 1 on `A` and total weight exactly `μ·|s|`, the share equals
`(1/μ)·(|A|/|s|)`, so the factor `1/μ` of `share_le` cannot be lowered. -/
theorem share_attained {s A : Finset ι} (κ : ι → ℝ) (hone : ∀ i ∈ A, κ i = 1)
    {μ : ℝ} (hμ : 0 < μ) (hs : 0 < s.card) (htot : ∑ i ∈ s, κ i = μ * s.card) :
    (∑ i ∈ A, κ i) / (∑ i ∈ s, κ i) = (1 / μ) * ((A.card : ℝ) / s.card) := by
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs
  rw [Finset.sum_congr rfl hone, htot]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  field_simp

/-- The threshold: the factor `1/μ` is below `6/5` exactly when `μ > 5/6`. -/
theorem inv_lt_six_fifths_iff {μ : ℝ} (hμ : 0 < μ) : 1 / μ < 6 / 5 ↔ 5 / 6 < μ := by
  rw [div_lt_iff₀ hμ]
  constructor <;> intro h <;> linarith

end KappaShareFactor
