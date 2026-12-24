import Mathlib
import Collatz.Community.Ledger.AlphaDiscountedTailTendsto

/-! AlphaDiscountedUniformBound.
Uniform-in-r normalized bound and r-free tail bound.
Abstract-conditional only. Consumer thinking-g 053a. -/

namespace AlphaDiscountedUniformBound

open Finset AlphaDobrushinIdentification AlphaTailIdentification
  AlphaDiscountedBound AlphaDiscountedTsumBound
  AlphaDiscountedTailBound DobrushinContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem abs_normalized_tsum_discounted_shift_le_uniform [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M r : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (K : ℕ) :
    |(1 - r) * ∑' k, r ^ k
        * (alphaSeq R linf f (k + K) - ∑ i, pi i * f i)|
      ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ K * M
          * (∑ i, |(linf - pi) i|) := by
  have hcard : (Fintype.card ι : ℝ) * δ ≤ 1 :=
    card_mul_delta_le_one hRrow hentry
  have hrho0 : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by linarith
  have hrho1 : 1 - (Fintype.card ι : ℝ) * δ < 1 := by linarith
  obtain ⟨j0⟩ := ‹Nonempty ι›
  have hM : 0 ≤ M := le_trans (abs_nonneg (f j0)) (hf j0)
  have hL1 : 0 ≤ ∑ i, |(linf - pi) i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hC : 0 ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ K * M
      * (∑ i, |(linf - pi) i|) :=
    mul_nonneg (mul_nonneg (pow_nonneg hrho0 K) hM) hL1
  have hden : 0 < 1 - r * (1 - (Fintype.card ι : ℝ) * δ) := by
    have h1 : r * (1 - (Fintype.card ι : ℝ) * δ)
        ≤ 1 * (1 - (Fintype.card ι : ℝ) * δ) :=
      mul_le_mul_of_nonneg_right hr1 hrho0
    linarith
  have hfactor : (1 - r) / (1 - r * (1 - (Fintype.card ι : ℝ) * δ)) ≤ 1 := by
    rw [div_le_one hden]
    have h1 : r * (1 - (Fintype.card ι : ℝ) * δ) ≤ r := by
      have h2 := mul_le_mul_of_nonneg_left
        (le_of_lt hrho1) hr0
      simpa using h2
    linarith
  refine le_trans
    (abs_normalized_tsum_discounted_shift_le R linf pi f δ M r
      hδ hδpos hRrow hentry hstat hsum hf hr0 hr1 K) ?_
  have heq : (1 - r) * ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M
        * (∑ i, |(linf - pi) i|)
        / (1 - r * (1 - (Fintype.card ι : ℝ) * δ)))
      = ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M
          * (∑ i, |(linf - pi) i|))
        * ((1 - r) / (1 - r * (1 - (Fintype.card ι : ℝ) * δ))) := by
    ring
  rw [heq]
  exact mul_le_of_le_one_right hC hfactor

end AlphaDiscountedUniformBound
