import Mathlib
import Collatz.Community.Ledger.AlphaDiscountedTsumBound

/-! AlphaDiscountedTailBound prep DO-NOT-SUBMIT until
AlphaDiscountedTsumBound lands and delegate taken properly.
Tail and normalized infinite discounted alphaSeq error bounds.
Abstract-conditional only. Consumer thinking-g 053a. -/

namespace AlphaDiscountedTailBound

open Finset AlphaDobrushinIdentification AlphaTailIdentification
  AlphaDiscountedBound AlphaDiscountedTsumBound DobrushinContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem abs_tsum_discounted_tail_le [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M r : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (K N : ℕ) :
    |∑' k, r ^ (k + N)
        * (alphaSeq R linf f (k + N + K) - ∑ i, pi i * f i)|
      ≤ r ^ N * ((1 - (Fintype.card ι : ℝ) * δ) ^ (N + K) * M
          * (∑ i, |(linf - pi) i|)
          / (1 - r * (1 - (Fintype.card ι : ℝ) * δ))) := by
  have hfactor : (∑' k, r ^ (k + N)
        * (alphaSeq R linf f (k + N + K) - ∑ i, pi i * f i))
      = r ^ N * ∑' k, r ^ k
        * (alphaSeq R linf f (k + (N + K)) - ∑ i, pi i * f i) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [pow_add]
    have hidx : k + N + K = k + (N + K) := by ring
    rw [hidx]
    ring
  rw [hfactor, abs_mul, abs_pow, abs_of_nonneg hr0]
  exact mul_le_mul_of_nonneg_left
    (abs_tsum_discounted_shift_le R linf pi f δ M r hδ hδpos
      hRrow hentry hstat hsum hf hr0 hr1 (N + K))
    (pow_nonneg hr0 N)

theorem abs_normalized_tsum_discounted_shift_le [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M r : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (K : ℕ) :
    |(1 - r) * ∑' k, r ^ k
        * (alphaSeq R linf f (k + K) - ∑ i, pi i * f i)|
      ≤ (1 - r) * ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M
          * (∑ i, |(linf - pi) i|)
          / (1 - r * (1 - (Fintype.card ι : ℝ) * δ))) := by
  rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - r)]
  exact mul_le_mul_of_nonneg_left
    (abs_tsum_discounted_shift_le R linf pi f δ M r hδ hδpos
      hRrow hentry hstat hsum hf hr0 hr1 K)
    (by linarith)

end AlphaDiscountedTailBound
