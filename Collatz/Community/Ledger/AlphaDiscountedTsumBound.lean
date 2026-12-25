import Mathlib
import Collatz.Community.Ledger.AlphaDiscountedBound

/-! AlphaDiscountedTsumBound prep DO-NOT-SUBMIT until
AlphaDiscountedBound lands and delegate taken properly.
Infinite discounted alphaSeq error tsum bound.
Abstract-conditional only. Consumer thinking-g 053a. -/

namespace AlphaDiscountedTsumBound

open Finset AlphaDobrushinIdentification AlphaTailIdentification
  AlphaDiscountedBound DobrushinContraction Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem summable_discounted_shift [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M r : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (K : ℕ) :
    Summable (fun k =>
      r ^ k * (alphaSeq R linf f (k + K) - ∑ i, pi i * f i)) := by
  have hcard : (Fintype.card ι : ℝ) * δ ≤ 1 :=
    card_mul_delta_le_one hRrow hentry
  have hrho0 : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by linarith
  have hrho1 : 1 - (Fintype.card ι : ℝ) * δ < 1 := by linarith
  have hq0 : 0 ≤ r * (1 - (Fintype.card ι : ℝ) * δ) :=
    mul_nonneg hr0 hrho0
  have hq1 : r * (1 - (Fintype.card ι : ℝ) * δ) < 1 := by
    have h1 : r * (1 - (Fintype.card ι : ℝ) * δ)
        ≤ 1 * (1 - (Fintype.card ι : ℝ) * δ) :=
      mul_le_mul_of_nonneg_right hr1 hrho0
    linarith
  refine Summable.of_norm_bounded
    (g := fun k => ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M
        * (∑ i, |(linf - pi) i|))
      * (r * (1 - (Fintype.card ι : ℝ) * δ)) ^ k) ?_ ?_
  · exact Summable.mul_left _
      (summable_geometric_of_lt_one hq0 hq1)
  · intro k
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0]
    have h := abs_alpha_shift_le R linf pi f δ M hδ hRrow
      hentry hstat hsum hf K k
    refine le_trans (mul_le_mul_of_nonneg_left h
      (pow_nonneg hr0 k)) (le_of_eq ?_)
    rw [mul_pow]
    ring

theorem abs_tsum_discounted_shift_le [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M r : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (K : ℕ) :
    |∑' k, r ^ k
        * (alphaSeq R linf f (k + K) - ∑ i, pi i * f i)|
      ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ K * M
          * (∑ i, |(linf - pi) i|)
          / (1 - r * (1 - (Fintype.card ι : ℝ) * δ)) := by
  have hsumm := summable_discounted_shift R linf pi f δ M r
    hδ hδpos hRrow hentry hstat hsum hf hr0 hr1 K
  have htend : Tendsto (fun N : ℕ =>
        |∑ k ∈ Finset.range N,
          r ^ k * (alphaSeq R linf f (k + K)
            - ∑ i, pi i * f i)|) atTop
      (nhds |∑' k, r ^ k
        * (alphaSeq R linf f (k + K) - ∑ i, pi i * f i)|) :=
    (hsumm.hasSum.tendsto_sum_nat).abs
  refine le_of_tendsto_of_tendsto htend tendsto_const_nhds ?_
  filter_upwards with N
  exact abs_discounted_shift_le R linf pi f δ M r hδ hδpos
    hRrow hentry hstat hsum hf hr0 hr1 K N

end AlphaDiscountedTsumBound
