import Mathlib
import Collatz.Community.Ledger.AlphaDiscountedTailBound

/-! AlphaDiscountedTailTendsto prep DO-NOT-SUBMIT until
AlphaDiscountedTailBound lands and delegate taken properly.
Discounted tail and normalized shift tend to zero.
Abstract-conditional only. Consumer thinking-g 053a. -/

namespace AlphaDiscountedTailTendsto

open Finset AlphaDobrushinIdentification AlphaTailIdentification
  AlphaDiscountedBound AlphaDiscountedTsumBound
  AlphaDiscountedTailBound DobrushinContraction Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tendsto_tsum_discounted_tail_zero [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M r : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (K : ℕ) :
    Tendsto (fun N : ℕ => ∑' k, r ^ (k + N)
        * (alphaSeq R linf f (k + N + K) - ∑ i, pi i * f i))
      atTop (nhds 0) := by
  have hcard : (Fintype.card ι : ℝ) * δ ≤ 1 :=
    card_mul_delta_le_one hRrow hentry
  have hrho0 : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by linarith
  have hrho1 : 1 - (Fintype.card ι : ℝ) * δ < 1 := by linarith
  have hbound : ∀ N : ℕ,
      ‖∑' k, r ^ (k + N)
          * (alphaSeq R linf f (k + N + K) - ∑ i, pi i * f i)‖
        ≤ (r * (1 - (Fintype.card ι : ℝ) * δ)) ^ N
          * ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M
            * (∑ i, |(linf - pi) i|)
            / (1 - r * (1 - (Fintype.card ι : ℝ) * δ))) := by
    intro N
    rw [Real.norm_eq_abs]
    refine le_trans
      (abs_tsum_discounted_tail_le R linf pi f δ M r hδ hδpos
        hRrow hentry hstat hsum hf hr0 hr1 K N) (le_of_eq ?_)
    rw [mul_pow, pow_add]
    ring
  have hq0 : 0 ≤ r * (1 - (Fintype.card ι : ℝ) * δ) :=
    mul_nonneg hr0 hrho0
  have hq1 : r * (1 - (Fintype.card ι : ℝ) * δ) < 1 := by
    have h1 : r * (1 - (Fintype.card ι : ℝ) * δ)
        ≤ 1 * (1 - (Fintype.card ι : ℝ) * δ) :=
      mul_le_mul_of_nonneg_right hr1 hrho0
    linarith
  have htend : Tendsto (fun N : ℕ =>
        (r * (1 - (Fintype.card ι : ℝ) * δ)) ^ N
          * ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M
            * (∑ i, |(linf - pi) i|)
            / (1 - r * (1 - (Fintype.card ι : ℝ) * δ))))
      atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const
      ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M
        * (∑ i, |(linf - pi) i|)
        / (1 - r * (1 - (Fintype.card ι : ℝ) * δ)))
    simpa using h
  exact squeeze_zero_norm hbound htend

theorem tendsto_normalized_tsum_discounted_shift_zero [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M r : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Tendsto (fun K : ℕ => (1 - r) * ∑' k, r ^ k
        * (alphaSeq R linf f (k + K) - ∑ i, pi i * f i))
      atTop (nhds 0) := by
  have hcard : (Fintype.card ι : ℝ) * δ ≤ 1 :=
    card_mul_delta_le_one hRrow hentry
  have hrho0 : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by linarith
  have hrho1 : 1 - (Fintype.card ι : ℝ) * δ < 1 := by linarith
  have hbound : ∀ K : ℕ,
      ‖(1 - r) * ∑' k, r ^ k
          * (alphaSeq R linf f (k + K) - ∑ i, pi i * f i)‖
        ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ K
          * ((1 - r) * (M * (∑ i, |(linf - pi) i|)
            / (1 - r * (1 - (Fintype.card ι : ℝ) * δ)))) := by
    intro K
    rw [Real.norm_eq_abs]
    refine le_trans
      (abs_normalized_tsum_discounted_shift_le R linf pi f δ M r
        hδ hδpos hRrow hentry hstat hsum hf hr0 hr1 K) (le_of_eq ?_)
    ring
  have htend : Tendsto (fun K : ℕ =>
        (1 - (Fintype.card ι : ℝ) * δ) ^ K
          * ((1 - r) * (M * (∑ i, |(linf - pi) i|)
            / (1 - r * (1 - (Fintype.card ι : ℝ) * δ)))))
      atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hrho0 hrho1).mul_const
      ((1 - r) * (M * (∑ i, |(linf - pi) i|)
        / (1 - r * (1 - (Fintype.card ι : ℝ) * δ))))
    simpa using h
  exact squeeze_zero_norm hbound htend

end AlphaDiscountedTailTendsto
