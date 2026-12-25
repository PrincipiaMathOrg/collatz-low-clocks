import Mathlib
import Collatz.Community.Ledger.AlphaTailIdentification

/-! AlphaConvergence (lean-g prep, DO-NOT-SUBMIT until a delegate
is taken properly and the lane's queued check clears).
alphaSeq R linf f k tends to sum pi*f, and finite shifted
partial sums of absolute errors are bounded by the landed
rho^K tsum bound. Built only on landed AlphaTailIdentification
theorems. Abstract-conditional only; concrete R/pi/linf,
primitivity, persistence, gamma, StepOnS NOT established.
Consumer: thinking-g 053a closed-class screen. -/

namespace AlphaConvergence

open Finset AlphaDobrushinIdentification AlphaTailIdentification DobrushinContraction
open Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tendsto_alphaSeq [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) :
    Tendsto (fun k => alphaSeq R linf f k) atTop
      (nhds (∑ i, pi i * f i)) := by
  have hcard : (Fintype.card ι : ℝ) * δ ≤ 1 :=
    card_mul_delta_le_one hRrow hentry
  have hrho0 : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by linarith
  have hrho1 : 1 - (Fintype.card ι : ℝ) * δ < 1 := by linarith
  have hbound : ∀ k,
      ‖alphaSeq R linf f k - ∑ i, pi i * f i‖
        ≤ (M * ∑ i, |(linf - pi) i|)
          * (1 - (Fintype.card ι : ℝ) * δ) ^ k := by
    intro k
    rw [Real.norm_eq_abs]
    have h := abs_alpha_shift_le R linf pi f δ M hδ hRrow hentry
      hstat hsum hf 0 k
    simpa using h
  have hgeo : Tendsto
      (fun k => (M * ∑ i, |(linf - pi) i|)
        * (1 - (Fintype.card ι : ℝ) * δ) ^ k)
      atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hrho0 hrho1
    simpa using h.const_mul (M * ∑ i, |(linf - pi) i|)
  have h0 : Tendsto
      (fun k => alphaSeq R linf f k - ∑ i, pi i * f i)
      atTop (nhds 0) :=
    squeeze_zero_norm hbound hgeo
  have h1 := h0.add_const (∑ i, pi i * f i)
  simpa using h1

theorem sum_range_abs_alpha_shift_le [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (K N : ℕ) :
    ∑ k ∈ Finset.range N,
        |alphaSeq R linf f (k + K) - ∑ i, pi i * f i|
      ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ K
        * (M * (∑ i, |(linf - pi) i|)
          / ((Fintype.card ι : ℝ) * δ)) := by
  have hsumm_abs : Summable (fun k =>
      |alphaSeq R linf f (k + K) - ∑ i, pi i * f i|) :=
    (summable_alpha_shift R linf pi f δ M hδ hδpos hRrow hentry
      hstat hsum hf K).abs
  refine le_trans ?_
    (tsum_abs_alpha_shift_le R linf pi f δ M hδ hδpos hRrow
      hentry hstat hsum hf K)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    hsumm_abs.hasSum.tendsto_sum_nat ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hm) (fun k _ _ => abs_nonneg _)

theorem eventually_abs_alpha_lt [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      |alphaSeq R linf f k - ∑ i, pi i * f i| < ε := by
  have h := tendsto_alphaSeq R linf pi f δ M hδ hδpos hRrow
    hentry hstat hsum hf
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h ε hε
  filter_upwards [eventually_ge_atTop N] with k hk
  have := hN k hk
  rwa [Real.dist_eq] at this

end AlphaConvergence
