import Mathlib
import Collatz.Community.Ledger.AlphaCesaroBound

/-! AlphaCesaroTendsto (lean-g prep, DO-NOT-SUBMIT until a
delegate is taken properly, AlphaCesaroBound lands, and the
lane's queued check clears). Cesaro averages of alphaSeq
tend to sum pi*f, via the landed 1/N Cesaro bound.
Abstract-conditional only; concrete R/pi/linf, primitivity,
persistence, gamma, StepOnS NOT established.
Consumer: thinking-g 053a closed-class screen. -/

namespace AlphaCesaroTendsto

open Finset AlphaDobrushinIdentification AlphaTailIdentification
open AlphaConvergence AlphaCesaroBound DobrushinContraction
open Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tendsto_cesaro_alphaSeq [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) :
    Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.range N, alphaSeq R linf f k) / N)
      atTop (nhds (∑ i, pi i * f i)) := by
  set C : ℝ := M * (∑ i, |(linf - pi) i|)
    / ((Fintype.card ι : ℝ) * δ) with hC
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(∑ k ∈ Finset.range N, alphaSeq R linf f k) / N
          - ∑ i, pi i * f i‖ ≤ C / N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN'
    have hcardne : (Fintype.card ι : ℝ) * δ ≠ 0 := ne_of_gt hδpos
    rw [Real.norm_eq_abs]
    refine le_trans (abs_cesaro_sub_le R linf pi f δ M hδ hδpos
      hRrow hentry hstat hsum hf N hN) (le_of_eq ?_)
    rw [hC]
    field_simp [hNne, hcardne] <;> ring
  have hgeo : Tendsto (fun N : ℕ => C / N) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  have h0 : Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.range N, alphaSeq R linf f k) / N
          - ∑ i, pi i * f i) atTop (nhds 0) :=
    squeeze_zero_norm' hbound hgeo
  have h1 := h0.add_const (∑ i, pi i * f i)
  simpa using h1

theorem tendsto_cesaro_shift_alphaSeq [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (K : ℕ) :
    Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.range N, alphaSeq R linf f (k + K)) / N)
      atTop (nhds (∑ i, pi i * f i)) := by
  set C : ℝ := (1 - (Fintype.card ι : ℝ) * δ) ^ K
    * (M * (∑ i, |(linf - pi) i|)
      / ((Fintype.card ι : ℝ) * δ)) with hC
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(∑ k ∈ Finset.range N, alphaSeq R linf f (k + K)) / N
          - ∑ i, pi i * f i‖ ≤ C / N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN'
    have hcardne : (Fintype.card ι : ℝ) * δ ≠ 0 := ne_of_gt hδpos
    rw [Real.norm_eq_abs]
    refine le_trans (abs_cesaro_shift_sub_le R linf pi f δ M hδ hδpos
      hRrow hentry hstat hsum hf K N hN) (le_of_eq ?_)
    rw [hC]
    field_simp [hNne, hcardne] <;> ring
  have hgeo : Tendsto (fun N : ℕ => C / N) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  have h0 : Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.range N, alphaSeq R linf f (k + K)) / N
          - ∑ i, pi i * f i) atTop (nhds 0) :=
    squeeze_zero_norm' hbound hgeo
  have h1 := h0.add_const (∑ i, pi i * f i)
  simpa using h1

end AlphaCesaroTendsto
