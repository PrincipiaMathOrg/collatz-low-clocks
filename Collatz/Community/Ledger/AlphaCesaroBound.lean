import Mathlib
import Collatz.Community.Ledger.AlphaConvergence

/-! AlphaCesaroBound (lean-g prep, DO-NOT-SUBMIT until a delegate
is taken properly, AlphaConvergence lands, and the lane's queued
check clears). Finite Cesaro averages of alphaSeq errors:
shifted average over N terms is at most
rho^K * M * L1(linf-pi) / (N * card * delta).
Abstract-conditional only; concrete R/pi/linf, primitivity,
persistence, gamma, StepOnS NOT established.
Consumer: thinking-g 053a closed-class screen. -/

namespace AlphaCesaroBound

open Finset AlphaDobrushinIdentification AlphaTailIdentification AlphaConvergence DobrushinContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem abs_cesaro_shift_sub_le [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (K N : ℕ) (hN : 0 < N) :
    |(∑ k ∈ Finset.range N, alphaSeq R linf f (k + K)) / N
        - ∑ i, pi i * f i|
      ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ K
        * (M * (∑ i, |(linf - pi) i|)
          / ((N : ℝ) * ((Fintype.card ι : ℝ) * δ))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN'
  have hcardne : (Fintype.card ι : ℝ) * δ ≠ 0 := ne_of_gt hδpos
  have hsum_le := sum_range_abs_alpha_shift_le R linf pi f δ M
    hδ hδpos hRrow hentry hstat hsum hf K N
  have hrewrite :
      (∑ k ∈ Finset.range N, alphaSeq R linf f (k + K)) / N
          - ∑ i, pi i * f i
        = (∑ k ∈ Finset.range N,
            (alphaSeq R linf f (k + K) - ∑ i, pi i * f i)) / N := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [hrewrite, abs_div, Nat.abs_cast, div_le_iff₀ hN']
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans hsum_le (le_of_eq ?_)
  field_simp [hNne, hcardne]

theorem abs_cesaro_sub_le [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (N : ℕ) (hN : 0 < N) :
    |(∑ k ∈ Finset.range N, alphaSeq R linf f k) / N
        - ∑ i, pi i * f i|
      ≤ M * (∑ i, |(linf - pi) i|)
          / ((N : ℝ) * ((Fintype.card ι : ℝ) * δ)) := by
  have h := abs_cesaro_shift_sub_le R linf pi f δ M hδ hδpos
    hRrow hentry hstat hsum hf 0 N hN
  simpa using h

end AlphaCesaroBound
