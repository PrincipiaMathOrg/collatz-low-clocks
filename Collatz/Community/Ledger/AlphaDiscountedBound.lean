import Mathlib
import Collatz.Community.Ledger.AlphaTailIdentification

/-! AlphaDiscountedBound: finite discounted sums of shifted
alphaSeq errors, and the normalized (1-r) form, bounded by
rho^K * M * L1(linf-pi) / (1 - r*rho), rho = 1 - card*delta,
for 0 <= r <= 1. Abstract-conditional only; concrete R/pi/linf,
primitivity, persistence, gamma, StepOnS NOT established.
Consumer: thinking-g 053a closed-class screen. -/

namespace AlphaDiscountedBound

open Finset AlphaDobrushinIdentification AlphaTailIdentification
  DobrushinContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem abs_discounted_shift_le [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M r : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (K N : ℕ) :
    |∑ k ∈ Finset.range N,
        r ^ k * (alphaSeq R linf f (k + K) - ∑ i, pi i * f i)|
      ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ K * M
          * (∑ i, |(linf - pi) i|)
          / (1 - r * (1 - (Fintype.card ι : ℝ) * δ)) := by
  have hcard : (Fintype.card ι : ℝ) * δ ≤ 1 :=
    card_mul_delta_le_one hRrow hentry
  have hrho0 : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by linarith
  have hrho1 : 1 - (Fintype.card ι : ℝ) * δ < 1 := by linarith
  set C := (1 - (Fintype.card ι : ℝ) * δ) ^ K * M
    * (∑ i, |(linf - pi) i|) with hC
  have hM : 0 ≤ M := le_trans (abs_nonneg _)
    (hf (Classical.arbitrary ι))
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact mul_nonneg (mul_nonneg (pow_nonneg hrho0 K) hM)
      (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hq0 : 0 ≤ r * (1 - (Fintype.card ι : ℝ) * δ) :=
    mul_nonneg hr0 hrho0
  have hq1 : r * (1 - (Fintype.card ι : ℝ) * δ) < 1 := by
    have h1 : r * (1 - (Fintype.card ι : ℝ) * δ)
        ≤ 1 * (1 - (Fintype.card ι : ℝ) * δ) :=
      mul_le_mul_of_nonneg_right hr1 hrho0
    linarith
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ k ∈ Finset.range N,
      |r ^ k * (alphaSeq R linf f (k + K) - ∑ i, pi i * f i)|
        ≤ C * (r * (1 - (Fintype.card ι : ℝ) * δ)) ^ k := by
    intro k _
    rw [abs_mul, abs_pow, abs_of_nonneg hr0]
    have h := abs_alpha_shift_le R linf pi f δ M hδ hRrow
      hentry hstat hsum hf K k
    refine le_trans (mul_le_mul_of_nonneg_left h
      (pow_nonneg hr0 k)) (le_of_eq ?_)
    rw [hC, mul_pow]
    ring
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  have hgeom : ∑ k ∈ Finset.range N,
        (r * (1 - (Fintype.card ι : ℝ) * δ)) ^ k
      ≤ 1 / (1 - r * (1 - (Fintype.card ι : ℝ) * δ)) := by
    have hden : (0:ℝ) < 1 - r * (1 - (Fintype.card ι : ℝ) * δ) := by
      linarith
    rw [le_div_iff₀ hden]
    have hmul := geom_sum_mul (r * (1 - (Fintype.card ι : ℝ) * δ)) N
    have hpow := pow_nonneg hq0 N
    nlinarith [hmul, hpow]
  refine le_trans (mul_le_mul_of_nonneg_left hgeom hC0)
    (le_of_eq ?_)
  rw [hC]
  ring

theorem abs_normalized_discounted_shift_le [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M r : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (K N : ℕ) :
    |(1 - r) * ∑ k ∈ Finset.range N,
        r ^ k * (alphaSeq R linf f (k + K) - ∑ i, pi i * f i)|
      ≤ (1 - r) * ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M
          * (∑ i, |(linf - pi) i|)
          / (1 - r * (1 - (Fintype.card ι : ℝ) * δ))) := by
  rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - r)]
  exact mul_le_mul_of_nonneg_left
    (abs_discounted_shift_le R linf pi f δ M r hδ hδpos hRrow
      hentry hstat hsum hf hr0 hr1 K N)
    (by linarith)

end AlphaDiscountedBound
