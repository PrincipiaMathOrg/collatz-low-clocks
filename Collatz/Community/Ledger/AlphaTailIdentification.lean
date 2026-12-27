import Mathlib
import Collatz.Community.Ledger.AlphaDobrushinIdentification
import Collatz.Community.Ledger.DobrushinPairingTail

/-! AlphaTailIdentification (lean-g prep, DO-NOT-SUBMIT until a
delegate is taken properly and the lane's queued check clears).
Shifted alpha errors: alphaSeq R linf f (k+K) - pi.f is summable
in k, with tsum of absolute values at most
rho^K * M * L1(linf-pi) / (card * delta), rho = 1 - card*delta.
Built on landed alpha_sub_pi_abs_le (AlphaDobrushinIdentification,
external alphaSeq R linf f signature) by geometric comparison;
no vecPow identification across namespaces is assumed.
Abstract-conditional only; concrete R/pi/linf, primitivity,
persistence, gamma, StepOnS NOT established.
Consumer: thinking-g 053a closed-class screen. -/

namespace AlphaTailIdentification

open Finset AlphaDobrushinIdentification DobrushinContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem abs_alpha_shift_le [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M : ℝ)
    (hδ : 0 ≤ δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (K k : ℕ) :
    |alphaSeq R linf f (k + K) - ∑ i, pi i * f i|
      ≤ ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M
          * ∑ i, |(linf - pi) i|)
        * (1 - (Fintype.card ι : ℝ) * δ) ^ k := by
  have h := alpha_sub_pi_abs_le R hRrow hentry hδ hstat hsum hf (k + K)
  refine le_trans h (le_of_eq ?_)
  rw [pow_add]
  ring

theorem summable_alpha_shift [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (K : ℕ) :
    Summable (fun k =>
      alphaSeq R linf f (k + K) - ∑ i, pi i * f i) := by
  have hcard : (Fintype.card ι : ℝ) * δ ≤ 1 :=
    card_mul_delta_le_one hRrow hentry
  have hrho0 : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by linarith
  have hrho1 : 1 - (Fintype.card ι : ℝ) * δ < 1 := by linarith
  refine Summable.of_norm_bounded
    (g := fun k => ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M
        * ∑ i, |(linf - pi) i|)
      * (1 - (Fintype.card ι : ℝ) * δ) ^ k) ?_ ?_
  · exact Summable.mul_left _
      (summable_geometric_of_lt_one hrho0 hrho1)
  · intro k
    rw [Real.norm_eq_abs]
    exact abs_alpha_shift_le R linf pi f δ M hδ hRrow hentry
      hstat hsum hf K k

theorem tsum_abs_alpha_shift_le [Nonempty ι]
    (R : ι → ι → ℝ) (linf pi f : ι → ℝ) (δ M : ℝ)
    (hδ : 0 ≤ δ) (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hstat : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i)
    (hf : ∀ j, |f j| ≤ M) (K : ℕ) :
    ∑' k, |alphaSeq R linf f (k + K) - ∑ i, pi i * f i|
      ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ K
        * (M * (∑ i, |(linf - pi) i|)
          / ((Fintype.card ι : ℝ) * δ)) := by
  have hcard : (Fintype.card ι : ℝ) * δ ≤ 1 :=
    card_mul_delta_le_one hRrow hentry
  have hrho0 : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by linarith
  have hrho1 : 1 - (Fintype.card ι : ℝ) * δ < 1 := by linarith
  have hbound : ∀ k,
      |alphaSeq R linf f (k + K) - ∑ i, pi i * f i|
        ≤ ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M
            * ∑ i, |(linf - pi) i|)
          * (1 - (Fintype.card ι : ℝ) * δ) ^ k :=
    fun k => abs_alpha_shift_le R linf pi f δ M hδ hRrow hentry
      hstat hsum hf K k
  have hsumm : Summable (fun k =>
      ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M
          * ∑ i, |(linf - pi) i|)
        * (1 - (Fintype.card ι : ℝ) * δ) ^ k) :=
    Summable.mul_left _
      (summable_geometric_of_lt_one hrho0 hrho1)
  have hsumm_abs : Summable (fun k =>
      |alphaSeq R linf f (k + K) - ∑ i, pi i * f i|) :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) hbound hsumm
  calc ∑' k, |alphaSeq R linf f (k + K) - ∑ i, pi i * f i|
      ≤ ∑' k, ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M
            * ∑ i, |(linf - pi) i|)
          * (1 - (Fintype.card ι : ℝ) * δ) ^ k :=
        Summable.tsum_le_tsum hbound hsumm_abs hsumm
    _ = (1 - (Fintype.card ι : ℝ) * δ) ^ K
          * (M * (∑ i, |(linf - pi) i|)
            / ((Fintype.card ι : ℝ) * δ)) := by
        rw [tsum_mul_left,
          tsum_geometric_of_lt_one hrho0 hrho1]
        have h1 : (1 : ℝ) - (1 - (Fintype.card ι : ℝ) * δ)
            = (Fintype.card ι : ℝ) * δ := by ring
        rw [h1]
        ring

end AlphaTailIdentification
