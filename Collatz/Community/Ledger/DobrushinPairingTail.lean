import Mathlib
import Collatz.Community.Ledger.DobrushinAlphaSummable
import Collatz.Community.Ledger.DobrushinIteration

/-! [lean-g] DobrushinPairingTail (thinking-g). Tail form: shifted pairings summable, tsum of absolute
shifted pairings at most rho^K * M * L1 / (card*delta).
Abstract only; concrete R/pi/persistence/gamma/StepOnS NOT
established. Consumer: thinking-g 053a closed-class screen. -/

namespace DobrushinPairingTail

open Finset DobrushinContraction DobrushinIteration DobrushinAlphaSummable

variable {ι : Type*} [Fintype ι]

theorem abs_pairing_shift_le [Nonempty ι]
    (R : ι → ι → ℝ) (v f : ι → ℝ) (δ M : ℝ) (hδ : 0 ≤ δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hv : ∑ i, v i = 0) (hf : ∀ j, |f j| ≤ M) (K k : ℕ) :
    |∑ j, vecPow R (k + K) v j * f j|
      ≤ ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M * ∑ i, |v i|)
        * (1 - (Fintype.card ι : ℝ) * δ) ^ k := by
  have h := abs_pairing_le R v f δ M hδ hRrow hentry hv hf (k + K)
  refine le_trans h (le_of_eq ?_)
  rw [pow_add]
  ring

theorem summable_pairing_shift [Nonempty ι]
    (R : ι → ι → ℝ) (v f : ι → ℝ) (δ M : ℝ) (hδ : 0 ≤ δ)
    (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hv : ∑ i, v i = 0) (hf : ∀ j, |f j| ≤ M) (K : ℕ) :
    Summable (fun k => ∑ j, vecPow R (k + K) v j * f j) :=
  (summable_nat_add_iff K).mpr
    (summable_pairing R v f δ M hδ hδpos hRrow hentry hv hf)

theorem tsum_abs_pairing_shift_le [Nonempty ι]
    (R : ι → ι → ℝ) (v f : ι → ℝ) (δ M : ℝ) (hδ : 0 ≤ δ)
    (hδpos : 0 < (Fintype.card ι : ℝ) * δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hv : ∑ i, v i = 0) (hf : ∀ j, |f j| ≤ M) (K : ℕ) :
    ∑' k, |∑ j, vecPow R (k + K) v j * f j|
      ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ K
        * (M * (∑ i, |v i|) / ((Fintype.card ι : ℝ) * δ)) := by
  have hcard : (Fintype.card ι : ℝ) * δ ≤ 1 :=
    card_mul_delta_le_one hRrow hentry
  have hrho0 : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by linarith
  have hrho1 : 1 - (Fintype.card ι : ℝ) * δ < 1 := by linarith
  have hbound : ∀ k, |∑ j, vecPow R (k + K) v j * f j|
        ≤ ((1 - (Fintype.card ι : ℝ) * δ) ^ K
            * M * ∑ i, |v i|)
          * (1 - (Fintype.card ι : ℝ) * δ) ^ k :=
    fun k => abs_pairing_shift_le R v f δ M hδ hRrow hentry hv hf K k
  have hsumm : Summable (fun k =>
      ((1 - (Fintype.card ι : ℝ) * δ) ^ K * M * ∑ i, |v i|)
        * (1 - (Fintype.card ι : ℝ) * δ) ^ k) :=
    Summable.mul_left _
      (summable_geometric_of_lt_one hrho0 hrho1)
  have hsumm_abs : Summable
      (fun k => |∑ j, vecPow R (k + K) v j * f j|) :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) hbound hsumm
  calc ∑' k, |∑ j, vecPow R (k + K) v j * f j|
      ≤ ∑' k, ((1 - (Fintype.card ι : ℝ) * δ) ^ K
            * M * ∑ i, |v i|)
          * (1 - (Fintype.card ι : ℝ) * δ) ^ k :=
        Summable.tsum_le_tsum hbound hsumm_abs hsumm
    _ = (1 - (Fintype.card ι : ℝ) * δ) ^ K
          * (M * (∑ i, |v i|) / ((Fintype.card ι : ℝ) * δ)) := by
        rw [tsum_mul_left,
          tsum_geometric_of_lt_one hrho0 hrho1]
        have h1 : (1 : ℝ) - (1 - (Fintype.card ι : ℝ) * δ)
            = (Fintype.card ι : ℝ) * δ := by ring
        rw [h1]
        ring

end DobrushinPairingTail
