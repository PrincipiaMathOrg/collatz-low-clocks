import Mathlib
import Collatz.Community.Ledger.DobrushinContraction

/-! [lean-g] DobrushinIteration (thinking-g). Iterated zero-sum L1
contraction: L1(v R^k) <= (1-card*delta)^k L1(v). Abstract only;
concrete R/pi, persistence, gamma, StepOnS NOT established.
Consumer: thinking-g 053a closed-class screen. -/

namespace DobrushinIteration

open Finset DobrushinContraction

variable {ι : Type*} [Fintype ι]

/-- Row-vector iterate v, vR, vR^2, ... -/
def vecPow (R : ι → ι → ℝ) : ℕ → (ι → ℝ) → (ι → ℝ)
  | 0, v => v
  | k + 1, v => fun j => ∑ i, vecPow R k v i * R i j

theorem vecPow_zero_sum (R : ι → ι → ℝ) (v : ι → ℝ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hv : ∑ i, v i = 0) (k : ℕ) :
    ∑ j, vecPow R k v j = 0 := by
  induction k with
  | zero => exact hv
  | succ k ih =>
      have h : ∑ j, vecPow R (k + 1) v j
          = ∑ i, vecPow R k v i := by
        simp only [vecPow]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, hRrow i, mul_one]
      rw [h, ih]

theorem l1_vecPow_le [Nonempty ι] (R : ι → ι → ℝ) (v : ι → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hRrow : ∀ i, ∑ j, R i j = 1) (hentry : ∀ i j, δ ≤ R i j)
    (hv : ∑ i, v i = 0) (k : ℕ) :
    ∑ j, |vecPow R k v j|
      ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ k * ∑ i, |v i| := by
  have hrho : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by
    have h := card_mul_delta_le_one hRrow hentry
    linarith
  induction k with
  | zero => simp [vecPow]
  | succ k ih =>
      have hstep : ∑ j, |vecPow R (k + 1) v j|
          ≤ (1 - (Fintype.card ι : ℝ) * δ)
            * ∑ i, |vecPow R k v i| :=
        by
          have h := l1_contraction hRrow hentry
            (vecPow_zero_sum R v hRrow hv k)
          simpa only [vecPow] using h
      calc ∑ j, |vecPow R (k + 1) v j|
          ≤ (1 - (Fintype.card ι : ℝ) * δ)
              * ∑ i, |vecPow R k v i| := hstep
        _ ≤ (1 - (Fintype.card ι : ℝ) * δ)
              * ((1 - (Fintype.card ι : ℝ) * δ) ^ k
                * ∑ i, |v i|) :=
            mul_le_mul_of_nonneg_left ih hrho
        _ = (1 - (Fintype.card ι : ℝ) * δ) ^ (k + 1)
              * ∑ i, |v i| := by ring

end DobrushinIteration
