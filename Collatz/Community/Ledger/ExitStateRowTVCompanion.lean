import Mathlib
import Collatz.Community.Ledger.ExitStateRowTV

/-! Exit-state / row-TV companion (lean-c): eps form of the
telescoping bound and exit-value band, for the signed-floor to
uniform-gamma consumer. Abstract, explicit hypotheses only.
Persistence is NOT established. -/

namespace CollatzConjecture.ExitStateRowTVCompanion

open Finset
open CollatzConjecture.LawWeightedFOsc
open CollatzConjecture.ExitStateRowTV

variable {n : ℕ} [Nonempty (Fin n)]

theorem leak_le_one_sub_rowSum {P : Fin n → Fin n → ℝ}
    (hP : Substochastic P) (i : Fin n) :
    leak P i ≤ 1 - rowSum P i := by
  by_cases hr : rowSum P i = 0
  · simp [leak, hr]
  · have hrpos : 0 < rowSum P i :=
      lt_of_le_of_ne (rowSum_nonneg hP i) (Ne.symm hr)
    unfold leak
    rw [if_neg hr]
    have h1 : 1 - P i i / rowSum P i ≤ 1 := by
      have : 0 ≤ P i i / rowSum P i :=
        div_nonneg (hP.1 i i) (rowSum_nonneg hP i)
      linarith
    calc (1 - rowSum P i) * (1 - P i i / rowSum P i)
        ≤ (1 - rowSum P i) * 1 :=
          mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (hP.2 i))
      _ = 1 - rowSum P i := mul_one _

/-- Eps form: uniform leak bound gives `osc(f) * (m * eps)`. -/
theorem telescoping_eps {P : Fin n → Fin n → ℝ}
    (hP : Substochastic P) (mu : Fin n → ℝ) (hmu : IsProb mu)
    (f : Fin n → ℝ) (m : ℕ) (eps : ℝ)
    (heps : ∀ i, leak P i ≤ eps) :
    |pairing mu (rightPow (diagKernel P) f m) -
        pairing mu (rightPow (renormKernel P) f m)| ≤
      osc f * (m * eps) := by
  have hS := diagKernel_rowStochastic hP
  refine le_trans (telescoping_bound hP mu hmu f m) ?_
  apply mul_le_mul_of_nonneg_left _ (osc_nonneg f)
  calc ∑ t ∈ Finset.range m,
        ∑ i, leftPow mu (diagKernel P) t i * leak P i
      ≤ ∑ _t ∈ Finset.range m, eps := by
        apply Finset.sum_le_sum
        intro t _
        calc ∑ i, leftPow mu (diagKernel P) t i * leak P i
            ≤ ∑ i, leftPow mu (diagKernel P) t i * eps :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (heps i)
                  ((isProb_leftPow hmu hS t).1 i)
          _ = eps := by
              rw [← Finset.sum_mul, (isProb_leftPow hmu hS t).2,
                one_mul]
    _ = m * eps := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem iterVec_nonneg {P : Fin n → Fin n → ℝ}
    (hP : Substochastic P) {mu : Fin n → ℝ}
    (hmu : ∀ i, 0 ≤ mu i) : ∀ m i, 0 ≤ iterVec mu P m i := by
  intro m
  induction m with
  | zero => exact hmu
  | succ m ih =>
      intro j
      unfold iterVec stepVec
      exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (hP.1 i j)

theorem iterVec_sum_le_one {P : Fin n → Fin n → ℝ}
    (hP : Substochastic P) (mu : Fin n → ℝ) (hmu : IsProb mu)
    (m : ℕ) : ∑ j, iterVec mu P m j ≤ 1 := by
  induction m with
  | zero =>
      show ∑ j, mu j ≤ 1
      rw [hmu.2]
  | succ m ih =>
      have hstep : ∑ j, iterVec mu P (m + 1) j =
          ∑ i, iterVec mu P m i * rowSum P i := by
        show ∑ j, stepVec (iterVec mu P m) P j =
            ∑ i, iterVec mu P m i * rowSum P i
        simp only [stepVec, rowSum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      rw [hstep]
      calc ∑ i, iterVec mu P m i * rowSum P i
          ≤ ∑ i, iterVec mu P m i * 1 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hP.2 i)
                (iterVec_nonneg hP hmu.1 m i)
        _ = ∑ i, iterVec mu P m i := by simp
        _ ≤ 1 := ih

/-- Exit-value band: if every `f i` is within `C` of `c`, the
exit-extended value stays within `C` of `c`. -/
theorem exit_band {P : Fin n → Fin n → ℝ} (hP : Substochastic P)
    (mu : Fin n → ℝ) (hmu : IsProb mu) (f : Fin n → ℝ) (c C : ℝ)
    (hC : ∀ i, |f i - c| ≤ C) (m : ℕ) :
    |dot (iterVec (exitMu mu) (exitKernel P) m) (exitFun f c) - c| ≤
      C := by
  rw [exit_transfer mu hmu f c m]
  have heq : dot (iterVec mu P m) f +
        (1 - ∑ j, iterVec mu P m j) * c - c =
      ∑ j, iterVec mu P m j * (f j - c) := by
    unfold dot
    have h1 : ∑ j, iterVec mu P m j * (f j - c) =
        (∑ j, iterVec mu P m j * f j) -
          (∑ j, iterVec mu P m j) * c := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h1]
    ring
  rw [heq]
  have hCnn : 0 ≤ C :=
    le_trans (abs_nonneg _) (hC (Classical.arbitrary (Fin n)))
  calc |∑ j, iterVec mu P m j * (f j - c)|
      ≤ ∑ j, |iterVec mu P m j * (f j - c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, iterVec mu P m j * C := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (iterVec_nonneg hP hmu.1 m j)]
        exact mul_le_mul_of_nonneg_left (hC j)
          (iterVec_nonneg hP hmu.1 m j)
    _ = (∑ j, iterVec mu P m j) * C := by rw [Finset.sum_mul]
    _ ≤ 1 * C :=
        mul_le_mul_of_nonneg_right (iterVec_sum_le_one hP mu hmu m)
          hCnn
    _ = C := one_mul C

end CollatzConjecture.ExitStateRowTVCompanion
