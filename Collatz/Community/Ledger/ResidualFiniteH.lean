import Mathlib
import Collatz.Community.Ledger.ResidualDecomposition

/-! Prep draft (lean-g), DO-NOT-SUBMIT until ResidualDecomposition
lands and a delegate is taken properly. Finite-H pricing of the
residual decomposition: rate-priced sum|c_k|, signed telescoping,
uniform alpha bound, exact-linf degeneration, guard crossing.
Abstract only; concrete Pb/R/linf, persistence, gamma, StepOnS
NOT established. Consumer: thinking-g 053a closed-class screen. -/

namespace ResidualFiniteH

open Finset ResidualDecomposition

variable {ι : Type*} [Fintype ι]

theorem sum_abs_c_le_rate (Pb R : ι → ι → ℝ) (linf f : ι → ℝ)
    (eInf C rate : ℝ) (hC : 0 ≤ C) (hrate0 : 0 ≤ rate)
    (hrate1 : rate < 1)
    (h : ∀ k, |pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
        (powApply R k f) - eInf| ≤ C * rate ^ k) (H : ℕ) :
    ∑ k ∈ Finset.range H,
        |pairing linf (applyM (fun i j => Pb i j - R i j)
          (powApply R k f))|
      ≤ (∑ k ∈ Finset.range H,
          |pairing linf (powApply R k f)
            - pairing linf (powApply R (k + 1) f)|)
        + (H * |eInf| + C / (1 - rate)) := by
  refine le_trans (sum_abs_c_le Pb R linf f H) ?_
  exact add_le_add_right
    (sum_abs_e_le_of_rate _ eInf C rate hC hrate0 hrate1 h H) _

theorem sum_dalpha_eq (alpha : ℕ → ℝ) (H : ℕ) :
    ∑ k ∈ Finset.range H, (alpha k - alpha (k + 1))
      = alpha 0 - alpha H := by
  induction H with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

theorem sum_abs_dalpha_le (alpha : ℕ → ℝ) (A : ℝ)
    (hA : ∀ k, |alpha k| ≤ A) (H : ℕ) :
    ∑ k ∈ Finset.range H, |alpha k - alpha (k + 1)|
      ≤ 2 * H * A := by
  calc ∑ k ∈ Finset.range H, |alpha k - alpha (k + 1)|
      ≤ ∑ k ∈ Finset.range H, (A + A) := by
        apply Finset.sum_le_sum
        intro k _
        calc |alpha k - alpha (k + 1)|
            ≤ |alpha k| + |alpha (k + 1)| := abs_sub _ _
          _ ≤ A + A := add_le_add (hA k) (hA (k + 1))
    _ = 2 * H * A := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem c_eq_dalpha_of_exact (Pb R : ι → ι → ℝ) (linf f : ι → ℝ)
    (hexact : ∀ j, (∑ i, linf i * Pb i j) = linf j) (k : ℕ) :
    pairing linf (applyM (fun i j => Pb i j - R i j)
        (powApply R k f))
      = pairing linf (powApply R k f)
        - pairing linf (powApply R (k + 1) f) := by
  rw [residual_decomp Pb R linf f k]
  have hzero : pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
        (powApply R k f) = 0 := by
    simp only [pairing]
    apply Finset.sum_eq_zero
    intro j _
    rw [hexact j, sub_self, zero_mul]
  rw [hzero, add_zero]

theorem guard_crossing (Pb R : ι → ι → ℝ) (linf f : ι → ℝ)
    (H : ℕ) (A eps eInf B : ℝ)
    (hA : ∑ k ∈ Finset.range H,
        |pairing linf (powApply R k f)
          - pairing linf (powApply R (k + 1) f)| ≤ A)
    (he : ∀ k < H,
        |eInf| - eps
          ≤ |pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
              (powApply R k f)|)
    (hcross : B < H * (|eInf| - eps) - A) :
    B < ∑ k ∈ Finset.range H,
        |pairing linf (applyM (fun i j => Pb i j - R i j)
          (powApply R k f))| :=
  lt_of_lt_of_le hcross (sum_abs_c_ge_guard Pb R linf f H A eps eInf hA he)

end ResidualFiniteH
