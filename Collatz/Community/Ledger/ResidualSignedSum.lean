import Mathlib
import Collatz.Community.Ledger.ResidualDecomposition
import Collatz.Community.Ledger.ResidualFiniteH

/-! Prep draft (lean-g), DO-NOT-SUBMIT until ResidualFiniteH lands
and a delegate is taken properly. Signed finite-H residual sum:
sum c_k = (alpha_0 - alpha_H) + sum e_k, with rate-priced bound.
Abstract only; concrete Pb/R/linf, persistence, gamma, StepOnS
NOT established. Consumer: thinking-g 053a closed-class screen. -/

namespace ResidualSignedSum

open Finset ResidualDecomposition ResidualFiniteH

variable {ι : Type*} [Fintype ι]

theorem sum_c_eq (Pb R : ι → ι → ℝ) (linf f : ι → ℝ) (H : ℕ) :
    (∑ k ∈ Finset.range H,
        pairing linf (applyM (fun i j => Pb i j - R i j)
          (powApply R k f)))
      = (pairing linf (powApply R 0 f)
          - pairing linf (powApply R H f))
        + ∑ k ∈ Finset.range H,
            pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
              (powApply R k f) := by
  have hterm : ∀ k ∈ Finset.range H,
      pairing linf (applyM (fun i j => Pb i j - R i j)
          (powApply R k f))
        = (pairing linf (powApply R k f)
            - pairing linf (powApply R (k + 1) f))
          + pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
              (powApply R k f) :=
    fun k _ => residual_decomp Pb R linf f k
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    sum_dalpha_eq (fun k => pairing linf (powApply R k f)) H]

theorem abs_sum_c_le_rate (Pb R : ι → ι → ℝ) (linf f : ι → ℝ)
    (eInf C rate : ℝ) (hC : 0 ≤ C) (hrate0 : 0 ≤ rate)
    (hrate1 : rate < 1)
    (h : ∀ k, |pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
        (powApply R k f) - eInf| ≤ C * rate ^ k) (H : ℕ) :
    |∑ k ∈ Finset.range H,
        pairing linf (applyM (fun i j => Pb i j - R i j)
          (powApply R k f))|
      ≤ |pairing linf (powApply R 0 f)|
        + |pairing linf (powApply R H f)|
        + (H * |eInf| + C / (1 - rate)) := by
  rw [sum_c_eq Pb R linf f H]
  have he := sum_abs_e_le_of_rate
    (fun k => pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
      (powApply R k f)) eInf C rate hC hrate0 hrate1 h H
  have htri := Finset.abs_sum_le_sum_abs
    (fun k => pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
      (powApply R k f)) (Finset.range H)
  have h1 := abs_add_le
    (pairing linf (powApply R 0 f) - pairing linf (powApply R H f))
    (∑ k ∈ Finset.range H,
      pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
        (powApply R k f))
  have h2 := abs_sub (pairing linf (powApply R 0 f))
    (pairing linf (powApply R H f))
  linarith

end ResidualSignedSum
