import Mathlib
import Collatz.Community.Ledger.QuadraticWidthSixthCore

/- Quadratic-width survival, seventh staged slice
(part lean-8210f89b03c2). Staged-remainder claiming
under clean-pool exhaustion disclosed; no buyer claim.

Successor loss bound, three-quarter retention,
successor tariff ratio, nonstrict envelope
absorption, positive median ratio instance.

NOT established: fixed affine-pair tail, coset
identification, tariff identification, physical
lower median, transfer to either open step.
Collatz is not proved. -/

namespace CollatzConjecture.QuadraticWidthSeventhCore

open CollatzConjecture.QuadraticWidthRetuneCore
open CollatzConjecture.QuadraticWidthSharpCore
open CollatzConjecture.QuadraticWidthFourthCore
open CollatzConjecture.QuadraticWidthFifthCore
open CollatzConjecture.QuadraticWidthSixthCore

/-- Successor loss bound exact. -/
theorem loss_bound_succ : (2 : ℝ) ^ 16 = 65536 := by
  norm_num

/-- Retention at least three quarters once total
is at least four times the loss bound. -/
theorem coset_retention_ge_three_quarter
    {total : ℝ} (h : 4 * (2 : ℝ) ^ 15 ≤ total) :
    3 * total / 4 ≤ total - (2 : ℝ) ^ 15 := by
  linarith

/-- Successor tariff ratio doubles. -/
theorem tariff_ratio_succ (g k : ℕ) :
    (2 : ℝ) ^ (g + k + 1) / (2 : ℝ) ^ g
      = 2 * (2 : ℝ) ^ k := by
  have h := tariff_ratio g (k + 1)
  rw [pow_succ] at h
  have heq : g + k + 1 = g + (k + 1) := by ring
  rw [heq]
  linarith [h]

/-- Nonstrict envelope absorption. -/
theorem envelope_absorbed_le {A N g : ℝ}
    (hA : 0 < A) (hN : 1 ≤ N) (hg : g ≤ N ^ 2) :
    A * (N ^ 2 + g + 1) ≤ 3 * A * N ^ 2 := by
  have hN2 : (1 : ℝ) ≤ N ^ 2 := by nlinarith
  have hle : N ^ 2 + g + 1 ≤ 3 * N ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left hle hA.le
  linarith [this]

/-- Positive median ratio instance exists. -/
theorem median_ratio_pos :
    ∃ M L d : ℝ, 0 < M ∧ L = 1 / M ∧ L ^ 2 * d ≤ 1
      ∧ 0 < d / M :=
  CollatzConjecture.QuadraticWidthSixthCore.median_ratio_unbounded 0

end CollatzConjecture.QuadraticWidthSeventhCore
