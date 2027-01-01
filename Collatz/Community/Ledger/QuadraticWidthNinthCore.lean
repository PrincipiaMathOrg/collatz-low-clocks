import Mathlib
import Collatz.Community.Ledger.QuadraticWidthEighthCore

/- Quadratic-width ninth staged slice
(part lean-8210f89b03c2). Staged-remainder disclosed.
Retention 15/16, tariff three steps, envelope
factor 3/2 margin, median unbounded strict.
NOT established: affine tail, coset/tariff id,
physical median, transfer. Not proved. -/

namespace CollatzConjecture.QuadraticWidthNinthCore

open CollatzConjecture.QuadraticWidthRetuneCore
open CollatzConjecture.QuadraticWidthSharpCore
open CollatzConjecture.QuadraticWidthFourthCore
open CollatzConjecture.QuadraticWidthFifthCore
open CollatzConjecture.QuadraticWidthSixthCore
open CollatzConjecture.QuadraticWidthSeventhCore
open CollatzConjecture.QuadraticWidthEighthCore

theorem coset_retention_ge_fifteen_sixteenth
    {total : ℝ} (h : 16 * (2 : ℝ) ^ 15 ≤ total) :
    15 * total / 16 ≤ total - (2 : ℝ) ^ 15 := by
  linarith

theorem tariff_ratio_three_succ (g k : ℕ) :
    (2 : ℝ) ^ (g + k + 3) / (2 : ℝ) ^ g
      = 8 * (2 : ℝ) ^ k := by
  have heq : g + k + 3 = g + (k + 3) := by ring
  rw [heq, pow_add,
    mul_div_cancel_left₀ _ (by positivity : (2:ℝ) ^ g ≠ 0)]
  rw [pow_add]
  norm_num
  ring

theorem envelope_absorbed_three_half {A N g : ℝ}
    (hA : 0 < A) (hN : 2 ≤ N) (hg : g ≤ N ^ 2 / 4) :
    A * (N ^ 2 + g + 1) ≤ 3 / 2 * A * N ^ 2 := by
  have hN2 : (4 : ℝ) ≤ N ^ 2 := by nlinarith
  have hle : N ^ 2 + g + 1 ≤ 3 / 2 * N ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left hle hA.le
  linarith [this]

theorem median_ratio_gt (s : ℕ) :
    ∃ M L d : ℝ, 0 < M ∧ L = 1 / M ∧ L ^ 2 * d ≤ 1
      ∧ (s : ℝ) < d / M :=
  CollatzConjecture.QuadraticWidthSixthCore.median_ratio_unbounded s

end CollatzConjecture.QuadraticWidthNinthCore
