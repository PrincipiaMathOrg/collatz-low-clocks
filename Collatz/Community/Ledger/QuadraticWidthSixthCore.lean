import Mathlib
import Collatz.Community.Ledger.QuadraticWidthFifthCore

/- Quadratic-width survival, sixth staged slice
(part lean-8210f89b03c2). Staged-remainder claiming
under clean-pool exhaustion disclosed; no buyer claim.

Retention above one half, strict envelope absorption,
exact tariff ratio, median ratio unbounded, and the
exact loss bound value.

NOT established: fixed affine-pair tail, coset
identification, tariff identification, physical lower
median, transfer to either open step.
Collatz is not proved. -/

namespace CollatzConjecture.QuadraticWidthSixthCore

open CollatzConjecture.QuadraticWidthRetuneCore
open CollatzConjecture.QuadraticWidthSharpCore
open CollatzConjecture.QuadraticWidthFourthCore
open CollatzConjecture.QuadraticWidthFifthCore

/-- The coset loss bound is exactly 32768. -/
theorem loss_bound_exact : (2 : ℝ) ^ 15 = 32768 := by
  norm_num

/-- Retention exceeds one half once the total is at
least twice the loss bound. -/
theorem coset_retention_gt_half {total : ℝ}
    (h : 2 * (2 : ℝ) ^ 15 ≤ total) :
    total / 2 ≤ total - (2 : ℝ) ^ 15 := by
  linarith

/-- Strict envelope absorption at positive scale. -/
theorem envelope_absorbed_strict {A N g : ℝ}
    (hA : 0 < A) (hN : 1 < N) (hg : g < N ^ 2) :
    A * (N ^ 2 + g + 1) < 3 * A * N ^ 2 := by
  have hN2 : (1 : ℝ) < N ^ 2 := by nlinarith
  have hlt : N ^ 2 + g + 1 < 3 * N ^ 2 := by linarith
  have := mul_lt_mul_of_pos_left hlt hA
  linarith [this]

/-- Exact tariff ratio over k grades. -/
theorem tariff_ratio (g k : ℕ) :
    (2 : ℝ) ^ (g + k) / (2 : ℝ) ^ g = (2 : ℝ) ^ k := by
  rw [pow_add]
  field_simp

/-- Squared-tail countermodels have median ratio
exceeding any prescribed bound. -/
theorem median_ratio_unbounded (B : ℝ) :
    ∃ M L d : ℝ, 0 < M ∧ L = 1 / M ∧ L ^ 2 * d ≤ 1
      ∧ B < d / M := by
  refine ⟨|B| + 1, 1 / (|B| + 1), (|B| + 1) ^ 2,
    by positivity, rfl, ?_, ?_⟩
  · have h : (1 / (|B| + 1)) ^ 2 * (|B| + 1) ^ 2 = 1 := by
      field_simp
    rw [h]
  · have hpos : (0 : ℝ) < |B| + 1 := by positivity
    rw [sq, mul_div_cancel_left₀ _ (ne_of_gt hpos)]
    have := le_abs_self B
    linarith

end CollatzConjecture.QuadraticWidthSixthCore
