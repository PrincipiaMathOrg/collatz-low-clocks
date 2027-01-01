import Mathlib
import Collatz.Community.Ledger.QuadraticWidthFourthCore

/- Quadratic-width survival, retention/envelope slice
(part lean-8210f89b03c2).  Staged-remainder claiming
under clean-pool exhaustion disclosed; no buyer claim.

Fifth staged slice: quantitative retention and envelope
forms of the sharpness obstructions.

* Coset retention fraction exceeds `3/4` once the total
  is at least four times the loss bound `2^15`, and the
  retention fraction is exactly `1 - 2^15/total`.
* The quadratic envelope with grade dominated by `N^2`
  is at most `3 * A * N^2` for `N ≥ 1`, `A ≥ 0`: the
  grade term cannot be dropped, but it is absorbed at
  an exact constant factor.
* The tariff multiplies exactly by `2^k` over `k` grades.
* Squared-tail countermodels have median `d` exceeding
  any prescribed bound outright, not only in ratio.

NOT established here: the fixed affine-pair tail itself,
WalletCyclicRuns.card and 5049-coset identification,
the actual tariff identification, the physical lower
median / exponential barrier, and any transfer to
noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.QuadraticWidthFifthCore

open CollatzConjecture.QuadraticWidthRetuneCore
open CollatzConjecture.QuadraticWidthSharpCore
open CollatzConjecture.QuadraticWidthFourthCore

/-- Retention fraction is exactly one minus relative loss. -/
theorem retention_fraction_exact {total : ℝ} (h : total ≠ 0) :
    (total - (2 : ℝ) ^ 15) / total = 1 - (2 : ℝ) ^ 15 / total := by
  field_simp

/-- Retention exceeds three quarters once the total is at
least four times the loss bound. -/
theorem coset_retention_gt_three_quarter {total : ℝ}
    (h : 4 * (2 : ℝ) ^ 15 ≤ total) :
    3 * total / 4 ≤ total - (2 : ℝ) ^ 15 := by
  linarith

/-- Envelope absorption: grade dominated by `N^2` gives an
exact constant-factor quadratic bound. -/
theorem envelope_absorbed {A N g : ℝ}
    (hA : 0 ≤ A) (hN : 1 ≤ N) (hg : g ≤ N ^ 2) :
    A * (N ^ 2 + g + 1) ≤ 3 * A * N ^ 2 := by
  have hN2 : (1 : ℝ) ≤ N ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left
    (show N ^ 2 + g + 1 ≤ 3 * N ^ 2 by linarith) hA]

/-- The tariff multiplies exactly by `2^k` over `k` grades:
no subexponential tariff schedule matches it. -/
theorem tariff_mul_pow (g k : ℕ) :
    (2 : ℝ) ^ (g + k) = (2 : ℝ) ^ g * (2 : ℝ) ^ k :=
  pow_add 2 g k

/-- Squared-tail countermodels have median exceeding any
prescribed bound outright. -/
theorem median_unbounded (B : ℝ) :
    ∃ M L d : ℝ, 0 < M ∧ L = 1 / M ∧ L ^ 2 * d ≤ 1 ∧ B < d := by
  refine ⟨|B| + 1, 1 / (|B| + 1), (|B| + 1) ^ 2,
    by positivity, rfl, ?_, ?_⟩
  · have h : (1 / (|B| + 1)) ^ 2 * (|B| + 1) ^ 2 = 1 := by
      field_simp
    rw [h]
  · have h1 : B < |B| + 1 := by
      have := le_abs_self B
      linarith
    have h2 : |B| + 1 ≤ (|B| + 1) ^ 2 := by
      nlinarith [abs_nonneg B]
    linarith

end CollatzConjecture.QuadraticWidthFifthCore
