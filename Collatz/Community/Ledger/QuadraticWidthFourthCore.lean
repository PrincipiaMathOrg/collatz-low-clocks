import Mathlib
import Collatz.Community.Ledger.QuadraticWidthSurvivalCore
import Collatz.Community.Ledger.QuadraticWidthRetuneCore
import Collatz.Community.Ledger.QuadraticWidthSharpCore

/- Quadratic-width survival, unbounded-ratio slice
(part lean-8210f89b03c2).

Fourth staged slice: quantitative forms of the sharpness
obstructions.

* Under the squared tail hypothesis alone the median ratio
  `d / M` is unbounded: for every `B` there is a countermodel
  with ratio above `B`.
* The retune unit density is exactly `1/3` as a real ratio,
  for every grade `g >= 1`.
* The tariff `2^g` is unbounded in the grade, so no fixed
  tariff cap covers all grades.
* Coset retention above one half holds exactly once the total
  exceeds twice the loss bound `2^15`.
* The quadratic envelope is monotone in the grade term.

NOT established here: the fixed affine-pair tail itself,
WalletCyclicRuns.card and 5049-coset identification, the actual
tariff identification, the physical lower median / exponential
barrier, and any transfer to noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.QuadraticWidthFourthCore

open CollatzConjecture.QuadraticWidthRetuneCore
open CollatzConjecture.QuadraticWidthSharpCore

/-- Median ratio is unbounded under the squared tail hypothesis
alone. -/
theorem median_ratio_unbounded (B : ℝ) :
    ∃ M L d : ℝ, 0 < M ∧ L = 1 / M ∧ L ^ 2 * d ≤ 1 ∧ B < d / M := by
  obtain ⟨M, L, d, hM, hL, htail, hd⟩ := no_linear_median B
  refine ⟨M, L, d, hM, hL, htail, ?_⟩
  rw [lt_div_iff₀ hM]
  linarith

/-- Retune unit density is exactly one third, as a real ratio. -/
theorem unit_density_exact {g : ℕ} (hg : 1 ≤ g) :
    (Nat.totient (2 ^ 15 * 3 ^ g) : ℝ) / (2 ^ 15 * 3 ^ g : ℕ)
      = 1 / 3 := by
  have h := three_mul_totient hg
  have hpos : (0 : ℝ) < (2 ^ 15 * 3 ^ g : ℕ) := by positivity
  rw [div_eq_iff (ne_of_gt hpos)]
  have h' : (3 : ℝ) * (Nat.totient (2 ^ 15 * 3 ^ g) : ℝ)
      = (2 ^ 15 * 3 ^ g : ℕ) := by exact_mod_cast h
  linear_combination h' / 3

/-- No fixed tariff cap covers all grades. -/
theorem tariff_unbounded (B : ℝ) : ∃ g : ℕ, B < (2 : ℝ) ^ g :=
  pow_unbounded_of_one_lt B (by norm_num)

/-- Coset retention exceeds one half once the total exceeds
twice the loss bound. -/
theorem coset_retention_gt_half {total : ℝ}
    (h : 2 * (2 : ℝ) ^ 15 < total) :
    total / 2 < total - (2 : ℝ) ^ 15 := by
  linarith

/-- The quadratic envelope grows with the grade term. -/
theorem envelope_mono_grade {A N g₁ g₂ : ℝ}
    (hA : 0 ≤ A) (hg : g₁ ≤ g₂) :
    A * (N ^ 2 + g₁ + 1) ≤ A * (N ^ 2 + g₂ + 1) := by
  apply mul_le_mul_of_nonneg_left _ hA
  linarith

end CollatzConjecture.QuadraticWidthFourthCore
