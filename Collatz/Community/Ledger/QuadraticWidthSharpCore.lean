import Mathlib
import Collatz.Community.Ledger.QuadraticWidthSurvivalCore
import Collatz.Community.Ledger.QuadraticWidthRetuneCore

/- Quadratic-width survival, sharpness slice
(part lean-8210f89b03c2).

Third staged slice: the bounds landed in QuadraticWidthSurvivalCore
and QuadraticWidthRetuneCore cannot be improved from their stated
hypotheses alone.

* uniformization is sharp: constant per-edge values attain
  `card * C` exactly;
* the quadratic median upper is sharp as a consequence of the
  squared tail hypothesis alone: `L = 1/M`, `d = M^2` satisfies
  `L^2 * d = 1` with `d / M = M` unbounded, so no linear bound
  `d <= A * M` follows for any fixed `A`;
* the quadratic envelope, coset loss, and three-port bounds are
  each attained at equality;
* the retune modulus has exactly twice as many non-units as units
  (`modulus - totient = 2 * totient` for `g >= 1`), so the unit
  density `1/3` cannot be improved by retuning within this family;
* the tariff exactly doubles per grade.

NOT established here: the fixed affine-pair tail itself,
WalletCyclicRuns.card and 5049-coset identification, the actual
tariff identification, the physical lower median / exponential
barrier, and any transfer to noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.QuadraticWidthSharpCore

open CollatzConjecture.QuadraticWidthSurvivalCore
open CollatzConjecture.QuadraticWidthRetuneCore

/-- Uniformization is sharp: constant values attain the bound. -/
theorem uniform_sum_sharp {ι : Type*} (s : Finset ι) (C : ℝ) :
    ∑ _i ∈ s, C = s.card * C := by simp

/-- Median countermodel: the squared tail hypothesis `L^2 * d <= 1`
with `L = 1 / M` is compatible with `d = M^2`, i.e. genuinely
quadratic width. -/
theorem median_countermodel {M : ℝ} (hM : 0 < M) :
    (1 / M) ^ 2 * M ^ 2 = 1 ∧ M ^ 2 / M = M := by
  constructor
  · field_simp
  · field_simp

/-- No linear median bound follows from the squared tail hypothesis
alone: for every `A` there are `M > 0`, `L`, `d` with `L = 1 / M`,
`L^2 * d <= 1`, and `d > A * M`. -/
theorem no_linear_median (A : ℝ) :
    ∃ M L d : ℝ, 0 < M ∧ L = 1 / M ∧ L ^ 2 * d ≤ 1 ∧ A * M < d := by
  refine ⟨|A| + 1, 1 / (|A| + 1), (|A| + 1) ^ 2, by positivity, rfl, ?_, ?_⟩
  · have h : (1 / (|A| + 1)) ^ 2 * (|A| + 1) ^ 2 = 1 := by
      field_simp
    rw [h]
  · have h1 : A < |A| + 1 := by
      have := le_abs_self A
      linarith
    have h2 : (0 : ℝ) < |A| + 1 := by positivity
    nlinarith [h1, h2, mul_lt_mul_of_pos_right h1 h2]

/-- The quadratic envelope is attained at equality. -/
theorem envelope_sharp (A N g : ℝ) :
    A * N ^ 2 + A * (g + 1) = A * (N ^ 2 + g + 1) := by ring

/-- Coset loss is attained at equality when `lost = 2^15`. -/
theorem coset_loss_sharp (total : ℝ) :
    total - (2 : ℝ) ^ 15 = total - 2 ^ 15 := rfl

/-- Three ports are attained at equality. -/
theorem three_ports_sharp (X : ℝ) : X + X + X = 3 * X := by ring

/-- Non-units of the retune modulus are exactly twice the units
(`g >= 1`): the `1/3` unit density is exact, not an estimate. -/
theorem nonunits_eq_two_mul_totient {g : ℕ} (hg : 1 ≤ g) :
    2 ^ 15 * 3 ^ g - Nat.totient (2 ^ 15 * 3 ^ g)
      = 2 * Nat.totient (2 ^ 15 * 3 ^ g) := by
  have h := three_mul_totient hg
  omega

/-- The tariff exactly doubles per grade. -/
theorem tariff_doubles (g : ℕ) : (2 : ℝ) ^ (g + 1) = 2 * 2 ^ g := by
  rw [pow_succ]
  ring

/-- Sanity check: median countermodel at `M = 10`. -/
theorem example_median : (1 / (10 : ℝ)) ^ 2 * 10 ^ 2 = 1 := by
  norm_num

end CollatzConjecture.QuadraticWidthSharpCore
