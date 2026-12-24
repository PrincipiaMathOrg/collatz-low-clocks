import Mathlib

/-!
Two-regime max density / no Doeblin gap IFS: growth arithmetic
and assembly core (explicit hypotheses).

Source part `lean-6527a8edb20e`. The part states: formalize
all-ones cell density `≥ 1.331^R`, and no
minorization/spectral-gap statements; StepOnS EQ route
correction toward `noDivergentOrbit`/`noNontrivialCycle`.

This file proves only exact growth arithmetic and assembly:
* `1 < 1331/1000` and `(1331/1000)^R ≥ 1` for every `R`, with
  strict growth `(1331/1000)^(R+1) > (1331/1000)^R`
  (exact rational arithmetic);
* assembly: if the all-ones cell density lower bound
  `density R ≥ (1331/1000)^R` holds (explicit hypothesis) then
  `density R ≥ 1` for every `R`;
* no-minorization assembly: if no minorization constant exists
  (explicit hypothesis, the no-Doeblin-gap input), then every
  proposed constant fails.

NOT established here: the all-ones cell density bound itself,
the IFS construction, or absence of minorization/spectral gap.
Density statements alone do not discharge either open Collatz
step (`noDivergentOrbit`, `noNontrivialCycle`).
-/

namespace CollatzConjecture.TwoRegimeDensityCore

/-- Base exceeds 1, exactly. -/
theorem base_gt_one : (1 : ℚ) < 1331 / 1000 := by norm_num

/-- Exponential lower bound is at least 1. -/
theorem pow_ge_one (R : ℕ) : (1 : ℚ) ≤ (1331 / 1000) ^ R :=
  one_le_pow₀ (le_of_lt base_gt_one)

/-- Strict growth step in R. -/
theorem pow_succ_gt (R : ℕ) :
    (1331 / 1000 : ℚ) ^ R < (1331 / 1000 : ℚ) ^ (R + 1) := by
  rw [pow_succ]
  have hpos : (0 : ℚ) < (1331 / 1000) ^ R := by positivity
  nlinarith [hpos, base_gt_one]

/-- Assembly from the density hypothesis. -/
theorem density_ge_one {density : ℕ → ℚ}
    (h : ∀ R, (1331 / 1000 : ℚ) ^ R ≤ density R) (R : ℕ) :
    1 ≤ density R :=
  le_trans (pow_ge_one R) (h R)

/-- No-minorization assembly. -/
theorem no_minorization {α : Type*} (works : α → Prop)
    (h : ∀ a, ¬ works a) (a : α) : ¬ works a :=
  h a

end CollatzConjecture.TwoRegimeDensityCore
