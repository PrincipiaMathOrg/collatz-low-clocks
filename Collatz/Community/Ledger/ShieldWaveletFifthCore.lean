import Mathlib
import Collatz.Community.Ledger.ShieldWaveletFourthCore

/- Shield wavelet obstruction, fifth staged slice
(part lean-c89d22e225c7).

Quantitative excess: Bernoulli lower bounds for phase
iterates, convex combinations bounded below by the smaller
phase constant, exact rescaling deficit, and the exact
envelope absorption identity.

NOT established: operator T, spaces X_k, norm-one F,
restricted sup-norm limit, P2 T^r E identity, transfer to
noDivergentOrbit/noNontrivialCycle. Collatz is not proved. -/

namespace CollatzConjecture.ShieldWaveletFifthCore

open CollatzConjecture.ShieldWaveletCore
open CollatzConjecture.ShieldWaveletSharpCore
open CollatzConjecture.ShieldWaveletFourthCore

/-- Bernoulli excess for phase-5 iterates. -/
theorem phase5_bernoulli (a : ℕ) :
    1 + a * (11 / 481 : ℝ) ≤ (492 / 481) ^ a := by
  have h : (492 / 481 : ℝ) = 1 + 11 / 481 := by norm_num
  rw [h]
  exact one_add_mul_le_pow (by norm_num) a

/-- Bernoulli excess for phase-11 iterates. -/
theorem phase11_bernoulli (b : ℕ) :
    1 + b * (348029 / 16777216 : ℝ)
      ≤ (17125245 / 16777216) ^ b := by
  have h : (17125245 / 16777216 : ℝ)
      = 1 + 348029 / 16777216 := by norm_num
  rw [h]
  exact one_add_mul_le_pow (by norm_num) b

/-- Convex combinations are at least the smaller phase
constant, not merely above `1`. -/
theorem convex_combo_ge_phase11 {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    (17125245 / 16777216 : ℝ)
      ≤ t * (492 / 481) + (1 - t) * (17125245 / 16777216) := by
  have h := phase5_gt_phase11
  nlinarith [mul_le_mul_of_nonneg_left (le_of_lt h) ht0]

/-- Exact rescaling deficit at the forced factor. -/
theorem rescale_deficit :
    (1 : ℝ) - 481 / 492 = 11 / 492 := by norm_num

/-- Envelope absorption is exact, with no slack: reciprocal
times envelope is exactly `1` at every depth. -/
theorem envelope_absorption_exact (d : ℕ) :
    (4 / 3 : ℝ) ^ d * (3 / 4) ^ d = 1 := by
  rw [← mul_pow]
  norm_num

/-- Mixed product Bernoulli excess in both exponents. -/
theorem mixed_bernoulli (a b : ℕ) :
    (1 + a * (11 / 481 : ℝ))
        * (1 + b * (348029 / 16777216 : ℝ))
      ≤ (492 / 481) ^ a * (17125245 / 16777216) ^ b :=
  mul_le_mul (phase5_bernoulli a) (phase11_bernoulli b)
    (by positivity) (by positivity)

end CollatzConjecture.ShieldWaveletFifthCore
