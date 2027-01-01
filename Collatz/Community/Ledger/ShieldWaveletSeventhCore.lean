import Mathlib
import Collatz.Community.Ledger.ShieldWaveletSixthCore

/- Shield wavelet obstruction, seventh staged slice
(part lean-c89d22e225c7).  Critic steer disclosed:
staged-remainder claiming under clean-pool exhaustion;
no buyer claim.

Phase-11 squared excess exact, convex excess ceiling,
mixed product Bernoulli floor in both exponents,
envelope tail sum exact, and rescale deficit square.

NOT established: operator T, spaces X_k, norm-one F,
restricted sup-norm limit, P2 T^r E identity, transfer
to noDivergentOrbit/noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.ShieldWaveletSeventhCore

open CollatzConjecture.ShieldWaveletCore
open CollatzConjecture.ShieldWaveletSharpCore
open CollatzConjecture.ShieldWaveletFourthCore
open CollatzConjecture.ShieldWaveletFifthCore
open CollatzConjecture.ShieldWaveletSixthCore

/-- Exact squared phase-11 excess:
`(1+e)^2 = 1 + 2e + e^2` with `e = 348029/16777216`. -/
theorem phase11_sq_excess :
    (17125245 / 16777216 : ℝ) ^ 2
      = 1 + 2 * (348029 / 16777216)
        + (348029 / 16777216) ^ 2 := by
  norm_num

/-- Convex combinations are at most the larger phase
constant: excess ceiling `11/481`. -/
theorem convex_combo_excess_ceiling {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (492 / 481) + (1 - t) * (17125245 / 16777216)
      ≤ 1 + 11 / 481 := by
  have h11 : (17125245 / 16777216 : ℝ) ≤ 492 / 481 := by
    norm_num
  have heq : (492 / 481 : ℝ) = 1 + 11 / 481 := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left h11
    (by linarith : (0 : ℝ) ≤ 1 - t)]

/-- Mixed product Bernoulli floor in both exponents:
at least `1 + 11a/481 + b * 348029/16777216`. -/
theorem mixed_bernoulli_floor (a b : ℕ) :
    1 + a * (11 / 481 : ℝ)
        + b * (348029 / 16777216)
      ≤ (492 / 481) ^ a
        * (17125245 / 16777216) ^ b := by
  have h := mixed_bernoulli a b
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ a * (11 / 481))
      (by positivity :
        (0 : ℝ) ≤ b * (348029 / 16777216))]

/-- Envelope tail sum from level `d` is exactly
`4 * (3/4)^d` truncated: partial tail identity. -/
theorem envelope_tail_partial (d n : ℕ) :
    (∑ j ∈ Finset.Ico d (d + n), (3 / 4 : ℝ) ^ j)
      = 4 * (3 / 4) ^ d * (1 - (3 / 4) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htop : d + (n + 1) = (d + n) + 1 := by ring
    rw [htop, Finset.sum_Ico_succ_top (Nat.le_add_right d n), ih]
    rw [pow_succ, pow_add]
    ring

/-- Rescale deficit squared: `(481/492)^2` is below
one by an exact amount. -/
theorem rescale_deficit_sq :
    (481 / 492 : ℝ) ^ 2 = 1 - 10703 / 242064 := by
  norm_num

end CollatzConjecture.ShieldWaveletSeventhCore
