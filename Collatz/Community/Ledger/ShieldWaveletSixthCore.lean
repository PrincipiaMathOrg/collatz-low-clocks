import Mathlib
import Collatz.Community.Ledger.ShieldWaveletFifthCore

/- Shield wavelet obstruction, sixth staged slice
(part lean-c89d22e225c7).  Critic steer disclosed:
staged-remainder claiming under clean-pool exhaustion;
no buyer claim.

Exact squared phase excess, convex-combination excess
floor, envelope reciprocal Bernoulli bound, and phase
ratio excess.

NOT established: operator T, spaces X_k, norm-one F,
restricted sup-norm limit, P2 T^r E identity, transfer
to noDivergentOrbit/noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.ShieldWaveletSixthCore

open CollatzConjecture.ShieldWaveletCore
open CollatzConjecture.ShieldWaveletSharpCore
open CollatzConjecture.ShieldWaveletFourthCore
open CollatzConjecture.ShieldWaveletFifthCore

/-- Exact squared phase-5 excess. -/
theorem phase5_sq_excess :
    (492 / 481 : ℝ) ^ 2 = 1 + 10703 / 231361 := by
  norm_num

/-- Convex combinations retain at least the smaller
phase excess, quantitatively. -/
theorem convex_combo_excess_floor {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + 348029 / 16777216
      ≤ t * (492 / 481) + (1 - t) * (17125245 / 16777216) := by
  have h := convex_combo_ge_phase11 ht0 ht1
  have heq : (17125245 / 16777216 : ℝ)
      = 1 + 348029 / 16777216 := by norm_num
  linarith

/-- Envelope reciprocal Bernoulli bound: `(3/4)^d`
decays at most polynomially fast in the reciprocal
sense, `(3/4)^d ≤ 1 / (1 + d/3)`. -/
theorem envelope_reciprocal_bound (d : ℕ) :
    (3 / 4 : ℝ) ^ d ≤ 1 / (1 + d / 3) := by
  have hbern : 1 + d * (1 / 3 : ℝ) ≤ (4 / 3) ^ d := by
    have h : (4 / 3 : ℝ) = 1 + 1 / 3 := by norm_num
    rw [h]
    exact one_add_mul_le_pow (by norm_num) d
  have hpos : (0 : ℝ) < 1 + d / 3 := by positivity
  rw [le_div_iff₀ hpos]
  have hprod : (3 / 4 : ℝ) ^ d * (4 / 3) ^ d = 1 := by
    rw [mul_comm]
    exact envelope_absorption_exact d
  have h34 : (0 : ℝ) < (3 / 4) ^ d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hbern (le_of_lt h34),
    hprod]

/-- Phase ratio excess: phase-5 exceeds phase-11 by an
exact multiplicative factor above one. -/
theorem phase_ratio_excess :
    (492 / 481 : ℝ) / (17125245 / 16777216)
      = 2751463424 / 2745747615 := by
  norm_num

/-- Mixed iterates exceed the Bernoulli floor in the
phase-5 exponent alone when the phase-11 exponent is
zero-free: product at least `1 + 11a/481`. -/
theorem mixed_ge_phase5_bernoulli (a b : ℕ) :
    1 + a * (11 / 481 : ℝ)
      ≤ (492 / 481) ^ a * (17125245 / 16777216) ^ b := by
  have h5 := phase5_bernoulli a
  have h11 : (1 : ℝ) ≤ (17125245 / 16777216) ^ b :=
    one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) ≤ (492 / 481) ^ a := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h11 hpos, h5]

end CollatzConjecture.ShieldWaveletSixthCore
