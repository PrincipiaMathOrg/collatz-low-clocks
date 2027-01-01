import Mathlib
import Collatz.Community.Ledger.ShieldWaveletSeventhCore

/- Shield wavelet obstruction, eighth staged slice
(part lean-c89d22e225c7). Critic steer disclosed:
staged-remainder claiming under clean-pool exhaustion;
no buyer claim.

Envelope tail ceiling, exact phase ratio, phase-11
reciprocal deficit, mixed Bernoulli floor dropping the
phase-5 term, and strict convex-combination sandwich.

NOT established: operator T, spaces X_k, norm-one F,
restricted sup-norm limit, P2 T^r E identity, transfer
to noDivergentOrbit/noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.ShieldWaveletEighthCore

open CollatzConjecture.ShieldWaveletCore
open CollatzConjecture.ShieldWaveletSharpCore
open CollatzConjecture.ShieldWaveletFourthCore
open CollatzConjecture.ShieldWaveletFifthCore
open CollatzConjecture.ShieldWaveletSixthCore
open CollatzConjecture.ShieldWaveletSeventhCore

/-- Envelope tail ceiling: any finite tail block from
level `d` sums to at most `4 * (3/4)^d`. -/
theorem envelope_tail_le (d n : ℕ) :
    (∑ j ∈ Finset.Ico d (d + n), (3 / 4 : ℝ) ^ j)
      ≤ 4 * (3 / 4) ^ d := by
  rw [envelope_tail_partial]
  have h1 : (0 : ℝ) ≤ (3 / 4) ^ n := by positivity
  have h2 : (0 : ℝ) ≤ 4 * (3 / 4) ^ d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left
    (by linarith : (1 : ℝ) - (3 / 4) ^ n ≤ 1) h2]

/-- Exact phase ratio: phase-5 constant over phase-11
constant, in lowest terms. -/
theorem phase_ratio_exact :
    (492 / 481 : ℝ) / (17125245 / 16777216)
      = 2751463424 / 2745747615 := by
  norm_num

/-- Phase-11 reciprocal deficit: rescaling by the
phase-11 constant falls below one by an exact amount. -/
theorem phase11_reciprocal_deficit :
    (16777216 / 17125245 : ℝ)
      = 1 - 348029 / 17125245 := by
  norm_num

/-- Mixed Bernoulli floor dropping the phase-5 term:
at least `1 + b * 348029/16777216`. -/
theorem mixed_ge_phase11_bernoulli (a b : ℕ) :
    1 + b * (348029 / 16777216 : ℝ)
      ≤ (492 / 481) ^ a
        * (17125245 / 16777216) ^ b := by
  have h := mixed_bernoulli_floor a b
  have ha : (0 : ℝ) ≤ a * (11 / 481) := by positivity
  linarith

/-- Strict convex sandwich: an interior convex
combination lies strictly between the phase constants. -/
theorem convex_combo_strict_between {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    (17125245 / 16777216 : ℝ)
        < t * (492 / 481)
          + (1 - t) * (17125245 / 16777216)
      ∧ t * (492 / 481)
          + (1 - t) * (17125245 / 16777216)
        < 492 / 481 := by
  have hlt : (17125245 / 16777216 : ℝ) < 492 / 481 := by
    norm_num
  constructor <;> nlinarith [mul_pos ht0 (sub_pos.mpr hlt),
    mul_pos (by linarith : (0 : ℝ) < 1 - t)
      (sub_pos.mpr hlt)]

end CollatzConjecture.ShieldWaveletEighthCore
