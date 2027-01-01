import Mathlib
import Collatz.Community.Ledger.ShieldWaveletNinthCore

/- Shield wavelet obstruction, tenth staged slice
(part lean-c89d22e225c7). Staged-remainder claiming
under clean-pool exhaustion disclosed; no buyer claim.

Phase factor square and excess exact, phase-11
reciprocal below one, single envelope term,
mixed product splitting.

NOT established: operator T, spaces X_k, norm-one F,
restricted sup-norm limit, P2 T^r E identity,
transfer to either open step. Collatz not proved. -/

namespace CollatzConjecture.ShieldWaveletTenthCore

open CollatzConjecture.ShieldWaveletNinthCore

/-- Exact square of the phase-5 factor. -/
theorem phase5_sq :
    (492 / 481 : ℝ) ^ 2 = 242064 / 231361 := by
  norm_num

/-- Phase-5 excess over one is exactly `11/481`. -/
theorem phase5_excess :
    (492 / 481 : ℝ) = 1 + 11 / 481 := by
  norm_num

/-- Phase-11 reciprocal is strictly below one. -/
theorem phase11_reciprocal_lt_one :
    (16777216 / 17125245 : ℝ) < 1 := by
  norm_num

/-- Phase-11 excess over one exact. -/
theorem phase11_excess :
    (17125245 / 16777216 : ℝ)
      = 1 + 348029 / 16777216 := by
  norm_num

/-- Single envelope term block is exact. -/
theorem envelope_single (d : ℕ) :
    (∑ j ∈ Finset.Ico d (d + 1), (3 / 4 : ℝ) ^ j)
      = (3 / 4) ^ d := by
  simp

/-- Mixed phase product splits over added counts. -/
theorem mixed_pow_add (a b c : ℕ) :
    (492 / 481 : ℝ) ^ (a + b)
        * (17125245 / 16777216) ^ c
      = ((492 / 481) ^ a
          * (17125245 / 16777216) ^ c)
        * (492 / 481) ^ b := by
  rw [pow_add]
  ring

/-- Mixed product with both counts positive is
strictly above one. -/
theorem mixed_gt_one {a b : ℕ} (ha : 1 ≤ a) :
    (1 : ℝ) < (492 / 481) ^ a
      * (17125245 / 16777216) ^ b := by
  have h1 : (1 : ℝ) < (492 / 481) ^ a := by
    apply one_lt_pow₀ (by norm_num)
    omega
  have h2 : (1 : ℝ) ≤ (17125245 / 16777216) ^ b :=
    one_le_pow₀ (by norm_num)
  calc (1 : ℝ) < (492 / 481) ^ a := h1
    _ = (492 / 481) ^ a * 1 := by ring
    _ ≤ (492 / 481) ^ a
          * (17125245 / 16777216) ^ b := by
        apply mul_le_mul_of_nonneg_left h2
        positivity

end CollatzConjecture.ShieldWaveletTenthCore
