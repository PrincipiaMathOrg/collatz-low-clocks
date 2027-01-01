import Mathlib
import Collatz.Community.Ledger.ShieldWaveletTenthCore

/- Shield wavelet eleventh staged slice
(part lean-c89d22e225c7). Staged-remainder disclosed.
Phase cube, envelope two terms, mixed strict
phase-11 count, reciprocal product.
NOT established: operator T, X_k, norm-one F,
sup limit, P2 identity, transfer. Not proved. -/

namespace CollatzConjecture.ShieldWaveletEleventhCore

open CollatzConjecture.ShieldWaveletNinthCore
open CollatzConjecture.ShieldWaveletTenthCore

theorem phase5_cube :
    (492 / 481 : ℝ) ^ 3 = 119095488 / 111284641 := by
  norm_num

theorem envelope_two_terms (d : ℕ) :
    (∑ j ∈ Finset.Ico d (d + 2), (3 / 4 : ℝ) ^ j)
      = (3 / 4) ^ d + (3 / 4) ^ (d + 1) := by
  rw [Finset.sum_Ico_succ_top (by omega),
    Finset.sum_Ico_succ_top (by omega)]
  simp

theorem mixed_gt_one_phase11 {a b : ℕ} (hb : 1 ≤ b) :
    (1 : ℝ) < (492 / 481) ^ a
      * (17125245 / 16777216) ^ b := by
  have h1 : (1 : ℝ) < (17125245 / 16777216) ^ b := by
    apply one_lt_pow₀ (by norm_num)
    omega
  have h2 : (1 : ℝ) ≤ (492 / 481) ^ a :=
    one_le_pow₀ (by norm_num)
  calc (1 : ℝ) < (17125245 / 16777216) ^ b := h1
    _ = 1 * (17125245 / 16777216) ^ b := by ring
    _ ≤ (492 / 481) ^ a
          * (17125245 / 16777216) ^ b := by
        apply mul_le_mul_of_nonneg_right h2
        positivity

theorem phase_reciprocal_product :
    (481 / 492 : ℝ) * (492 / 481) = 1 := by
  norm_num

end CollatzConjecture.ShieldWaveletEleventhCore
