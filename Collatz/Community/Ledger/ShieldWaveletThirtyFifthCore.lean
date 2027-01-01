import Mathlib
import Collatz.Community.Ledger.ShieldWaveletThirtyFourthCore

/- Shield wavelet staged slice 35 (lean-c89d22e225c7).
Staged-remainder disclosed. Phase-5 power 28, phase-11
reciprocal power, envelope three terms, mixed > 1.
NOT established: T, X_k, norm-one F, sup limit, P2, transfer. -/

namespace CollatzConjecture.ShieldWaveletThirtyFifthCore
open CollatzConjecture.ShieldWaveletNinthCore
open CollatzConjecture.ShieldWaveletTenthCore
open CollatzConjecture.ShieldWaveletEleventhCore

theorem phase5_pow :
    (492 / 481 : ℝ) ^ 28 = 2371498626654553871156457199826370335540456890309084841830720001512430370816 / 1259105550606475306549940058207676121045683690836597544284325308942226496641 := by norm_num

theorem phase11_reciprocal_pow_lt_one :
    (16777216 / 17125245 : ℝ) ^ 28 < 1 := by
  apply pow_lt_one₀ (by norm_num) (by norm_num)
  omega

theorem envelope_three_terms (d : ℕ) :
    (∑ j ∈ Finset.Ico d (d + 3), (3 / 4 : ℝ) ^ j)
      = (3 / 4) ^ d + (3 / 4) ^ (d + 1) + (3 / 4) ^ (d + 2) := by
  rw [Finset.sum_Ico_succ_top (by omega),
    CollatzConjecture.ShieldWaveletEleventhCore.envelope_two_terms]

theorem mixed_gt_one_pow {a b : ℕ} (hb : 1 ≤ b) :
    (1 : ℝ) < (492 / 481) ^ a * (17125245 / 16777216) ^ b :=
  mixed_gt_one_phase11 hb

end CollatzConjecture.ShieldWaveletThirtyFifthCore
