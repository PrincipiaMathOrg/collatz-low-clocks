import Mathlib
import Collatz.Community.Ledger.ShieldWaveletEighthCore

/- Shield wavelet obstruction, ninth staged slice
(part lean-c89d22e225c7). Staged-remainder claiming
under clean-pool exhaustion disclosed; no buyer claim.

Envelope tail positivity and successor contraction,
phase ratio above one, mixed product at least one,
phase-5 reciprocal deficit.

NOT established: operator T, spaces X_k, norm-one F,
restricted sup-norm limit, P2 T^r E identity,
transfer to either open step. Collatz not proved. -/

namespace CollatzConjecture.ShieldWaveletNinthCore

open CollatzConjecture.ShieldWaveletCore
open CollatzConjecture.ShieldWaveletSharpCore
open CollatzConjecture.ShieldWaveletFourthCore
open CollatzConjecture.ShieldWaveletFifthCore
open CollatzConjecture.ShieldWaveletSixthCore
open CollatzConjecture.ShieldWaveletSeventhCore
open CollatzConjecture.ShieldWaveletEighthCore

/-- Envelope tail block is strictly positive when
nonempty. -/
theorem envelope_tail_pos {d n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) < ∑ j ∈ Finset.Ico d (d + n), (3 / 4 : ℝ) ^ j := by
  apply Finset.sum_pos
  · intro j _
    positivity
  · exact ⟨d, by simp [Finset.mem_Ico]; omega⟩

/-- Successor tail ceiling contracts by 3/4. -/
theorem envelope_tail_succ_le (d n : ℕ) :
    (∑ j ∈ Finset.Ico (d + 1) (d + 1 + n), (3 / 4 : ℝ) ^ j)
      ≤ 3 * (3 / 4) ^ d := by
  have h := envelope_tail_le (d + 1) n
  have hpow : (3 / 4 : ℝ) ^ (d + 1) = (3 / 4) * (3 / 4) ^ d := by
    rw [pow_succ]
    ring
  rw [hpow] at h
  linarith

/-- Phase ratio strictly above one. -/
theorem phase_ratio_gt_one :
    (1 : ℝ) < (492 / 481) / (17125245 / 16777216) := by
  norm_num

/-- Mixed phase product at least one. -/
theorem mixed_ge_one (a b : ℕ) :
    (1 : ℝ) ≤ (492 / 481) ^ a
      * (17125245 / 16777216) ^ b := by
  have h := mixed_ge_phase11_bernoulli a b
  have hb : (0 : ℝ) ≤ b * (348029 / 16777216) := by
    positivity
  linarith

/-- Phase-5 reciprocal deficit exact. -/
theorem phase5_reciprocal_deficit :
    (481 / 492 : ℝ) = 1 - 11 / 492 := by
  norm_num

end CollatzConjecture.ShieldWaveletNinthCore
