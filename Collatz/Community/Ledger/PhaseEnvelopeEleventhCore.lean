import Mathlib
import Collatz.Community.Ledger.PhaseEnvelopeTenthCore

/- Phase envelope eleventh staged slice
(part lean-54ee176257b6). Staged-remainder disclosed.
Mass two levels, ratio powers ceiling, eigenray
cube, tail single term.
NOT established: operator/resolvent/Fourier id,
transfer. Collatz not proved. -/

namespace CollatzConjecture.PhaseEnvelopeEleventhCore

open CollatzConjecture.PhaseEnvelopeSharpCore
open CollatzConjecture.PhaseEnvelopeFourthCore
open CollatzConjecture.PhaseEnvelopeFifthCore
open CollatzConjecture.PhaseEnvelopeSixthCore
open CollatzConjecture.PhaseEnvelopeSeventhCore
open CollatzConjecture.PhaseEnvelopeEighthCore
open CollatzConjecture.PhaseEnvelopeNinthCore
open CollatzConjecture.PhaseEnvelopeTenthCore

theorem mass_two (p : ℝ) :
    (∑ j ∈ Finset.range 2, p * (1 - p) ^ j)
      = p + p * (1 - p) := by
  norm_num [Finset.sum_range_succ]

theorem ratio_pow_le {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L : ℕ) :
    (p / (2 - p)) ^ L ≤ (1 / 7) ^ L := by
  apply pow_le_pow_left₀ _ (CollatzConjecture.PhaseEnvelopeTenthCore.ratio_le_seventh hp0 hp)
  exact div_nonneg hp0.le (by linarith)

theorem eigenray_cube :
    (576 / 481 : ℝ) ^ 3 = 191102976 / 111284641 := by
  norm_num

theorem tail_single {p : ℝ} (L : ℕ) :
    (∑ j ∈ Finset.Ico L (L + 1), p * (1 - p) ^ j)
      = p * (1 - p) ^ L := by
  simp

theorem mass_strict_mono {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L : ℕ) :
    (∑ j ∈ Finset.range L, p * (1 - p) ^ j)
      < ∑ j ∈ Finset.range (L + 1), p * (1 - p) ^ j := by
  rw [Finset.sum_range_succ]
  have hpos : (0 : ℝ) < p * (1 - p) ^ L :=
    mul_pos hp0 (pow_pos (by linarith) L)
  linarith

end CollatzConjecture.PhaseEnvelopeEleventhCore
