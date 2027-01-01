import Mathlib
import Collatz.Community.Ledger.PhaseEnvelopeNinthCore

/- Finite-digit phase envelope, tenth staged slice
(part lean-54ee176257b6). Staged-remainder claiming
under clean-pool exhaustion disclosed; no buyer claim.

Mass monotone and unit level exact, ratio ceiling
one seventh, eigenray square and reciprocal,
tail block positivity.

NOT established: operator/resolvent/Fourier
identification, transfer to either open step.
Collatz is not proved. -/

namespace CollatzConjecture.PhaseEnvelopeTenthCore

open CollatzConjecture.PhaseEnvelopeSharpCore
open CollatzConjecture.PhaseEnvelopeFourthCore
open CollatzConjecture.PhaseEnvelopeFifthCore
open CollatzConjecture.PhaseEnvelopeSixthCore
open CollatzConjecture.PhaseEnvelopeSeventhCore
open CollatzConjecture.PhaseEnvelopeEighthCore
open CollatzConjecture.PhaseEnvelopeNinthCore

/-- Finite mass is monotone in the level. -/
theorem mass_mono {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4)
    (L : ℕ) :
    (∑ j ∈ Finset.range L, p * (1 - p) ^ j)
      ≤ ∑ j ∈ Finset.range (L + 1), p * (1 - p) ^ j := by
  rw [Finset.sum_range_succ]
  have hpos : (0 : ℝ) ≤ p * (1 - p) ^ L :=
    mul_nonneg hp0.le (pow_nonneg (by linarith) L)
  linarith

/-- Mass at unit level is exactly `p`. -/
theorem mass_one (p : ℝ) :
    (∑ j ∈ Finset.range 1, p * (1 - p) ^ j) = p := by
  simp

/-- Envelope ratio ceiling is one seventh. -/
theorem ratio_le_seventh {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) :
    p / (2 - p) ≤ 1 / 7 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- Eigenray constant square and reciprocal. -/
theorem eigenray_sq_and_reciprocal :
    (576 / 481 : ℝ) ^ 2 = 331776 / 231361
      ∧ (481 / 576 : ℝ) < 1 := by
  constructor <;> norm_num

/-- Tail block strictly positive when nonempty. -/
theorem tail_block_pos {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) {L M : ℕ} (hM : 1 ≤ M) :
    (0 : ℝ) < ∑ j ∈ Finset.Ico L (L + M),
      p * (1 - p) ^ j := by
  apply Finset.sum_pos
  · intro j _
    exact mul_pos hp0 (pow_pos (by linarith) j)
  · exact ⟨L, by simp [Finset.mem_Ico]; omega⟩

end CollatzConjecture.PhaseEnvelopeTenthCore
