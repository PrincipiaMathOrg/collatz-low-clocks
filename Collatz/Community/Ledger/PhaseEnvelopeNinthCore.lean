import Mathlib
import Collatz.Community.Ledger.PhaseEnvelopeEighthCore

/- Finite-digit phase envelope, ninth staged slice
(part lean-54ee176257b6). Staged-remainder claiming
under clean-pool exhaustion disclosed; no buyer claim.

Mass positivity and ceiling, tail block bounded by
level defect, ratio powers positive, eigenray
constant above one with positive deficit.

NOT established: operator/resolvent/Fourier
identification, transfer to either open step.
Collatz is not proved. -/

namespace CollatzConjecture.PhaseEnvelopeNinthCore

open CollatzConjecture.PhaseEnvelopeSharpCore
open CollatzConjecture.PhaseEnvelopeFourthCore
open CollatzConjecture.PhaseEnvelopeFifthCore
open CollatzConjecture.PhaseEnvelopeSixthCore
open CollatzConjecture.PhaseEnvelopeSeventhCore
open CollatzConjecture.PhaseEnvelopeEighthCore

/-- Finite mass strictly positive at positive level. -/
theorem mass_pos {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4)
    {L : ℕ} (hL : 1 ≤ L) :
    (0 : ℝ) < ∑ j ∈ Finset.range L, p * (1 - p) ^ j := by
  apply Finset.sum_pos
  · intro j _
    exact mul_pos hp0 (pow_pos (by linarith) j)
  · exact ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- Finite mass at most one. -/
theorem mass_le_one {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4)
    (L : ℕ) :
    (∑ j ∈ Finset.range L, p * (1 - p) ^ j) ≤ 1 :=
  le_of_lt (mass_lt_one hp0 hp L)

/-- Tail block bounded by level defect. -/
theorem tail_block_le_defect {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L M : ℕ) :
    (∑ j ∈ Finset.Ico L (L + M), p * (1 - p) ^ j)
      ≤ (1 - p) ^ L := by
  have h := tail_block_add_defect (p := p) L M
  have hpos := mass_defect_pos hp0 hp (L + M)
  linarith

/-- Envelope ratio powers strictly positive. -/
theorem ratio_pow_pos {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L : ℕ) :
    (0 : ℝ) < (p / (2 - p)) ^ L :=
  pow_pos (div_pos hp0 (by linarith)) L

/-- Eigenray constant above one, deficit positive. -/
theorem eigenray_gt_one_and_deficit_pos :
    (1 : ℝ) < 576 / 481 ∧ (0 : ℝ) < 95 / 576 := by
  constructor <;> norm_num

end CollatzConjecture.PhaseEnvelopeNinthCore
