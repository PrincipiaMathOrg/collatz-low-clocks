import Mathlib
import Collatz.Community.Ledger.PhaseEnvelopeSeventhCore

/- Finite-digit phase envelope, eighth staged slice
(part lean-54ee176257b6). Critic steer disclosed:
staged-remainder claiming under clean-pool exhaustion;
no buyer claim.

Eigenray reciprocal deficit, finite mass strictly
below one, ratio powers below seventh powers, tail
block plus terminal defect equals level defect, and
mass strictly increases per level.

NOT established: operator/resolvent/Fourier
identification, transfer to noDivergentOrbit or
noNontrivialCycle. Collatz is not proved. -/

namespace CollatzConjecture.PhaseEnvelopeEighthCore

open CollatzConjecture.PhaseEnvelopeSharpCore
open CollatzConjecture.PhaseEnvelopeFourthCore
open CollatzConjecture.PhaseEnvelopeFifthCore
open CollatzConjecture.PhaseEnvelopeSixthCore
open CollatzConjecture.PhaseEnvelopeSeventhCore

/-- Eigenray reciprocal deficit: rescaling by the
eigenray constant falls below one by an exact amount. -/
theorem eigenray_reciprocal_deficit :
    (481 / 576 : ℝ) = 1 - 95 / 576 := by
  norm_num

/-- Finite truncation mass is strictly below one:
the defect is never paid off at finite level. -/
theorem mass_lt_one {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L : ℕ) :
    (∑ j ∈ Finset.range L, p * (1 - p) ^ j) < 1 := by
  rw [finite_mixture_mass]
  have h := mass_defect_pos hp0 hp L
  linarith

/-- Envelope ratio powers are at most seventh powers. -/
theorem ratio_pow_le_seventh_pow {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L : ℕ) :
    (p / (2 - p)) ^ L ≤ (1 / 7 : ℝ) ^ L := by
  apply pow_le_pow_left₀ _ _ L
  · exact div_nonneg hp0.le (by linarith)
  · exact ratio_le_seventh hp0 hp

/-- Tail block plus terminal defect is exactly the
level defect: no mass is created in the tail. -/
theorem tail_block_add_defect {p : ℝ} (L M : ℕ) :
    (∑ j ∈ Finset.Ico L (L + M), p * (1 - p) ^ j)
      + (1 - p) ^ (L + M) = (1 - p) ^ L := by
  rw [tail_block_mass, pow_add]
  ring

/-- Mass strictly increases at each level. -/
theorem mass_succ_gt {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L : ℕ) :
    (∑ j ∈ Finset.range L, p * (1 - p) ^ j)
      < ∑ j ∈ Finset.range (L + 1), p * (1 - p) ^ j := by
  have h := mass_increment (p := p) L
  have hpos : (0 : ℝ) < p * (1 - p) ^ L :=
    mul_pos hp0 (mass_defect_pos hp0 hp L)
  linarith

end CollatzConjecture.PhaseEnvelopeEighthCore
