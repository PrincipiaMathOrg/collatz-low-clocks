import Mathlib
import Collatz.Community.Ledger.PhaseEnvelopeSixthCore

/- Finite-digit phase envelope, seventh staged slice
(part lean-54ee176257b6).  Critic steer disclosed:
staged-remainder claiming under clean-pool exhaustion;
no buyer claim.

Defect dominates every ratio power, mass plus defect
is exactly one, defect strictly drops per level, tail
block is at most the whole mass, and eigenray squared
excess is exact.

NOT established: operator/resolvent/Fourier
identification, transfer to noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.PhaseEnvelopeSeventhCore

open CollatzConjecture.PhaseEnvelopeSharpCore
open CollatzConjecture.PhaseEnvelopeFourthCore
open CollatzConjecture.PhaseEnvelopeFifthCore
open CollatzConjecture.PhaseEnvelopeSixthCore

/-- The defect dominates the `L`-th power of the
envelope ratio: ratio `≤ 1/7 < 3/4 ≤ 1-p`. -/
theorem defect_ge_ratio_pow {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L : ℕ) :
    (p / (2 - p)) ^ L ≤ (1 - p) ^ L := by
  apply pow_le_pow_left₀ _ _ L
  · exact div_nonneg hp0.le (by linarith)
  · have h := ratio_le_seventh hp0 hp
    linarith

/-- Mass plus defect is exactly one at every level:
finite truncations lose exactly the defect. -/
theorem mass_add_defect {p : ℝ} (L : ℕ) :
    (∑ j ∈ Finset.range L, p * (1 - p) ^ j)
      + (1 - p) ^ L = 1 := by
  rw [finite_mixture_mass]
  ring

/-- The defect strictly drops at each level. -/
theorem defect_succ_lt {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L : ℕ) :
    (1 - p) ^ (L + 1) < (1 - p) ^ L := by
  rw [pow_succ]
  have hpos : (0 : ℝ) < (1 - p) ^ L :=
    mass_defect_pos hp0 hp L
  nlinarith

/-- A tail block never exceeds the total mass one. -/
theorem tail_block_le_one {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L M : ℕ) :
    (∑ j ∈ Finset.Ico L (L + M), p * (1 - p) ^ j) ≤ 1 := by
  have h1 := tail_block_le_defect hp0 hp L M
  have h2 : (1 - p) ^ L ≤ 1 := by
    apply pow_le_one₀ <;> linarith
  linarith

/-- Eigenray squared excess, exact. -/
theorem eigenray_sq_excess :
    (576 / 481 : ℝ) ^ 2 = 1 + 100415 / 231361 := by
  norm_num

/-- Ratio power at the endpoint is exactly `(1/7)^L`,
so endpoint defect `(3/4)^L` dominates it strictly
for `L ≥ 1`. -/
theorem endpoint_defect_gt_ratio_pow {L : ℕ}
    (hL : 1 ≤ L) :
    ((1 / 4 : ℝ) / (2 - 1 / 4)) ^ L < (3 / 4 : ℝ) ^ L := by
  have hr : (1 / 4 : ℝ) / (2 - 1 / 4) = 1 / 7 := by norm_num
  rw [hr]
  apply pow_lt_pow_left₀ (by norm_num) (by norm_num)
  omega

end CollatzConjecture.PhaseEnvelopeSeventhCore
