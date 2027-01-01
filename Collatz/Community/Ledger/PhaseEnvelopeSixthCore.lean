import Mathlib
import Collatz.Community.Ledger.PhaseEnvelopeFifthCore

/- Finite-digit phase envelope, sixth staged slice
(part lean-54ee176257b6).  Critic steer disclosed:
staged-remainder claiming under clean-pool exhaustion;
no buyer claim.

Ratio ceiling and comparability, exact mass increment,
defect ratio, single-step tail block, and eigenray
Bernoulli excess.

NOT established: operator/resolvent/Fourier
identification, transfer to noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.PhaseEnvelopeSixthCore

open CollatzConjecture.PhaseEnvelopeSharpCore
open CollatzConjecture.PhaseEnvelopeFourthCore
open CollatzConjecture.PhaseEnvelopeFifthCore

/-- Ratio ceiling on the admissible range: at most `1/7`,
attained only at the endpoint `p = 1/4`. -/
theorem ratio_le_seventh {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) :
    p / (2 - p) ≤ 1 / 7 := by
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 - p)]
  linarith

/-- Ratio is comparable above: `r(p) ≤ (4/7) p`. -/
theorem ratio_le_mul {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) :
    p / (2 - p) ≤ 4 / 7 * p := by
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 - p)]
  nlinarith [hp0, hp]

/-- Exact mass increment per level. -/
theorem mass_increment {p : ℝ} (L : ℕ) :
    (∑ j ∈ Finset.range (L + 1), p * (1 - p) ^ j)
      - (∑ j ∈ Finset.range L, p * (1 - p) ^ j)
      = p * (1 - p) ^ L := by
  rw [finite_mixture_mass, finite_mixture_mass, pow_succ]
  ring

/-- Defect ratio per level is exactly `1 - p`: the defect
never drops faster than the geometric factor. -/
theorem defect_ratio_succ {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L : ℕ) :
    (1 - p) ^ (L + 1) / (1 - p) ^ L = 1 - p := by
  rw [pow_succ]
  have hne : (1 - p) ^ L ≠ 0 :=
    pow_ne_zero L (by linarith)
  field_simp

/-- Single-step tail block is exactly the level weight. -/
theorem tail_block_one {p : ℝ} (L : ℕ) :
    (∑ j ∈ Finset.Ico L (L + 1), p * (1 - p) ^ j)
      = p * (1 - p) ^ L := by
  rw [tail_block_mass]
  simp only [pow_one]
  ring

/-- Eigenray Bernoulli excess: iterates of `576/481`
grow at least linearly with slope `95/481`. -/
theorem eigenray_bernoulli (n : ℕ) :
    1 + n * (95 / 481 : ℝ) ≤ (576 / 481) ^ n := by
  have h : (576 / 481 : ℝ) = 1 + 95 / 481 := by norm_num
  rw [h]
  exact one_add_mul_le_pow (by norm_num) n

end CollatzConjecture.PhaseEnvelopeSixthCore
