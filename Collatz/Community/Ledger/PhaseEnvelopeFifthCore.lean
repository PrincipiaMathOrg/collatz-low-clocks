import Mathlib
import Collatz.Community.Ledger.PhaseEnvelopeFourthCore

/- Finite-digit phase envelope, fifth staged slice
(part lean-54ee176257b6).

Exact inversion and stability of the envelope ratio
`r(p) = p / (2 - p)`, uniform mass ceiling at fixed level,
and tail-block domination by the defect.

NOT established: operator/resolvent/Fourier identification,
transfer to noDivergentOrbit/noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.PhaseEnvelopeFifthCore

open CollatzConjecture.PhaseEnvelopeSharpCore
open CollatzConjecture.PhaseEnvelopeFourthCore

/-- Ratio inversion: `p = 2 r / (1 + r)`. -/
theorem ratio_inversion {p : ℝ} (hp : p ≤ 1 / 4) :
    2 * (p / (2 - p)) / (1 + p / (2 - p)) = p := by
  have h2p : (2 - p) ≠ 0 := by linarith
  have h1r : (1 + p / (2 - p)) ≠ 0 := by
    have heq : (1 : ℝ) + p / (2 - p) = 2 / (2 - p) := by
      field_simp
      ring
    rw [heq]
    exact div_ne_zero (by norm_num) h2p
  field_simp
  ring

/-- Ratio is comparable to `p`: `p/2 <= r(p)`. -/
theorem ratio_ge_half {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4) :
    p / 2 ≤ p / (2 - p) := by
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  nlinarith

/-- Exact ratio difference formula. -/
theorem ratio_diff {p q : ℝ} (hp : p ≤ 1 / 4) (hq : q ≤ 1 / 4) :
    p / (2 - p) - q / (2 - q)
      = 2 * (p - q) / ((2 - p) * (2 - q)) := by
  have h2p : (2 - p) ≠ 0 := by linarith
  have h2q : (2 - q) ≠ 0 := by linarith
  field_simp
  ring

/-- Ratio stability: `|r(p)-r(q)| <= |p-q|` on the range,
since `2/((2-p)(2-q)) <= 1` there. -/
theorem ratio_lipschitz {p q : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4)
    (hq0 : 0 < q) (hq : q ≤ 1 / 4) :
    |p / (2 - p) - q / (2 - q)| ≤ |p - q| := by
  rw [ratio_diff hp hq, abs_div, abs_mul]
  have hden : (0:ℝ) < (2 - p) * (2 - q) := mul_pos (by linarith) (by linarith)
  rw [abs_of_pos hden]
  rw [div_le_iff₀ hden]
  have h1 : (2:ℝ) ≤ (2 - p) * (2 - q) := by nlinarith
  have h2 : |(2:ℝ)| * |p - q| = 2 * |p - q| := by norm_num
  rw [h2]
  nlinarith [abs_nonneg (p - q), h1]

/-- Uniform mass ceiling at fixed level: mixture mass is at
most `1 - (3/4)^L` for every admissible `p`. -/
theorem mass_uniform_ceiling {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L : ℕ) :
    (∑ j ∈ Finset.range L, p * (1 - p) ^ j)
      ≤ 1 - (3 / 4 : ℝ) ^ L := by
  rw [finite_mixture_mass]
  have := defect_uniform_lower hp0 hp L
  linarith

/-- Tail-block mass is dominated by the defect at its start. -/
theorem tail_block_le_defect {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 4) (L M : ℕ) :
    (∑ j ∈ Finset.Ico L (L + M), p * (1 - p) ^ j)
      ≤ (1 - p) ^ L := by
  rw [tail_block_mass]
  have h1 : (0:ℝ) ≤ (1 - p) ^ L := le_of_lt (mass_defect_pos hp0 hp L)
  have h2 : (1:ℝ) - (1 - p) ^ M ≤ 1 := by
    have := mass_defect_pos hp0 hp M
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 h1]

end CollatzConjecture.PhaseEnvelopeFifthCore
