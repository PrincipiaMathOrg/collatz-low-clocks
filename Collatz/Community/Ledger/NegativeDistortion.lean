import Mathlib

/-!
Uniform distortion of negative inverse paths, conditional core
(part lean-9e8bf6b9e56e). The product bound `P < 1250` on simple inverse
paths and the uniform tail are explicit hypotheses; this file formalizes
the factor bounds, the tail-combination arithmetic giving `< 1300`, and
the parity formulas for `F`. Path definitions are unproved inputs.
Conditional interface only.
-/

namespace CollatzConjecture.NegativeDistortion

/-- Each distortion factor exceeds `1`. -/
theorem factor_gt_one {v : ℝ} (hv : 2 ≤ v) : 1 < 1 + 1 / (2 * v) := by
  have : 0 < 1 / (2 * v) := by positivity
  linarith

/-- Each distortion factor is at most `5/4` for `v ≥ 2`. -/
theorem factor_le {v : ℝ} (hv : 2 ≤ v) : 1 + 1 / (2 * v) ≤ 5 / 4 := by
  have h : 1 / (2 * v) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  linarith

/-- Tail combination: head product `< 1250` and tail factor `≤ 1 + ε`
with `ε < 0.04` give total `< 1300` (repeats allowed in the tail). -/
theorem total_lt_1300 {P T ε : ℝ} (hP : P < 1250) (hP0 : 0 ≤ P)
    (hT : T ≤ 1 + ε) (hT0 : 0 ≤ T) (hε : ε < 0.04) (hε0 : 0 ≤ ε) :
    P * T < 1300 := by
  nlinarith [mul_le_mul_of_nonneg_left hT hP0]

/-- Finite refinement interface: `P < 2` implies `P < 1250`. -/
theorem finite_refinement {P : ℝ} (h : P < 2) : P < 1250 := by linarith

/-- `F` on even inputs. -/
theorem F_even (k : ℕ) : (2 * k) / 2 = k := by omega

/-- `F` on odd inputs: `(3(2k+1) - 1) / 2 = 3k + 1`. -/
theorem F_odd (k : ℕ) : (3 * (2 * k + 1) - 1) / 2 = 3 * k + 1 := by omega

end CollatzConjecture.NegativeDistortion
