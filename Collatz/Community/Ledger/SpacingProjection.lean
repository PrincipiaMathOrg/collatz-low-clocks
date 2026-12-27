import Mathlib

/-!
Spacing/projection bounds conditional core (part lean-7f5cae449a88).
The S-adic Subspace Theorem input and the core spacing statement are
explicit hypotheses (no axiom). This file formalizes the contrapositive
spacing exclusion and the depth-ratio arithmetic interface. Definitions
of Fits buyers, legal stopped prefixes and the entropy split are
unproved inputs. Conditional interface only.
-/

namespace CollatzConjecture.SpacingProjection

/-- Core spacing statement as an explicit hypothesis, contrapositive form:
a buyer below the spacing threshold cannot satisfy the Diophantine
inequality. -/
theorem spacing_exclusion {M i H P : ℕ} {u v : ℤ} {c η : ℝ}
    (hspacing : ∀ (u v : ℤ), 0 < u → u < 3 ^ M →
      |(2 : ℝ) ^ (H + P) * u - 3 ^ i * v| ≤ c * M * 2 ^ P →
      (3 : ℝ) ^ M * Real.exp (-η * M) ≤ u)
    (hu : 0 < u) (huM : u < 3 ^ M)
    (hsmall : (u : ℝ) < (3 : ℝ) ^ M * Real.exp (-η * M)) :
    ¬ |(2 : ℝ) ^ (H + P) * u - 3 ^ i * v| ≤ c * M * 2 ^ P := by
  intro hle
  exact not_lt_of_ge (hspacing u v hu huM hle) hsmall

/-- Depth-ratio bound interface: covered depth at most the stated
fraction of `N`, which is a strict fraction. -/
theorem depth_ratio_lt {covered N : ℝ} (hN : 0 < N)
    (h : covered ≤ 0.935432353 * N) : covered < N := by
  nlinarith

/-- Counting bound monotonicity: an `exp` upper bound with a smaller
exponent implies the larger-exponent bound. -/
theorem count_bound_mono {count h M eps : ℝ} (hM : 0 ≤ M) (heps : eps ≤ 1)
    (hcount : count ≤ Real.exp ((h + eps) * M)) :
    count ≤ Real.exp ((h + 1) * M) := by
  refine le_trans hcount (Real.exp_le_exp.mpr ?_)
  nlinarith

/-- The `C = 1.1` range endpoint exceeds the start for positive `M`. -/
theorem range_endpoint_gt {M : ℝ} (hM : 0 < M) : M < 1.1 * M := by
  nlinarith

end CollatzConjecture.SpacingProjection
