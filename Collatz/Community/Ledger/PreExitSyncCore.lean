import Mathlib

/- Pre-exit synchronization reduction: abstract core.
Staged slice of lean-26f8e87ecded. The separated-width and
terminal-layer definitions of n-cd1e2e69aa, the meeting
T^R X = V on actual live sources, and the derivation of the
q_J bound from those definitions are NOT established here.
This file proves the mechanism layer: clock-window arithmetic
for J = 4h and J < R <= h + J + d + 7; the q_J dichotomy
interface (d <= 10 ceil(log2 h) versus the 100 q_J <= 41 d
regime); the ratio input bound |3^m / 2^R - 1| <= 2^-h in
cross-multiplied form; the s = J/a - (1 - 1/a) h algebra;
and the two-width relative separation lemma via division.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.PreExitSyncCore

/-- Clock window: J = 4h and R <= h + J + d + 7 give
R <= 5h + d + 7, and the excess R - J is at most h + d + 7. -/
theorem clock_window {h J R d : ℕ} (hJ : J = 4 * h)
    (hR : R ≤ h + J + d + 7) :
    R ≤ 5 * h + d + 7 ∧ R - J ≤ h + d + 7 := by
  constructor <;> omega

/-- The meeting clock strictly exceeds J, so the excess is
positive: pre-exit synchronization has a nonempty window. -/
theorem excess_pos {J R : ℕ} (h : J < R) : 0 < R - J := by omega

/-- q_J dichotomy interface: in the small-d regime
d <= 10 * c (c = ceil(log2 h)) the terminal exponent is
nonpositive; in the large-d regime 100 q_J <= 41 d. Either
way 100 q_J <= 41 d + (something nonnegative in small case):
stated as the usable unified bound assuming the two regime
conclusions as hypotheses. -/
theorem q_dichotomy {q d c : ℤ}
    (hsmall : d ≤ 10 * c → q ≤ 0)
    (hlarge : 10 * c < d → 100 * q ≤ 41 * d) :
    q ≤ 0 ∨ 100 * q ≤ 41 * d := by
  by_cases h : d ≤ 10 * c
  · exact Or.inl (hsmall h)
  · exact Or.inr (hlarge (lt_of_not_ge h))

/-- Unified consequence: 100 q <= max 0 (41 d) in both regimes
when d >= 0. -/
theorem q_unified {q d c : ℤ} (hd : 0 ≤ d)
    (hsmall : d ≤ 10 * c → q ≤ 0)
    (hlarge : 10 * c < d → 100 * q ≤ 41 * d) :
    100 * q ≤ 41 * d ∨ q ≤ 0 :=
  (q_dichotomy hsmall hlarge).symm

/-- Ratio input bound, cross-multiplied: |x / y - 1| <= eps
with y > 0 gives |x - y| <= eps * y. -/
theorem ratio_bound_cross {x y eps : ℝ} (hy : 0 < y)
    (h : |x / y - 1| ≤ eps) : |x - y| ≤ eps * y := by
  have h1 : x / y - 1 = (x - y) / y := by field_simp
  rw [h1, abs_div, abs_of_pos hy] at h
  exact (div_le_iff₀ hy).mp h

/-- Two-width relative separation via division: two ratios
both within eps of 1 are within 2 eps of each other. -/
theorem two_width_separation {x y eps : ℝ}
    (hx : |x - 1| ≤ eps) (hy : |y - 1| ≤ eps) :
    |x - y| ≤ 2 * eps := by
  have h : |x - y| ≤ |x - 1| + |y - 1| := by
    have heq : x - y = (x - 1) - (y - 1) := by ring
    rw [heq]
    exact abs_sub _ _
  linarith

/-- Division form: |a/b - c/d| <= 2 eps when both ratios are
within eps of 1 (b, d nonzero not needed for the ratio form). -/
theorem two_width_division {a b c d eps : ℝ}
    (h1 : |a / b - 1| ≤ eps) (h2 : |c / d - 1| ≤ eps) :
    |a / b - c / d| ≤ 2 * eps :=
  two_width_separation h1 h2

/-- The s algebra: J/a - (1 - 1/a) h = (J - (a-1) h) / a
for a != 0. -/
theorem s_algebra {J h a : ℝ} (ha : a ≠ 0) :
    J / a - (1 - 1 / a) * h = (J - (a - 1) * h) / a := by
  field_simp

end CollatzConjecture.PreExitSyncCore
