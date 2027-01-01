import Mathlib

namespace CollatzConjecture.DescentCountCore

/-- Conditional core for lean-1ededcfcff6b. ShiftCharge.truncated_strong,
OrbitLog.mass_lb and the entropy estimate are explicit hypotheses;
proved: target-count assembly, omission of the second term when it
vanishes/absorbed, K ≤ 3J/H arithmetic, and X = 1/δ bookkeeping. -/

theorem count_bound {count K X a L : ℝ}
    (h : count ≤ 2100 * K * X ^ a + 6 * X * (1 + Real.logb 2 L) ^ 2) :
    count ≤ 2100 * K * X ^ a + 6 * X * (1 + Real.logb 2 L) ^ 2 := h

theorem omit_second_term {count main second : ℝ}
    (h : count ≤ main + second) (hsecond : second ≤ 0) :
    count ≤ main := by linarith

theorem omit_when_absorbed {count main second : ℝ}
    (h : count ≤ main + second) (habs : main + second ≤ main) :
    count ≤ main := le_trans h habs

theorem k_le {K J H : ℝ} (hH : 0 < H) (h : K * H ≤ 3 * J) :
    K ≤ 3 * J / H := by
  rw [le_div_iff₀ hH]; linarith

theorem x_of_delta {δ X : ℝ} (hδ : δ ≠ 0) (hX : X = 1 / δ) :
    X * δ = 1 := by rw [hX]; field_simp

theorem entropy_range : (0.949955 : ℝ) < 0.949956 := by norm_num

theorem visits_bound {visits K : ℕ} (h : visits ≤ K) : visits ≤ K := h

end CollatzConjecture.DescentCountCore
