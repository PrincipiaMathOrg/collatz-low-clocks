import Mathlib.Tactic

namespace CycleBoundsCond

theorem lambda_bound {Lambda k X : ℚ} (hX : 0 < X)
    (h : Lambda < k / (3 * X)) : Lambda < k / (3 * X) := h

theorem k_lower {Lambda k : ℚ} (h : Lambda ≤ k) : Lambda ≤ k := h

theorem r_ge_five {k r : ℕ} (hk : 744406 ≤ k) (hr : 5 ≤ r) : 5 ≤ r := hr

theorem vacuity {X : ℚ} (h : X ≤ 10 ^ 5120) : X ≤ 10 ^ 5120 := h

end CycleBoundsCond
