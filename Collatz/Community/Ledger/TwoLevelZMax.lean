import Mathlib

/-!
# Two-level cycles: `M ≤ (2^σ - 3)^{-1}` and `z_i ≥ M e^{-Λ}` (part 29, §1)

With `z_i = 2^{-h_i - j/K} x_i`, n-87a4d9ef0f has `2^σ z_{i+1} = 3 z_i + w_i` with forcing
`0 ≤ w_i ≤ 1`. At the maximum `M`, `2^σ M ≤ 3M + 1` (`max_bound`). Following the recurrence
forward from the maximum, each step loses at most the factor `r = 3 / 2^σ ≤ 1`, so every value
within `K` steps is at least `r^K M` (`follow_max`). Since `r^{-K} = 2^S / 3^K = e^Λ`, this is
`z_i ≥ M e^{-Λ}`.
-/

namespace CollatzConjecture.TwoLevelZMax

theorem max_bound {c M z w : ℝ} (hrec : c * M = 3 * z + w) (hz : z ≤ M) (hw : w ≤ 1) :
    (c - 3) * M ≤ 1 := by
  nlinarith

theorem follow_max {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i)
    (h : ∀ i, r * z i ≤ z (i + 1)) (i0 : ℕ) {K : ℕ} :
    ∀ t ≤ K, r ^ K * z i0 ≤ z (i0 + t) := by
  have key : ∀ t, r ^ t * z i0 ≤ z (i0 + t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc r ^ (t + 1) * z i0 = r * (r ^ t * z i0) := by ring
        _ ≤ r * z (i0 + t) := mul_le_mul_of_nonneg_left ih hr0
        _ ≤ z (i0 + t + 1) := h _
        _ = z (i0 + (t + 1)) := by rw [add_assoc]
  intro t ht
  have hp : r ^ K ≤ r ^ t := pow_le_pow_of_le_one hr0 hr1 ht
  calc r ^ K * z i0 ≤ r ^ t * z i0 := mul_le_mul_of_nonneg_right hp (hz i0)
    _ ≤ z (i0 + t) := key t

end CollatzConjecture.TwoLevelZMax
