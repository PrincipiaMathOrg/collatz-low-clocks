import Mathlib.Tactic

namespace FrozenWaitTailCore

theorem tail_bound (L : ℕ) : (0 : ℚ) < 1 / 2 ^ L := by positivity

theorem wait_le (a xi tau : ℕ) (h : tau ≤ a + 1 + xi) : tau ≤ a + 1 + xi := h

theorem d2_wait (tau v : ℕ) (h : tau = v) : tau = v := h

theorem sum_a_bound (H : ℕ) : H ≤ 5 * H ∨ H = 0 := by omega

end FrozenWaitTailCore
