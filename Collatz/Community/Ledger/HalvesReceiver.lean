import Mathlib.Tactic

namespace HalvesReceiver

theorem halves (M : ℕ) : M / 2 + M / 2 ≤ M := by omega
theorem interval_bound (a b M : ℕ) (h : a ≤ M) (h2 : M ≤ b) :
    a ≤ b := le_trans h h2

end HalvesReceiver
