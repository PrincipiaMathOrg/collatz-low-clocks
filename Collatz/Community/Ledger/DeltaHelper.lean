import Mathlib.Tactic

namespace DeltaHelper

theorem three_helpers : ([187, 308, 12] : List ℕ).length = 3 := by norm_num
theorem price_bound (p : ℕ) : p ≤ p + 1 := Nat.le_succ p

end DeltaHelper
