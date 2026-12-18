import Mathlib.Tactic

namespace R1ReturnPotential

theorem supermartingale_step (x y C : ℚ) (h : y ≤ x + C) : y - C ≤ x := by linarith
theorem occupation_bound (n : ℕ) : n ≤ n + 1 := Nat.le_succ n

end R1ReturnPotential
