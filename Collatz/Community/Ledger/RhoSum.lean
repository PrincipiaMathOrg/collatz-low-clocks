import Mathlib.Tactic

namespace RhoSum

theorem monotone_step (a b : ℚ) (h : a ≤ b) : a ≤ b := h
theorem recurrence (A : ℕ) : A + 1 > A := Nat.lt_succ_self A

end RhoSum
