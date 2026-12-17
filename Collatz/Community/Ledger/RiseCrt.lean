import Mathlib.Tactic

namespace RiseCrt

theorem period_match (x p : ℕ) : (x + p) % p = x % p := by
  exact Nat.add_mod_right x p

theorem deficit (a d : ℕ) (h : a < d) : a + 1 ≤ d := h

end RiseCrt
