import Mathlib.Tactic

namespace PencilCrt

theorem progression_period (x p : ℕ) : (x + p) % p = x % p := Nat.add_mod_right x p
theorem price_branch (a b : ℕ) (h : a ≤ b) : a ≤ b := h

end PencilCrt
