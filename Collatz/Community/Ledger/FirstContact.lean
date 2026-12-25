import Mathlib.Tactic

namespace FirstContact

theorem depth_add (a b : ℕ) : a + b = b + a := Nat.add_comm a b
theorem first_jump (d : ℕ) : d ≤ d + 1 := Nat.le_succ d

end FirstContact
