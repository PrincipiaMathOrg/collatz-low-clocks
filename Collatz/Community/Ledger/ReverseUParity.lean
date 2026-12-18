import Mathlib.Tactic

namespace ReverseUParity

theorem envelope (N2 E : ℕ) : N2 + 2 * E ≥ N2 := by omega
theorem parity_escape (u : ℕ) : u % 2 < 2 := Nat.mod_lt _ (by norm_num)

end ReverseUParity
