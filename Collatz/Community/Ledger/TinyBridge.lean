import Mathlib.Tactic

namespace TinyBridge

theorem address_mod (x : ℕ) : x % 36 < 36 := Nat.mod_lt _ (by norm_num)
theorem cancellation (a b : ℕ) (h : a + 36 = b + 36) : a = b := by omega

end TinyBridge
