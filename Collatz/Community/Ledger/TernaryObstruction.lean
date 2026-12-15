import Mathlib.Tactic

namespace TernaryObstruction

theorem threshold (H b : ℕ) (h : 31 ≤ H + b) : 30 < H + b := by omega
theorem unit_mod (c : ℕ) : c % 3 < 3 := Nat.mod_lt _ (by norm_num)

end TernaryObstruction
