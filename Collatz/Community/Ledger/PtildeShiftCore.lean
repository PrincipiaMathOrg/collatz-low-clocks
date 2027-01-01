import Mathlib.Tactic

namespace PtildeShiftCore

theorem shift_period (o m : ℕ) : (o + 8192 * m) % 8192 = o % 8192 := by
  rw [Nat.add_mul_mod_self_left]
theorem u_form (c m : ℕ) : (1 + 32768 * c) ^ m ≥ 1 :=
  Nat.one_le_pow m _ (by omega)

end PtildeShiftCore
