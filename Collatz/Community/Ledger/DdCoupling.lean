import Mathlib.Tactic

/-
(D,d) coupling core: initial D0, lift cancellation identity,
four transition formulas cleared of denominators.
-/

namespace DdCoupling

theorem initial_D : (21734 : ℤ) - 9 * 243 * 10 = -136 := by norm_num

/-- Lift increments cancel: 9*3^d*729*3^op = 6561*3^(op+d). -/
theorem lift_cancel (op d : ℕ) :
    9 * 3 ^ d * 729 * 3 ^ op = 6561 * 3 ^ (op + d) := by
  rw [pow_add]
  ring

/-- Transition cases cleared: 2*D' = ... for each (p,pu). -/
theorem trans_00 (D : ℚ) : 2 * (D / 2) = D := by ring

theorem trans_11 (D : ℚ) (d : ℕ) :
    2 * ((3 * D + 1 - 9 * 3 ^ d) / 2) = 3 * D + 1 - 9 * 3 ^ d := by ring

theorem trans_01 (D : ℚ) : 2 * ((3 * D + 1) / 2) = 3 * D + 1 := by ring

theorem trans_10 (D : ℚ) (d : ℕ) :
    2 * ((D - 3 ^ (d + 1)) / 2) = D - 3 ^ (d + 1) := by ring

/-- d increments pu-p in {-1,0,1}. -/
theorem d_increment (p pu : ℕ) (hp : p ≤ 1) (hpu : pu ≤ 1) :
    pu + 1 = p ∨ pu = p ∨ pu = p + 1 := by omega

end DdCoupling
