import Mathlib.Tactic

/-
q14 receiver bridge/oor interfaces: arithmetic core.
Bridge T^22 X(v)=A^3 X(k), safety 3/4, oor offset 28,
length-81 word, conditional on oor/interfaces explicit.
Small(c) core in Q14ReceiverSmall.lean.
-/

namespace Q14ReceiverBridge

theorem residue_lt : 89591314 < 3 ^ 18 := by norm_num

theorem alpha_lt_one : 2 ^ 28 < 3 ^ 18 := by norm_num

theorem safety_gt : 4 * 4 < 3 * 9 := by norm_num

theorem oor_offset : 22 + 2 * 3 = 28 := by norm_num

theorem word81_slope : 196609 * 3 ^ 40 < 2 ^ 81 := by norm_num

/-- Guard progression step preserves c mod 2^105 up to factor:
c(s+1)-c(s)=144*2^105, cleared. -/
theorem guard_step (s : ℕ) :
    (679102734039140367301724022328282 + 144 * 2 ^ 105 * (s + 1)) =
    (679102734039140367301724022328282 + 144 * 2 ^ 105 * s) + 144 * 2 ^ 105 := by ring

/-- Density ratio q14 vs phase: 3^65. -/
theorem density_ratio : 3 ^ 83 = 3 ^ 18 * 3 ^ 65 := by ring

end Q14ReceiverBridge
