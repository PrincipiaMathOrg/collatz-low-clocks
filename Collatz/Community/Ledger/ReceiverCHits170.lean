import Mathlib.Tactic

/-
Receiver C hits170 guard160: arithmetic core (n-60d9e6a6ce).
170 hits o29-31, safety 81/128 > 4/9, Small cert guard160 all,
conditional oor Paid splice.
-/

namespace ReceiverCHits170

theorem hits_total : 1 + (14 + 1 + 1) + (123 + 15 + 13 + 2) = 170 := by
  norm_num

theorem safety_gt : 4 * 128 < 81 * 9 := by norm_num

theorem guard_counts : 149 ≤ 170 ∧ 151 ≤ 170 ∧ 163 ≤ 170 := by
  norm_num

theorem c_mod : 177147 = 3 ^ 11 := by norm_num

end ReceiverCHits170
