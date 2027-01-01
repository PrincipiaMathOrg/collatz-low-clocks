import Mathlib

/-!
# Cycles of length one

If `3 x + 1 = 2^e x` then `x = 1` and `e = 2`: the only fixed point of the accelerated odd map
`x ↦ (3x+1)/2^(v_2(3x+1))` is `1`.
-/

namespace CollatzConjecture.CycleLengthOne

theorem fixed {x e : ℕ} (h : 3 * x + 1 = 2 ^ e * x) : x = 1 ∧ e = 2 := by
  rcases e with _ | _ | _ | e
  · simp at h; omega
  · simp at h; omega
  · norm_num at h; omega
  · have h8 : 2 ^ (e + 1 + 1 + 1) * x = 8 * (2 ^ e * x) := by ring
    have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have : x ≤ 2 ^ e * x := Nat.le_mul_of_pos_left x h1
    omega

end CollatzConjecture.CycleLengthOne
