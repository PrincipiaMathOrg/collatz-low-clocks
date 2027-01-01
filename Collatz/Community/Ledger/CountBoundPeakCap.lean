import Mathlib

/-!
# Halving counts under a peak cap

If `3x + 1 = 2^e y` with `x ≤ P` and `m ≤ y`, then `2^e m ≤ 3P + 1`.
Under `P < 24 m` (`m ≥ 1`) this forces `e ≤ 6`, and for odd `e` (Rossi n-981bf06d26 §3)
`e ∈ {1, 3, 5}`.
-/

namespace CollatzConjecture.CountBoundPeakCap

theorem pow_mul_le {x y e m P : ℕ} (h : 3 * x + 1 = 2 ^ e * y) (hx : x ≤ P) (hy : m ≤ y) :
    2 ^ e * m ≤ 3 * P + 1 := by
  calc 2 ^ e * m ≤ 2 ^ e * y := Nat.mul_le_mul_left _ hy
    _ = 3 * x + 1 := h.symm
    _ ≤ 3 * P + 1 := by omega

theorem le_six {x y e m P : ℕ} (h : 3 * x + 1 = 2 ^ e * y) (hx : x ≤ P) (hy : m ≤ y)
    (hm : 1 ≤ m) (hcap : P < 24 * m) : e ≤ 6 := by
  have h1 := pow_mul_le h hx hy
  by_contra hc
  push Not at hc
  have h2 : 2 ^ 7 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hc
  have : 128 * m ≤ 2 ^ e * m := Nat.mul_le_mul_right _ h2
  omega

theorem odd_mem {x y e m P : ℕ} (h : 3 * x + 1 = 2 ^ e * y) (hx : x ≤ P) (hy : m ≤ y)
    (hm : 1 ≤ m) (hcap : P < 24 * m) (he : e % 2 = 1) : e = 1 ∨ e = 3 ∨ e = 5 := by
  have := le_six h hx hy hm hcap
  omega

end CollatzConjecture.CountBoundPeakCap
