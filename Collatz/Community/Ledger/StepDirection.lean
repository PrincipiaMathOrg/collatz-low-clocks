import Mathlib

/-!
# Direction of an odd-to-odd step

With `3x + 1 = 2^e y` and `x > 1`: `e = 1 → x < y` and `2 ≤ e → y < x`.
So in a cycle the ascents are exactly the states with `e = 1` (`x ≡ 3 mod 4`) and the
descents those with `e ≥ 2` (`x ≡ 1 mod 4`).
-/

namespace CollatzConjecture.StepDirection

theorem ascent {x y e : ℕ} (h : 3 * x + 1 = 2 ^ e * y) (he : e = 1) : x < y := by
  subst he; rw [pow_one] at h; omega

theorem descent {x y e : ℕ} (hx : 1 < x) (h : 3 * x + 1 = 2 ^ e * y) (he : 2 ≤ e) :
    y < x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  have h4 : 4 * y ≤ 2 ^ (2 + k) * y := by
    apply Nat.mul_le_mul_right
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem ascent_iff {x y e : ℕ} (hx : 1 < x) (hxo : x % 2 = 1) (hy : y % 2 = 1) (h : 3 * x + 1 = 2 ^ e * y) :
    x < y ↔ e = 1 := by
  constructor
  · intro hlt
    rcases Nat.lt_or_ge e 2 with h2 | h2
    · interval_cases e
      · simp at h; omega
      · rfl
    · exact absurd (descent hx h h2) (by omega)
  · exact ascent h

end CollatzConjecture.StepDirection
