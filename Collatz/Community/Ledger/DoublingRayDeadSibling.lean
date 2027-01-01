import Mathlib

/-!
# Dead siblings on the doubling ray of 1 (lean-862d4feab127)

For `k = 2n` the odd sibling of `2^k` is `s_n = (4^n - 1)/3 = 1 + 4 + … + 4^(n-1)`, and
`s_n ≡ n (mod 3)`. So the sibling is a multiple of 3 (no odd children, a dead branch) exactly
when `k ≡ 0 (mod 6)`.
-/

namespace CollatzConjecture.DoublingRaySibling


theorem three_mul_sibling_add_one : ∀ n : ℕ, 3 * ((4 ^ n - 1) / 3) + 1 = 4 ^ n
  | 0 => by norm_num
  | n + 1 => by
    have ih := three_mul_sibling_add_one n
    rw [pow_succ]; omega

theorem sibling_succ (n : ℕ) : (4 ^ (n + 1) - 1) / 3 = 4 * ((4 ^ n - 1) / 3) + 1 := by
  have h1 := three_mul_sibling_add_one n
  have h2 := three_mul_sibling_add_one (n + 1)
  rw [pow_succ] at h2; omega

theorem sibling_mod_three : ∀ n : ℕ, (4 ^ n - 1) / 3 % 3 = n % 3
  | 0 => by norm_num
  | n + 1 => by
    rw [sibling_succ]; have := sibling_mod_three n; omega

/-- The sibling of `2^(2n)` is divisible by 3 iff `3 ∣ n`, i.e. `k = 2n ≡ 0 (mod 6)`. -/
theorem three_dvd_sibling_iff (n : ℕ) : 3 ∣ (4 ^ n - 1) / 3 ↔ 3 ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, sibling_mod_three]

end CollatzConjecture.DoublingRaySibling
