import Mathlib
import Collatz.Community.Ledger.FirstRunValuation

/-!
# Run-to-run recursion

With `x 0 + 1 = 2^t b` (`b` odd, `t ≥ 1`) and `e (t-1) = 1 + D` (the excess `D ≥ 1` at the end
of the first run, `FirstRunValuation.run_end_count`):
`2^D (x_t + 1) = 3^t b + (2^D - 1)`.
Writing `x_t + 1 = 2^(t') b'` this is Rossi's recursion
`2^(D + t') b' = 3^t b + C` with `C = 2^D - 1` (n-5f80078fa9 §4, there divided by `g`).
-/

namespace CollatzConjecture.RunRecursion

theorem run_recursion {x e : ℕ → ℕ} {t b D : ℕ}
    (h : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1) (hodd : ∀ i, x i % 2 = 1)
    (hb : b % 2 = 1) (h0 : x 0 + 1 = 2 ^ t * b) (ht : 1 ≤ t) (hD : e (t - 1) = 1 + D) :
    2 ^ D * (x t + 1) = 3 ^ t * b + (2 ^ D - 1) := by
  have hx := (FirstRunValuation.first_run h hodd hb h0 (t - 1) (by omega)).1
  rw [show t - (t - 1) = 1 by omega, pow_one] at hx
  have hx' := h (t - 1)
  rw [show t - 1 + 1 = t by omega, hD, pow_add, pow_one] at hx'
  have h3 : 3 ^ t = 3 * 3 ^ (t - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hD1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  -- 2 * 2^D * x_t = 3 x_{t-1} + 1 = 3 (2·3^{t-1} b) - 2 = 2 (3^t b - 1)
  have e1 : 2 * (2 ^ D * x t) = 2 * (3 ^ t * b - 1) := by
    have : 3 * (x (t - 1) + 1) = 2 * (3 ^ t * b) := by rw [hx, h3]; ring
    have hpos : 0 < 3 ^ t * b := Nat.mul_pos (by positivity) (by omega)
    rw [← mul_assoc, hx']
    omega
  have e2 : 2 ^ D * x t = 3 ^ t * b - 1 := by omega
  have hpos : 0 < 3 ^ t * b := Nat.mul_pos (by positivity) (by omega)
  rw [mul_add, mul_one, e2]
  omega

end CollatzConjecture.RunRecursion
