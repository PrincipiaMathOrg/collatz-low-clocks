import Mathlib

/-!
# Depth-8480 cofinal class: CRT and phase arithmetic (n-06406a596f, source n-803b2686c8)

Finite and modular arithmetic only, kernel-checked:

* `w0 = 38906195314354050753` is odd, `M = 67390312367240773632 = 2^31 · 31381059609`,
  `4^4240 · w0 ≡ 8938342107 (mod 31381059609)` and `3^4240 · w0 ≡ 862836737 (mod 2^31)`;
* for all `t`, `2048 ∣ 243·(421307 + 2^20 t) − 129` with quotient `49989 + 124416 t`;
* with `z = 97 + 243 t`: `d = 9874 + 15552 z = 1518418 + 3779136 t`;
* for all `z`, `d = 9874 + 15552 z` has `d ≡ 82 (mod 576)`, `d ≡ 1 (mod 9)`,
  `64 ∤ 46 + 162·(34 + 54 z)`, `128 ∤ 56 + 216·(34 + 54 z)`, `3d − 278 ≡ 32 (mod 64)`;
* `9 · 2^352 · 3^4240 ≤ 32 · 4^4240`.

Chart clocks `T^8538`, the wallet margin and the Live/old/Supports/NewPurchase wrapper are not
claimed here.
-/

namespace CollatzConjecture.CofinalDepth8480Arithmetic

/-- The cofinal parameter. -/
def w0 : ℕ := 38906195314354050753

theorem w0_facts : w0 % 2 = 1 ∧ (67390312367240773632 : ℕ) = 2 ^ 31 * 31381059609 ∧
    4 ^ 4240 * w0 % 31381059609 = 8938342107 ∧ 3 ^ 4240 * w0 % 2 ^ 31 = 862836737 := by
  unfold w0
  decide +kernel

theorem phase_div (t : ℕ) :
    243 * (421307 + 2 ^ 20 * t) - 129 = 2048 * (49989 + 124416 * t) := by
  rw [show (2 : ℕ) ^ 20 = 1048576 by norm_num]
  omega

theorem phase_quot (t : ℕ) : (243 * (421307 + 2 ^ 20 * t) - 129) / 2048 = 49989 + 124416 * t := by
  rw [phase_div]
  exact Nat.mul_div_cancel_left _ (by norm_num)

theorem d_of_t (t : ℕ) : 9874 + 15552 * (97 + 243 * t) = 1518418 + 3779136 * t := by ring

theorem d_facts (z : ℕ) :
    (9874 + 15552 * z) % 576 = 82 ∧ (9874 + 15552 * z) % 9 = 1 ∧
      (46 + 162 * (34 + 54 * z)) % 64 ≠ 0 ∧ (56 + 216 * (34 + 54 * z)) % 128 ≠ 0 ∧
      (3 * (9874 + 15552 * z) - 278) % 64 = 32 := by
  omega

theorem price_le : 9 * 2 ^ 352 * 3 ^ 4240 ≤ 32 * 4 ^ 4240 := by
  decide +kernel

end CollatzConjecture.CofinalDepth8480Arithmetic
