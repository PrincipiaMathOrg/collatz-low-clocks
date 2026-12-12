import Mathlib

/-!
# Exact arithmetic of the 9013 exponent family (n-c0bca94b4a)

For `J = 1238169 + 3188646 t`, `X = 2^(J+1)`: the order of 2 modulo `3^14` is exactly
`2·3^13 = 3188646` and `v₃(2^3188646 - 1) = 14`, so `X` lies in the fixed cylinder
`X ≡ 3378688 mod 3^14` for every `t` (`cylinder`).  Also: the unfunded helper equation
`59049 c + 8802998 = 8388608 X`, the combined gate/terminal constant
`(216 + (144/196609)^2)·0.001226 < 0.265`, and the one-step `s^-2` identity behind the visit
supersolution.  The measure/density argument of the note itself is not formalized here.
-/

namespace CollatzConjecture.Mersenne9013Constants

/-- `2^(2·3^13) ≡ 1 mod 3^14`. -/
theorem pow_period : 2 ^ 3188646 % 3 ^ 14 = 1 := by decide +kernel

/-- The order of 2 mod `3^14` is exactly `2·3^13 = 3188646`. -/
theorem order_exact : 2 ^ (3188646 / 3) % 3 ^ 14 ≠ 1 ∧ 2 ^ (3188646 / 2) % 3 ^ 14 ≠ 1 := by
  constructor <;> decide +kernel

/-- `v₃(2^3188646 - 1) = 14` exactly: not `≡ 1 mod 3^15`. -/
theorem val_exact : 2 ^ 3188646 % 3 ^ 15 ≠ 1 := by decide +kernel

theorem base_residue : 2 ^ 1238170 % 3 ^ 14 = 3378688 := by decide +kernel

/-- The limiting cylinder: for `J = 1238169 + 3188646 t`, `X = 2^(J+1) ≡ 3378688 mod 3^14`. -/
theorem cylinder (t : ℕ) : 2 ^ (1238169 + 3188646 * t + 1) % 3 ^ 14 = 3378688 := by
  rw [show 1238169 + 3188646 * t + 1 = 1238170 + 3188646 * t by omega, pow_add, pow_mul,
    Nat.mul_mod, Nat.pow_mod (2 ^ 3188646), pow_period, one_pow, base_residue]
  norm_num

/-- The helper equation of the unfunded row: with `3^12 ℓ = 2^19 X - 587093` and
`c = 10 + 144 ℓ`, one has `59049 c + 8802998 = 8388608 X`. -/
theorem helper_equation (X ℓ : ℤ) (h : 3 ^ 12 * ℓ = 2 ^ 19 * X - 587093) :
    59049 * (10 + 144 * ℓ) + 8802998 = 8388608 * X := by
  linear_combination 16 * h

/-- The combined gate/terminal constant: `(216 + (144/196609)^2) · 0.001226 < 0.265`. -/
theorem union_constant :
    (216 + ((144:ℚ)/196609)^2) * (1226/10^6) < 265/1000 := by norm_num

/-- `s^-2` is preserved in expectation by D (`s ↦ 2s`) plus a probability-`1/3` I (`s ↦ 2s/3`). -/
theorem visit_identity (s : ℚ) (hs : s ≠ 0) :
    1/(2*s)^2 + (1/3) * (1/(2*s/3)^2) = 1/s^2 := by
  field_simp; ring

end CollatzConjecture.Mersenne9013Constants
