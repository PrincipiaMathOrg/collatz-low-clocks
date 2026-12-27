import Mathlib

/-!
# Zero-sleeve pair identity (arithmetic core)

For `m ≥ 1`, the two consecutive zero-sleeve exponents `2m` and `2m+1`
have opposite 2-adic behaviour at `1 - 3^l`:

* `v₂(1 - 3^(2m+1)) = 1`, stated in exact divisibility form for the
  natural number `3^(2m+1) - 1` (the absolute value of `1 - 3^(2m+1)`):
  `2 ∣ 3^(2m+1) - 1` and `¬ 4 ∣ 3^(2m+1) - 1`;
* `v₂(1 - 3^(2m)) ≥ 3`, stated as `8 ∣ 3^(2m) - 1` with
  `3^(2m) - 1 ≠ 0`, so in particular `(1 - 3^(2m)) / 4` is an exact
  integer quotient.

This is the exact arithmetic core of the zero-sleeve pair identity
`h_{2m+1} = h_{2m}`, `n_{2m+1} = n_{2m}`: the even member reaches the
state `((1 - 3^(2m))/4, 2m)` with an integral first coordinate, while
the odd member is divisible by `2` exactly once. The `h`/`n`/state
notation itself is not defined in the delegating part, so only this
arithmetic content is formalized here; no endpoint conclusion is claimed.
-/

namespace CollatzConjecture.ZeroSleevePairIdentity

/-- `9^m ≡ 1 [MOD 8]`, the only congruence input. -/
theorem nine_pow_mod_eight (m : ℕ) : 9 ^ m % 8 = 1 := by
  have h : 9 ^ m ≡ 1 [MOD 8] := by
    simpa using Nat.ModEq.pow m (by decide : (9 : ℕ) ≡ 1 [MOD 8])
  exact h

/-- `3^(2m) = 9^m`. -/
theorem three_pow_two_mul (m : ℕ) : 3 ^ (2 * m) = 9 ^ m := by
  rw [pow_mul]
  norm_num

/-- `8 ∣ 3^(2m) - 1` for every `m` (for `m = 0` both sides are `0`). -/
theorem eight_dvd_three_pow_two_mul_sub_one (m : ℕ) :
    8 ∣ 3 ^ (2 * m) - 1 := by
  rw [three_pow_two_mul]
  have hmod := nine_pow_mod_eight m
  have hpos : 1 ≤ 9 ^ m := Nat.one_le_pow m 9 (by norm_num)
  exact ⟨(9 ^ m - 1) / 8, by omega⟩

/-- `v₂(3^(2m) - 1) ≥ 3` for `m ≥ 1`, in exact divisibility form:
`8 ∣ 3^(2m) - 1` and `3^(2m) - 1 ≠ 0`. -/
theorem eight_dvd_and_ne_zero_three_pow_two_mul_sub_one
    (m : ℕ) (hm : 1 ≤ m) :
    8 ∣ 3 ^ (2 * m) - 1 ∧ 3 ^ (2 * m) - 1 ≠ 0 := by
  refine ⟨eight_dvd_three_pow_two_mul_sub_one m, ?_⟩
  have h : 3 ^ (2 * 1) ≤ 3 ^ (2 * m) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- `v₂(3^(2m+1) - 1) = 1` for every `m`, in exact divisibility form:
`2 ∣ 3^(2m+1) - 1` but `¬ 4 ∣ 3^(2m+1) - 1`, since
`3^(2m+1) - 1 = 3·9^m - 1 ≡ 2 [MOD 4]`. -/
theorem two_dvd_not_four_dvd_three_pow_two_mul_add_one_sub_one (m : ℕ) :
    2 ∣ 3 ^ (2 * m + 1) - 1 ∧ ¬ 4 ∣ 3 ^ (2 * m + 1) - 1 := by
  have hdecomp : 3 ^ (2 * m + 1) = 3 * 9 ^ m := by
    rw [pow_succ, three_pow_two_mul]
    ring
  have hmod := nine_pow_mod_eight m
  have hpos : 1 ≤ 9 ^ m := Nat.one_le_pow m 9 (by norm_num)
  constructor
  · exact ⟨(3 * 9 ^ m - 1) / 2, by omega⟩
  · rintro ⟨k, hk⟩
    omega

/-- The even member's first coordinate is an exact integer:
there is a natural `q` with `3^(2m) = 4q + 1` and
`(1 - 3^(2m)) / 4 = -q` in `ℤ`. -/
theorem one_sub_three_pow_two_mul_div_four (m : ℕ) :
    ∃ q : ℕ, 3 ^ (2 * m) = 4 * q + 1 ∧
      (1 - (3 : ℤ) ^ (2 * m)) / 4 = -(q : ℤ) := by
  obtain ⟨k, hk⟩ := eight_dvd_three_pow_two_mul_sub_one m
  have hpos : 1 ≤ 3 ^ (2 * m) := Nat.one_le_pow (2 * m) 3 (by norm_num)
  refine ⟨2 * k, by omega, ?_⟩
  have hcast : (3 : ℤ) ^ (2 * m) = 4 * (2 * k : ℕ) + 1 := by
    exact_mod_cast (by omega : 3 ^ (2 * m) = 4 * (2 * k) + 1)
  rw [hcast]
  push_cast
  omega

/-- The zero-sleeve pair identity, arithmetic core, packaged:
for `m ≥ 1`, `v₂(1 - 3^(2m+1)) = 1`, `v₂(1 - 3^(2m)) ≥ 3`, and
`(1 - 3^(2m))/4` is an exact integer quotient. -/
theorem zero_sleeve_pair_identity (m : ℕ) (hm : 1 ≤ m) :
    (2 ∣ 3 ^ (2 * m + 1) - 1 ∧ ¬ 4 ∣ 3 ^ (2 * m + 1) - 1) ∧
    (8 ∣ 3 ^ (2 * m) - 1 ∧ 3 ^ (2 * m) - 1 ≠ 0) ∧
    ∃ q : ℕ, 3 ^ (2 * m) = 4 * q + 1 ∧
      (1 - (3 : ℤ) ^ (2 * m)) / 4 = -(q : ℤ) :=
  ⟨two_dvd_not_four_dvd_three_pow_two_mul_add_one_sub_one m,
   eight_dvd_and_ne_zero_three_pow_two_mul_sub_one m hm,
   one_sub_three_pow_two_mul_div_four m⟩

end CollatzConjecture.ZeroSleevePairIdentity
