import Mathlib

/-! Pole coordinate, upper-mod shift, rectangle-owner CRT density
(delegate lean-fc8c084f13e1), arithmetic core only.

Proved: the pole values `c_d = -d/8` with `8 * c_d = -d`;
`v3 ((9x+8)+1) = v3 (x+1) + 2` for `x+1 ≠ 0` (since
`(9x+8)+1 = 9(x+1)`); the upper residue `9p mod 3^T` is
determined by `p mod 3^(T-2)` for `T ≥ 2`; and the
rectangle-owner density formula
`2^-max(A,10) * 3^-max(T,15)` as an exact rational identity
against the donor modulus `2^10 * 3^15` in the saturated case.
The pole-obstruction DP / Q(B) consumer identification is not
claimed. Nothing here proves Below or Collatz. -/

namespace CollatzConjecture.PoleUpperModDensity

/-- Pole coordinate. -/
def pole (d : ℕ) : ℚ := -(d : ℚ) / 8

theorem pole_mul_eight (d : ℕ) : 8 * pole d = -(d : ℚ) := by
  unfold pole; ring

theorem pole_succ (d : ℕ) : pole (d + 1) = pole d - 1 / 8 := by
  unfold pole; push_cast; ring

/-- `(9x+8)+1 = 9(x+1)`. -/
theorem nine_x_add (x : ℕ) : (9 * x + 8) + 1 = 9 * (x + 1) := by ring

/-- `v3 n`, the exponent of 3 in `n`. -/
def v3 (n : ℕ) : ℕ := n.factorization 3

theorem v3_nine : v3 9 = 2 := by
  unfold v3
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.factorization_pow,
    Finsupp.smul_apply, Nat.Prime.factorization_self (by norm_num)]
  simp

theorem v3_shift (x : ℕ) (hx : x + 1 ≠ 0) :
    v3 ((9 * x + 8) + 1) = v3 (x + 1) + 2 := by
  unfold v3
  rw [nine_x_add, Nat.factorization_mul (by norm_num) hx,
    Finsupp.add_apply]
  have h9 : (9 : ℕ).factorization 3 = 2 := v3_nine
  rw [h9]; omega

/-- Upper residue determined by lower residue: if
`p ≡ q [MOD 3^(T-2)]` and `T ≥ 2`, then `9p ≡ 9q [MOD 3^T]`. -/
theorem upper_mod_determined {p q T : ℕ} (hT : 2 ≤ T)
    (h : p ≡ q [MOD 3 ^ (T - 2)]) :
    9 * p ≡ 9 * q [MOD 3 ^ T] := by
  have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
  have := h.mul_left' (3 ^ 2)
  rw [← pow_add] at this
  have hsum : 2 + (T - 2) = T := by omega
  rw [hsum] at this
  rwa [h9]

/-- Rectangle-owner density, exact rational form. -/
def density (A T : ℕ) : ℚ :=
  (2 : ℚ) ^ (-((max A 10 : ℕ) : ℤ)) * (3 : ℚ) ^ (-((max T 15 : ℕ) : ℤ))

theorem density_saturated {A T : ℕ} (hA : A ≤ 10) (hT : T ≤ 15) :
    density A T = 1 / ((2 : ℚ) ^ 10 * 3 ^ 15) := by
  unfold density
  rw [max_eq_right hA, max_eq_right hT]
  norm_num [zpow_neg, zpow_natCast]

theorem density_mono_A {A T : ℕ} (hA : 10 ≤ A) :
    density (A + 1) T = density A T / 2 := by
  unfold density
  rw [max_eq_left hA, max_eq_left (by omega : 10 ≤ A + 1)]
  rw [show (-((A + 1 : ℕ) : ℤ)) = (-(A : ℤ)) - 1 by push_cast; ring,
    zpow_sub_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

theorem density_mono_T {A T : ℕ} (hT : 15 ≤ T) :
    density A (T + 1) = density A T / 3 := by
  unfold density
  rw [max_eq_left hT, max_eq_left (by omega : 15 ≤ T + 1)]
  rw [show (-((T + 1 : ℕ) : ℤ)) = (-(T : ℤ)) - 1 by push_cast; ring,
    zpow_sub_one₀ (by norm_num : (3 : ℚ) ≠ 0)]
  ring

end CollatzConjecture.PoleUpperModDensity
