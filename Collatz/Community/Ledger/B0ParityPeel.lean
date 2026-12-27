import Mathlib

/-! [lean-c] lean-931f38e75e66 abstract peel: b0 mod3 determines g1 parity
when b1 = 2^g1*b0 - 1 is not divisible by 3, plus g1=6 candidate form.
The mod128 clause requires Odd b0 explicit: 64*b0-1 mod 128 = 63 iff b0 odd
(127 if b0 even). Abstract only; noDivergentOrbit NOT established. -/

namespace CollatzConjecture.B0ParityPeel

theorem two_pow_mod_three_of_even {g : ℕ} (hg : Even g) : 2 ^ g % 3 = 1 := by
  obtain ⟨k, hk⟩ := hg
  have h : (4 : ℕ) ^ k % 3 = 1 := by
    have h4 : (4 : ℕ) % 3 = 1 := by norm_num
    rw [Nat.pow_mod, h4]
    simp
  have hg2 : g = 2 * k := by omega
  have h2 : 2 ^ g = 4 ^ k := by
    rw [hg2, pow_mul]
    norm_num
  rw [h2, h]

theorem two_pow_mod_three_of_odd {g : ℕ} (hg : Odd g) : 2 ^ g % 3 = 2 := by
  obtain ⟨k, hk⟩ := hg
  have h : (4 : ℕ) ^ k % 3 = 1 := by
    have h4 : (4 : ℕ) % 3 = 1 := by norm_num
    rw [Nat.pow_mod, h4]
    simp
  have h2 : 2 ^ g = 2 * 4 ^ k := by
    rw [hk, pow_succ, pow_mul]
    norm_num
    ring
  rw [h2, Nat.mul_mod, h]

theorem odd_g_of_b0_mod_three_eq_one {b0 b1 g : ℕ} (hb0 : 0 < b0)
    (hb1 : b1 = 2 ^ g * b0 - 1) (h3 : ¬ 3 ∣ b1) (hm : b0 % 3 = 1) :
    Odd g := by
  rcases Nat.even_or_odd g with he | ho
  · exfalso
    apply h3
    have hpow : 2 ^ g % 3 = 1 := two_pow_mod_three_of_even he
    have hprod : (2 ^ g * b0) % 3 = 1 := by
      rw [Nat.mul_mod, hpow, hm]
    have hpos : 0 < 2 ^ g * b0 := Nat.mul_pos (pow_pos (by norm_num) g) hb0
    omega
  · exact ho

theorem even_g_of_b0_mod_three_eq_two {b0 b1 g : ℕ} (hb0 : 0 < b0)
    (hb1 : b1 = 2 ^ g * b0 - 1) (h3 : ¬ 3 ∣ b1) (hm : b0 % 3 = 2) :
    Even g := by
  rcases Nat.even_or_odd g with he | ho
  · exact he
  · exfalso
    apply h3
    have hpow : 2 ^ g % 3 = 2 := two_pow_mod_three_of_odd ho
    have hprod : (2 ^ g * b0) % 3 = 1 := by
      rw [Nat.mul_mod, hpow, hm]
    have hpos : 0 < 2 ^ g * b0 := Nat.mul_pos (pow_pos (by norm_num) g) hb0
    omega

theorem g_eq_six_form {b0 b1 : ℕ} (hb1 : b1 = 2 ^ 6 * b0 - 1)
    (hodd : Odd b0) : b1 = 64 * b0 - 1 ∧ b1 % 128 = 63 := by
  obtain ⟨k, hk⟩ := hodd
  constructor
  · norm_num at hb1 ⊢
    omega
  · rw [hk] at hb1
    norm_num at hb1
    omega

end CollatzConjecture.B0ParityPeel
