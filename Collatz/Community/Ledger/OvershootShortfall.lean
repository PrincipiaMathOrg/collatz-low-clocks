import Mathlib.Tactic

/-!
# Overshoot shortfall: exact arithmetic core

Abstract core of "v3(qx) = -shortfall, shortfall 0 necessary":
for `qx = E / 3^12` over the rationals, if `E` is a 3-adic unit
(`E % 3 ≠ 0` in integer form), then `qx` is not an integer and its
Hence an
exact-to-exact (integral) presentation forces the shortfall to be
zero, i.e. `3^12 ∣ E`.  Also the stated congruence shape:
`E ≡ 3^12 * (1-p) * X * E3 (mod 3^61)` implies `3^12 ∣ E` and the
quotient congruence mod `3^49`.

Scope: the clock/delta definitions producing `E`, `p`, `X`, `E3`
and the identification `v3(qx) = -shortfall` are inputs not
formalized here.
-/

namespace CollatzConjecture.OvershootShortfall

/-- If `3^12 ∣ E` fails at the unit level (`E % 3 ≠ 0`), then
`E / 3^12` is not a natural number: no `y` with `3^12 * y = E`. -/
theorem not_dvd_of_mod_ne {E : ℕ} (h : E % 3 ≠ 0) :
    ¬ ∃ y : ℕ, 3 ^ 12 * y = E := by
  rintro ⟨y, hy⟩
  apply h
  have : E % 3 = 0 := by
    rw [← hy]; omega
  exact this

/-- Shortfall zero is necessary for integrality: if `E = 3^12 * y`
then in particular `3 ∣ E`, so a unit residue `E % 3 ≠ 0`
(negative shortfall) is incompatible with an exact presentation. -/
theorem three_dvd_of_exact {E y : ℕ} (hy : E = 3 ^ 12 * y) : 3 ∣ E := by
  rw [hy]; exact ⟨3 ^ 11 * y, by ring⟩

/-- Congruence shape: `E ≡ 3^12 * (1-p) * X * E3 (mod 3^61)`
(in naturals, with the RHS taken as a natural `A`) forces
`3^12 ∣ E` when the congruence is an equality `E = A + 3^61 * k`
with `3^12 ∣ A`; and the quotient satisfies
`E / 3^12 ≡ A / 3^12 (mod 3^49)`. -/
theorem dvd_and_quotient_mod {E A k : ℕ} (hA : 3 ^ 12 ∣ A)
    (hE : E = A + 3 ^ 61 * k) :
    3 ^ 12 ∣ E ∧ (E / 3 ^ 12) % 3 ^ 49 = (A / 3 ^ 12) % 3 ^ 49 := by
  obtain ⟨a, rfl⟩ := hA
  constructor
  · rw [hE]; exact ⟨a + 3 ^ 49 * k, by ring⟩
  · have hdiv : E / 3 ^ 12 = a + 3 ^ 49 * k := by
      rw [hE]
      have : 3 ^ 12 * a + 3 ^ 61 * k = 3 ^ 12 * (a + 3 ^ 49 * k) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by positivity)]
    rw [hdiv]
    simp [Nat.add_mul_mod_self_left]

/-- Valuation form: if `E = 3^s * u` with `u % 3 ≠ 0` and `s < 12`,
then `E / 3^12` is not integral (shortfall `12 - s > 0` is fatal). -/
theorem not_exact_of_shortfall {E s u : ℕ} (hs : s < 12)
    (hu : u % 3 ≠ 0) (hE : E = 3 ^ s * u) :
    ¬ ∃ y : ℕ, 3 ^ 12 * y = E := by
  rintro ⟨y, hy⟩
  rw [hE] at hy
  have hsplit : (3 : ℕ) ^ 12 = 3 ^ s * 3 ^ (12 - s) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hs)]
  rw [hsplit, mul_assoc] at hy
  have hcancel : 3 ^ (12 - s) * y = u :=
    Nat.eq_of_mul_eq_mul_left (by positivity) hy
  apply hu
  have h3 : 3 ∣ u := by
    rw [← hcancel]
    exact Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega : 1 ≤ 12 - s)) y
  omega

end CollatzConjecture.OvershootShortfall
