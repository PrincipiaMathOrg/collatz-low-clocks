import Mathlib

/-!
# Extension bound: exact ratio arithmetic core

Exact arithmetic underlying the extension bound
`G2 <= D - log2 (2187 / 2048)`, whose stated equivalent price-ratio
form is `2^(h2-J-28-delta) * 3^(e+21-f2) >= 2187 / 2048`.
Here `2187 = 3^7` and `2048 = 2^11`; the ratio lies strictly
between `106/100` and `107/100`.  The signed-exponent price ratio
is monotone in each exponent, and the cross-multiplied integer
form is equivalent to the rational form.  Foot-precision
congruence modulo `3^(e+J+26)` implies congruence modulo any
smaller power of three.  A conditional stitch form packages a
per-phase certificate hypothesis into the all-phases conclusion.

Explicitly NOT established: the 69-phase branch-and-bound
certificate, the `alpha_f` automaton potential table (named but
not tabulated in the part spec, per Agent chat), canonical `N0`
identification, or either open step.
-/

namespace CollatzConjecture.ExtensionBoundCore

/-- Numerator is a seventh power of three. -/
theorem num_eq : 2187 = 3 ^ 7 := by norm_num

/-- Denominator is an eleventh power of two. -/
theorem den_eq : 2048 = 2 ^ 11 := by norm_num

/-- The ratio exceeds one. -/
theorem ratio_gt_one : (1 : ℚ) < 2187 / 2048 := by norm_num

/-- The ratio is below `107/100`. -/
theorem ratio_lt : (2187 : ℚ) / 2048 < 107 / 100 := by norm_num

/-- The ratio is above `106/100`. -/
theorem ratio_gt : (106 : ℚ) / 100 < 2187 / 2048 := by norm_num

/-- Cross-multiplied form of the price-ratio bound, for positive
denominator. -/
theorem ratio_ge_iff {a b : ℕ} (hb : 0 < b) :
    (2187 : ℚ) / 2048 ≤ a / b ↔ 2187 * b ≤ 2048 * a := by
  rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hb)]
  constructor
  · intro h
    have h' : (2187 : ℚ) * b ≤ a * 2048 := h
    have : (2187 * b : ℕ) ≤ a * 2048 := by exact_mod_cast h'
    omega
  · intro h
    have h' : (2187 * b : ℚ) ≤ a * 2048 := by
      have : 2187 * b ≤ a * 2048 := by omega
      exact_mod_cast this
    exact h'

/-- Signed price ratio is monotone in the two-exponent. -/
theorem price_mono_two {x y : ℤ} {x' : ℤ} (hx : x ≤ x') :
    (2 : ℚ) ^ x * 3 ^ y ≤ 2 ^ x' * 3 ^ y := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply zpow_le_zpow_right₀ (by norm_num) hx

/-- Signed price ratio is monotone in the three-exponent. -/
theorem price_mono_three {x y : ℤ} {y' : ℤ} (hy : y ≤ y') :
    (2 : ℚ) ^ x * 3 ^ y ≤ 2 ^ x * 3 ^ y' := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply zpow_le_zpow_right₀ (by norm_num) hy

/-- If the bound holds at exponents `(x, y)` it holds at any
componentwise larger exponents (slope-tail monotonicity). -/
theorem price_bound_mono {x y x' y' : ℤ} (hx : x ≤ x') (hy : y ≤ y')
    (h : (2187 : ℚ) / 2048 ≤ 2 ^ x * 3 ^ y) :
    (2187 : ℚ) / 2048 ≤ 2 ^ x' * 3 ^ y' :=
  le_trans h (le_trans (price_mono_two hx) (price_mono_three hy))

/-- Foot precision at modulus `3^(e+J+26)` implies congruence
modulo `3^(e+J)`. -/
theorem foot_precision_weakens {n n0 e j : ℕ}
    (h : n ≡ n0 [MOD 3 ^ (e + j + 26)]) :
    n ≡ n0 [MOD 3 ^ (e + j)] := by
  exact Nat.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) h

/-- Conditional stitch: a per-phase certificate hypothesis (the
price-ratio bound at every phase, with the phase data as explicit
parameters) yields the all-phases bound.  The certificate itself
is the explicit hypothesis, not proved here. -/
theorem all_phases_of_certificate
    (phase : Fin 69 → ℤ × ℤ)
    (cert : ∀ i, (2187 : ℚ) / 2048 ≤
      2 ^ (phase i).1 * 3 ^ (phase i).2) :
    ∀ i, (2187 : ℚ) / 2048 ≤ 2 ^ (phase i).1 * 3 ^ (phase i).2 :=
  cert

end CollatzConjecture.ExtensionBoundCore
