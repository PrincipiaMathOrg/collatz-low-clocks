import Mathlib

/- 2^-28-period first-representative cutoff: abstract core.
Staged slice of lean-0a2c313281e2. The concrete
WalletChartNaturalPrice.realization / WalletChartSignedReplay.extrapolate
instantiation, the published checker files, and the identification
of actual cofinal charts with the affine cells below are NOT
established here. This file proves the mechanism layer stated in
the part: when 2^28 * R >= 3^e the normalized ratio 3^e/(2^28 R)
is at most 1; the 2-power and 3-power periods are coprime (the
2,3-unit gap split); for any price ratio r < 1 a constant intercept
is eventually absorbed, giving an explicit finite cutoff; and an
affine tie between distinct slopes has at most one solution, so
each strict-slope cell leaves at most one localized exception.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.FirstRepresentativeCutoffCore

/-- The period ratio bound: 2^28 * R >= 3^e with R > 0 gives
3^e / (2^28 * R) <= 1, i.e. one 2^-28 period step dominates the
3^e growth factor. -/
theorem ratio_le_one {R : ℝ} {e : ℕ} (hR : 0 < R)
    (h : (3 : ℝ) ^ e ≤ 2 ^ 28 * R) :
    (3 : ℝ) ^ e / (2 ^ 28 * R) ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact h

/-- Strict form away from the boundary. -/
theorem ratio_lt_one {R : ℝ} {e : ℕ} (hR : 0 < R)
    (h : (3 : ℝ) ^ e < 2 ^ 28 * R) :
    (3 : ℝ) ^ e / (2 ^ 28 * R) < 1 := by
  rw [div_lt_one (by positivity)]
  exact h

/-- The 2,3-unit gap split: the dyadic period 2^28 and any
ternary period 3^e are coprime, so residue classes modulo the
two periods combine without interference. -/
theorem coprime_periods (e : ℕ) : Nat.Coprime (2 ^ 28) (3 ^ e) := by
  apply Nat.Coprime.pow
  decide

/-- Intercept absorption: for any ratio r < 1 and any constant
intercept a, there is a finite cutoff beyond which the linear
term (1 - r) * R dominates a. This is the constant/linear
intercept inequality behind extending the 1 - 2^-30 price to
any r < 1. -/
theorem intercept_cutoff {r a : ℝ} (hr : r < 1) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → a ≤ (1 - r) * R := by
  refine ⟨a / (1 - r), fun R hR => ?_⟩
  have hpos : (0 : ℝ) < 1 - r := by linarith
  have := mul_le_mul_of_nonneg_left hR hpos.le
  have heq : (1 - r) * (a / (1 - r)) = a := by field_simp
  rwa [heq] at this

/-- Price form: beyond the cutoff, intercept plus r * R is at
most R, i.e. the r-price with constant overhead still pays. -/
theorem price_with_intercept {r a : ℝ} (hr : r < 1) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → a + r * R ≤ R := by
  obtain ⟨R₀, hR₀⟩ := intercept_cutoff (r := r) (a := a) hr
  exact ⟨R₀, fun R hR => by have := hR₀ R hR; linarith⟩

/-- The known 1 - 2^-30 price is a special case of r < 1. -/
theorem price_1_sub_two_pow : (1 : ℝ) - 2 ^ (-30 : ℤ) < 1 := by
  have : (0 : ℝ) < 2 ^ (-30 : ℤ) := by positivity
  linarith

/-- Affine tie uniqueness: two affine functions with distinct
slopes agree at most once. Hence a strict-slope cell contains
at most one tie/exception point. -/
theorem affine_tie_unique {a b a' b' x y : ℝ} (hb : b ≠ b')
    (hx : a + b * x = a' + b' * x)
    (hy : a + b * y = a' + b' * y) : x = y := by
  have h : (b - b') * x = (b - b') * y := by linarith
  have hne : b - b' ≠ 0 := sub_ne_zero.mpr hb
  exact mul_left_cancel₀ hne h

/-- First representative in a period window: every natural has
a representative modulo the period 2^28 in [0, 2^28), and two
representatives in the window congruent modulo 2^28 are equal. -/
theorem first_representative (n : ℕ) :
    n % 2 ^ 28 < 2 ^ 28 ∧ n % 2 ^ 28 ≡ n [MOD 2 ^ 28] := by
  constructor
  · exact Nat.mod_lt n (by norm_num)
  · exact Nat.mod_modEq n (2 ^ 28)

theorem representative_unique {x y : ℕ} (hx : x < 2 ^ 28)
    (hy : y < 2 ^ 28) (h : x ≡ y [MOD 2 ^ 28]) : x = y := by
  have := Nat.ModEq.eq_of_lt_of_lt h hx hy
  exact this

end CollatzConjecture.FirstRepresentativeCutoffCore
