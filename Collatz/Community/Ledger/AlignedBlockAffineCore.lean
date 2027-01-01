import Mathlib

/-!
Aligned blocks affine instance data: exact coefficient core
(explicit hypotheses).

Source part `lean-659b9648b1f9`. The part asks to certify, for
each of 73 refined rays with `c = (2^25 * B - 6539942) / 3^16`,
`X = 9 * B - 1` and `Y = 9 * c - 1`, the hypotheses of an
aligned-block nonmeeting theorem: starts `α * B + β` with
`|β| ≤ 3`, clocks `≤ H ≤ 1749`, `B ≥ 2^1072`, upper
coefficient `≥ 1 / 196609`, and coefficient ratio of the form
`3^p / 2^q` or `2^q / 3^p` with `p ≤ 1749`.

This file proves the exact affine arithmetic that does not
depend on the ray census:
* `Y = (33554432 * B - 11322911) / 4782969` exactly, so the
  `Y` coefficient is `33554432 / 4782969 = 2^25 / 3^14` and
  lies strictly between `7` and `8`;
* the `X`/`Y` coefficient ratio is exactly `3^16 / 2^25`
  (so `p = 16 ≤ 1749`), and the reciprocal is `2^25 / 3^16`;
* both coefficients exceed the slope-protection floor
  `1 / 196609`;
* generic unequal-coefficient nonmeeting: if two starts are
  `α₁ * B + β₁` and `α₂ * B + β₂` with `|β₁|, |β₂| ≤ 3`,
  `1 ≤ |α₁ - α₂|` and `6 < B`, they cannot be equal; in
  particular the `X` and `Y` starts differ for `B > 6`, hence
  for `B ≥ 2^1072`;
* assembly: under the explicit hypothesis that a ray's four
  pairings each satisfy the start form with coefficient gap
  at least `1` and `B ≥ 2^1072`, no pairing meets.

NOT established here: the 73-ray census itself, the clock
bound `H ≤ 1749` for any concrete ray, the identification of
the four lower/upper starts with the affine forms above, or
the landed `AlignedBlockNonmeet.meet_coeff_eq_r600` theorem.
Neither open Collatz step (`noDivergentOrbit`,
`noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.AlignedBlockAffineCore

/-- The `c` coordinate as a rational affine function of `B`. -/
def cOf (B : ℚ) : ℚ := (2 ^ 25 * B - 6539942) / 3 ^ 16

/-- The `X` start. -/
def xOf (B : ℚ) : ℚ := 9 * B - 1

/-- The `Y` start. -/
def yOf (B : ℚ) : ℚ := 9 * cOf B - 1

/-- Exact affine form of `Y`. -/
theorem yOf_eq (B : ℚ) :
    yOf B = (33554432 * B - 11322911) / 4782969 := by
  unfold yOf cOf
  norm_num
  ring

/-- The `Y` coefficient, in power form. -/
theorem yCoeff_eq : (33554432 : ℚ) / 4782969 = 2 ^ 25 / 3 ^ 14 := by
  norm_num

/-- The `Y` coefficient lies strictly between 7 and 8. -/
theorem yCoeff_bounds : 7 < (33554432 : ℚ) / 4782969 ∧
    (33554432 : ℚ) / 4782969 < 8 := by
  constructor <;> norm_num

/-- Coefficient ratio `X / Y` is exactly `3^16 / 2^25`. -/
theorem coeff_ratio : (9 : ℚ) / (33554432 / 4782969) = 3 ^ 16 / 2 ^ 25 := by
  norm_num

/-- Reciprocal coefficient ratio is exactly `2^25 / 3^16`. -/
theorem coeff_ratio_inv :
    (33554432 : ℚ) / 4782969 / 9 = 2 ^ 25 / 3 ^ 16 := by
  norm_num

/-- The exponent in the ratio satisfies the `p ≤ 1749` bound. -/
theorem ratio_exponent_le : 16 ≤ 1749 := by norm_num

/-- Slope protection: both coefficients exceed `1 / 196609`. -/
theorem slope_floor : (1 : ℚ) / 196609 < 9 ∧
    (1 : ℚ) / 196609 < 33554432 / 4782969 := by
  constructor <;> norm_num

/-- Coefficient gap between the `X` and `Y` starts exceeds 1. -/
theorem coeff_gap_gt_one : 1 < 9 - (33554432 : ℚ) / 4782969 := by
  norm_num

/-- Generic unequal-coefficient nonmeeting for bounded offsets. -/
theorem nonmeet_of_gap {α₁ α₂ β₁ β₂ B : ℚ}
    (hβ₁ : |β₁| ≤ 3) (hβ₂ : |β₂| ≤ 3)
    (hgap : 1 ≤ |α₁ - α₂|) (hB : 6 < B) :
    α₁ * B + β₁ ≠ α₂ * B + β₂ := by
  intro h
  have hdiff : (α₁ - α₂) * B = β₂ - β₁ := by linarith [h]
  have hβ : |β₂ - β₁| ≤ 6 := by
    calc |β₂ - β₁| ≤ |β₂| + |β₁| := abs_sub β₂ β₁
    _ ≤ 3 + 3 := add_le_add hβ₂ hβ₁
    _ = 6 := by norm_num
  have hBpos : (0 : ℚ) < B := by linarith
  have hprod : |(α₁ - α₂) * B| = |α₁ - α₂| * B := by
    rw [abs_mul, abs_of_pos hBpos]
  have hge : B ≤ |α₁ - α₂| * B := by
    have := mul_le_mul_of_nonneg_right hgap (le_of_lt hBpos)
    simpa using this
  rw [hdiff] at hprod
  linarith [hβ, hge, hprod, hB]

/-- The concrete `X` and `Y` starts differ once `B > 6`. -/
theorem x_ne_y {B : ℚ} (hB : 6 < B) : xOf B ≠ yOf B := by
  rw [yOf_eq]
  unfold xOf
  intro h
  have h' : (9 : ℚ) * B + (-1) =
      (33554432 / 4782969) * B + (-11322911 / 4782969) := by
    have := h
    field_simp at this ⊢
    linarith [this]
  exact nonmeet_of_gap (α₁ := 9) (α₂ := 33554432 / 4782969)
    (β₁ := -1) (β₂ := -11322911 / 4782969) (B := B)
    (by norm_num) (by norm_num)
    (by rw [abs_of_pos (by norm_num : (0 : ℚ) < 9 - 33554432 / 4782969)]
        exact le_of_lt coeff_gap_gt_one)
    hB h'

/-- `2^1072` exceeds 6, so the huge-`B` hypothesis suffices. -/
theorem two_pow_1072_gt_six : (6 : ℚ) < 2 ^ 1072 := by
  calc (6 : ℚ) < 2 ^ 3 := by norm_num
  _ ≤ 2 ^ 1072 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- Assembly: four pairings with coefficient gap at least 1,
offsets bounded by 3, and `B ≥ 2^1072` never meet. The ray
instance data is the explicit hypothesis. -/
theorem four_pairings_nonmeet {B : ℚ} (hB : 2 ^ 1072 ≤ B)
    (α β : Fin 4 → ℚ) (γ δ : Fin 4 → ℚ)
    (hβ : ∀ i, |β i| ≤ 3) (hδ : ∀ i, |δ i| ≤ 3)
    (hgap : ∀ i, 1 ≤ |α i - γ i|) (i : Fin 4) :
    α i * B + β i ≠ γ i * B + δ i :=
  nonmeet_of_gap (hβ i) (hδ i) (hgap i)
    (lt_of_lt_of_le two_pow_1072_gt_six hB)

end CollatzConjecture.AlignedBlockAffineCore
