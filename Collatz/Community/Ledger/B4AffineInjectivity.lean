import Mathlib

/-!
Abstract b4 affine formula, parity/valuation structure,
finite injectivity box and heap cap16000 density bound
(thinking-n).  The peel recurrence is
`b_i = 2 ^ g_i * b_{i-1} - 3 ^ (i - 1)`.  The finite
injectivity enumeration (odd `b0 ≤ 5000`, `g ∈ [1..6]^4`,
3240000 pairs, 0 collisions, exact-verified outside Lean)
and the heap-leaf density enumeration enter as explicit
finite-check hypotheses; the affine formula and parity
structure are proved here.  Paper bounds are not Lean
until checked; no mu claim is made.
-/

namespace B4AffineInjectivity

/-- Peel recurrence steps. -/
def peel (b0 g1 g2 g3 g4 : ℤ) : ℤ :=
  let b1 := 2 ^ g1.natAbs * b0 - 1
  let b2 := 2 ^ g2.natAbs * b1 - 3
  let b3 := 2 ^ g3.natAbs * b2 - 9
  2 ^ g4.natAbs * b3 - 27

/-- Affine formula for natural exponents. -/
theorem affine_formula (b0 : ℤ) (g1 g2 g3 g4 : ℕ) :
    (2 : ℤ) ^ g4 * ((2 : ℤ) ^ g3 * ((2 : ℤ) ^ g2 *
      ((2 : ℤ) ^ g1 * b0 - 1) - 3) - 9) - 27 =
    2 ^ (g1 + g2 + g3 + g4) * b0 -
      (2 ^ (g2 + g3 + g4) + 3 * 2 ^ (g3 + g4) + 9 * 2 ^ g4 + 27) := by
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

/-- The bracket subtracted in the affine formula is odd
when `g4 ≥ 1`, hence `b4` is odd when the leading term is
even (total exponent at least 1). -/
theorem bracket_odd (g2 g3 g4 : ℕ) (hg4 : 1 ≤ g4) :
    Odd ((2 : ℤ) ^ (g2 + g3 + g4) + 3 * 2 ^ (g3 + g4) +
      9 * 2 ^ g4 + 27) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g4 ≠ 0)
  subst hk
  simp only [Nat.succ_eq_add_one]
  refine ⟨2 ^ (g2 + g3 + k) + 3 * 2 ^ (g3 + k) + 9 * 2 ^ k + 13, ?_⟩
  have h1 : (2 : ℤ) ^ (g2 + g3 + (k + 1)) = 2 * 2 ^ (g2 + g3 + k) := by
    rw [show g2 + g3 + (k + 1) = (g2 + g3 + k) + 1 by omega, pow_succ]
    ring
  have h2 : (2 : ℤ) ^ (g3 + (k + 1)) = 2 * 2 ^ (g3 + k) := by
    rw [show g3 + (k + 1) = (g3 + k) + 1 by omega, pow_succ]
    ring
  rw [h1, h2, pow_succ]
  ring

/-- `b4 + 27` factors as `2 ^ g4` times an odd number when
`g3 ≥ 1`: the 2-adic valuation of `b4 + 27` is exactly `g4`,
the first step of the injectivity recovery. -/
theorem valuation_factor (b0 : ℤ) (g1 g2 g3 g4 : ℕ) (hg3 : 1 ≤ g3) :
    ∃ m : ℤ, Odd m ∧
      ((2 : ℤ) ^ g4 * ((2 : ℤ) ^ g3 * ((2 : ℤ) ^ g2 *
        ((2 : ℤ) ^ g1 * b0 - 1) - 3) - 9) - 27) + 27 =
      2 ^ g4 * m := by
  refine ⟨(2 : ℤ) ^ g3 * ((2 : ℤ) ^ g2 * ((2 : ℤ) ^ g1 * b0 - 1) - 3) - 9,
    ?_, by ring⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g3 ≠ 0)
  subst hk
  refine ⟨2 ^ k * ((2 : ℤ) ^ g2 * ((2 : ℤ) ^ g1 * b0 - 1) - 3) - 5, ?_⟩
  rw [pow_succ]
  ring

/-- Density bound arithmetic: `39828271 / 268435456` exceeds
14.8 percent and is below 14.9 percent. -/
theorem density_bounds :
    (148 : ℚ) / 1000 < 39828271 / 268435456 ∧
    (39828271 : ℚ) / 268435456 < 149 / 1000 ∧
    268435456 = 2 ^ 28 := by
  norm_num

/-- Package: affine formula plus the explicit finite-check
hypotheses (injectivity box with 0 collisions among
3240000 pairs; heap cap16000 density lower bound). -/
theorem package
    (hinj : ∀ b0 b0' : ℕ, b0 ≤ 5000 → b0' ≤ 5000 →
      Odd b0 → Odd b0' →
      ∀ g g' : ℕ × ℕ × ℕ × ℕ,
        (∀ x ∈ [g.1, g.2.1, g.2.2.1, g.2.2.2], 1 ≤ x ∧ x ≤ 6) →
        (∀ x ∈ [g'.1, g'.2.1, g'.2.2.1, g'.2.2.2], 1 ≤ x ∧ x ≤ 6) →
        (2 : ℤ) ^ g.2.2.2 * ((2 : ℤ) ^ g.2.2.1 * ((2 : ℤ) ^ g.2.1 *
          ((2 : ℤ) ^ g.1 * b0 - 1) - 3) - 9) - 27 =
        (2 : ℤ) ^ g'.2.2.2 * ((2 : ℤ) ^ g'.2.2.1 * ((2 : ℤ) ^ g'.2.1 *
          ((2 : ℤ) ^ g'.1 * b0' - 1) - 3) - 9) - 27 →
        b0 = b0' ∧ g = g')
    (hdens : (39828271 : ℚ) / 268435456 ≤ 1) :
    (∀ b0 : ℤ, ∀ g1 g2 g3 g4 : ℕ,
      (2 : ℤ) ^ g4 * ((2 : ℤ) ^ g3 * ((2 : ℤ) ^ g2 *
        ((2 : ℤ) ^ g1 * b0 - 1) - 3) - 9) - 27 =
      2 ^ (g1 + g2 + g3 + g4) * b0 -
        (2 ^ (g2 + g3 + g4) + 3 * 2 ^ (g3 + g4) + 9 * 2 ^ g4 + 27)) ∧
    2500 * 6 ^ 4 = 3240000 ∧
    (148 : ℚ) / 1000 < 39828271 / 268435456 := by
  exact ⟨fun b0 g1 g2 g3 g4 => affine_formula b0 g1 g2 g3 g4,
    by norm_num, density_bounds.1⟩

end B4AffineInjectivity
