import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Helper guard formula (abstract form)

For a helper template with coefficient `a ∈ {5, 2}` (unswapped / swapped),
depth `D`, and intercept `V`, the guard parameter is

  `t = (a * 3^D - V) / (16 * 3^D)`.

This file formalizes exactly the algebra and 2-adic bookkeeping in that
identity, with the valuation stated elementarily: if the numerator is
`2^(g+4) * m` with `m` odd, then `t = 2^g * m / 3^D`, i.e. the exact
power of two dividing `t` (in the rational sense, the denominator `3^D`
being odd) is `2^g`.  Likewise a difference of the form
`2^(e+guard) * m / 3^D` with `m` odd has exact 2-power `2^(e+guard)`,
which exceeds `2^g` once `e + guard > g`.

The enumeration bounds (`g ≤ 17` unswapped, `g ≤ 8` swapped) and the
identification of `t` with a concrete template parameter are inputs
from the enumeration, not proved here.
-/

namespace CollatzConjecture.HelperGuardFormula

/-- Guard parameter for coefficient `a`, depth `D`, intercept `V`. -/
def t (a : ℤ) (D : ℕ) (V : ℤ) : ℚ :=
  (a * 3 ^ D - V : ℤ) / (16 * 3 ^ D : ℕ)

/-- Unswapped coefficient. -/
theorem t_unswapped (D : ℕ) (V : ℤ) :
    t 5 D V = (5 * 3 ^ D - V : ℤ) / (16 * 3 ^ D : ℕ) := rfl

/-- Swapped coefficient. -/
theorem t_swapped (D : ℕ) (V : ℤ) :
    t 2 D V = (2 * 3 ^ D - V : ℤ) / (16 * 3 ^ D : ℕ) := rfl

/-- Clearing the denominator recovers the numerator exactly. -/
theorem sixteen_mul_t (a : ℤ) (D : ℕ) (V : ℤ) :
    (16 * 3 ^ D : ℕ) * t a D V = (a * 3 ^ D - V : ℤ) := by
  unfold t
  field_simp

/-- If the numerator has exact 2-adic valuation `g + 4` (odd cofactor `m`),
then `t = 2^g * m / 3^D`: the exact 2-power in `t` is `2^g`, since the
remaining denominator `3^D` is odd. -/
theorem t_eq_of_num_eq (a : ℤ) (D g : ℕ) (V m : ℤ)
    (_hm : Odd m) (hnum : a * 3 ^ D - V = 2 ^ (g + 4) * m) :
    t a D V = (2 ^ g : ℚ) * m / 3 ^ D := by
  unfold t
  rw [hnum]
  push_cast
  field_simp
  ring

/-- Converse direction: from `t = 2^g * m / 3^D` the numerator is
`2^(g+4) * m`.  Together with `t_eq_of_num_eq` this pins the exact
2-adic valuation of `t` to `g` when `m` is odd. -/
theorem num_eq_of_t_eq (a : ℤ) (D g : ℕ) (V m : ℤ)
    (ht : t a D V = (2 ^ g : ℚ) * m / 3 ^ D) :
    a * 3 ^ D - V = 2 ^ (g + 4) * m := by
  have h := sixteen_mul_t a D V
  rw [ht] at h
  have h3 : (3 : ℚ) ^ D ≠ 0 := pow_ne_zero D (by norm_num)
  field_simp at h
  have key : (3 : ℚ) ^ D * ((a * 3 ^ D - V : ℤ) : ℚ)
      = (3 : ℚ) ^ D * ((2 ^ (g + 4) * m : ℤ) : ℚ) := by
    push_cast
    rw [pow_add]
    push_cast at h
    linarith [h]
  have h' := mul_left_cancel₀ h3 key
  exact_mod_cast h'

/-- A difference with exact 2-power `2^(e+guard)` (odd cofactor, odd
denominator) strictly exceeds the guard power `2^g` in valuation once
`e + guard > g`: precisely, `2^g` divides the difference's numerator
scale with a further factor `2^(e+guard-g)` to spare. -/
theorem diff_exceeds_guard (D e guard g : ℕ) (m : ℤ) (_hm : Odd m)
    (hgt : g < e + guard) :
    ∃ k : ℕ, 0 < k ∧
      (2 ^ (e + guard) : ℚ) * m / 3 ^ D
        = (2 ^ g : ℚ) * (2 ^ k * m) / 3 ^ D := by
  refine ⟨e + guard - g, by omega, ?_⟩
  have : e + guard = g + (e + guard - g) := by omega
  conv_lhs => rw [this]
  rw [pow_add]
  push_cast
  ring

/-- Enumeration-bound interface: a numerator valuation cap of `21`
(unswapped) gives `g ≤ 17`; a cap of `12` (swapped) gives `g ≤ 8`.
Stated as arithmetic on the valuation exponent only. -/
theorem guard_le_of_cap {g cap : ℕ} (h : g + 4 ≤ cap) : g ≤ cap - 4 := by
  omega

theorem guard_le_seventeen {g : ℕ} (h : g + 4 ≤ 21) : g ≤ 17 := by omega

theorem guard_le_eight {g : ℕ} (h : g + 4 ≤ 12) : g ≤ 8 := by omega

end CollatzConjecture.HelperGuardFormula

#print axioms CollatzConjecture.HelperGuardFormula.t_eq_of_num_eq
#print axioms CollatzConjecture.HelperGuardFormula.num_eq_of_t_eq
#print axioms CollatzConjecture.HelperGuardFormula.diff_exceeds_guard
