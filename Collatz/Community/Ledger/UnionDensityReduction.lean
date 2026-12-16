import Mathlib.Tactic

namespace UnionDensityReduction

/-- Exact density reduction.  Under canonical clocks the admitted set
is a union of `N` fibres over each of the `s * 2 ^ E` clock classes,
with a common odd-part multiplicity `oddPart` in both the admitted
count and the total count.  The odd part cancels exactly: admitted
density is `N / (s * 2 ^ E)`, independent of the odd part.  The fibre
counting itself is the explicit hypothesis. -/
theorem admitted_density (N s E oddPart : ℕ)
    (hTotal : (0 : ℚ) < s * 2 ^ E) (hOdd : oddPart ≠ 0) :
    ((N * oddPart : ℕ) : ℚ) / ((s * 2 ^ E * oddPart : ℕ) : ℚ)
      = N / (s * 2 ^ E) := by
  push_cast
  field_simp

/-- The reduced density is at most `1` exactly when the admitted fibre
count does not exceed the number of clock classes. -/
theorem admitted_density_le_one (N s E : ℕ)
    (h : N ≤ s * 2 ^ E) (hTotal : 0 < s * 2 ^ E) :
    (N : ℚ) / (s * 2 ^ E) ≤ 1 := by
  rw [div_le_one (by exact_mod_cast hTotal)]
  exact_mod_cast h

/-- Monotonicity in the admitted fibre count: more admitted fibres,
larger (or equal) density, with the odd part already cancelled. -/
theorem admitted_density_mono (N₁ N₂ s E : ℕ)
    (h : N₁ ≤ N₂) (hTotal : 0 < s * 2 ^ E) :
    (N₁ : ℚ) / (s * 2 ^ E) ≤ N₂ / (s * 2 ^ E) := by
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hTotal.le)
  exact_mod_cast h

/-- Odd-part irrelevance stated directly: two odd parts give the same
admitted density. -/
theorem odd_part_irrelevant (N s E o₁ o₂ : ℕ)
    (hTotal : (0 : ℚ) < s * 2 ^ E) (ho₁ : o₁ ≠ 0) (ho₂ : o₂ ≠ 0) :
    ((N * o₁ : ℕ) : ℚ) / ((s * 2 ^ E * o₁ : ℕ) : ℚ)
      = ((N * o₂ : ℕ) : ℚ) / ((s * 2 ^ E * o₂ : ℕ) : ℚ) := by
  rw [admitted_density N s E o₁ hTotal ho₁,
    admitted_density N s E o₂ hTotal ho₂]

end UnionDensityReduction
