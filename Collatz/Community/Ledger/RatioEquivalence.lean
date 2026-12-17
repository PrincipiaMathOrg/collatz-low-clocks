import Mathlib.Tactic

namespace RatioEquivalence

/-- Ratio equivalence core: for positive denominators,
    c/d ≤ r iff c ≤ r*d. -/
theorem ratio_le_iff (c d r : ℚ) (hd : 0 < d) :
    c / d ≤ r ↔ c ≤ r * d := by
  exact div_le_iff₀ hd

theorem ratio_lt_iff (c d r : ℚ) (hd : 0 < d) :
    c / d < r ↔ c < r * d := by
  exact div_lt_iff₀ hd

#print axioms ratio_le_iff

end RatioEquivalence
