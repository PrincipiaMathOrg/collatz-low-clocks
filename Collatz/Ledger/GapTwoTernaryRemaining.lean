import Collatz.Ledger.GapTwoLowTernaryClasses
import Collatz.Ledger.GapTwoQuarterCenter
import Collatz.Ledger.GapTwoTernaryCenter

/-! Combine the exact ternary exclusions into one remaining divergence
criterion. The premise is a pointwise comparison at a least failure. -/

namespace CollatzConjecture

/-- The unresolved affine comparison remains on ternary valuations one
through three, outside the quarter center and the three additional classes. -/
theorem noDivergentOrbit_of_noRemainingGapTwoTernary
    (hremaining : ∀ z : ℕ, z % 3 = 2 → ¬ 81 ∣ z + 1 → ¬ 3 ^ 20 ∣ 4 * z + 1 →
      z % 243 ≠ 53 → z % 729 ≠ 188 → z % 2187 ≠ 503 →
      (∀ a < z, a % 3 = 2 → (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) →
      (HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2))) :
    NoDivergentOrbit := by
  refine noDivergentOrbit_of_noRemainingGapTwoCenter ?_
  intro z hm h81 _ hs
  by_cases hquarter : 3 ^ 20 ∣ 4 * z + 1
  · exact gapTwo_quarterCenter_iff_of_smaller hquarter hs
  · by_contra hcontrast
    obtain ⟨h₁, h₂, h₃⟩ := gapTwo_lowTernaryChains_excluded_at_leastContrast hcontrast hs
    exact hcontrast (hremaining z hm h81 hquarter h₁ h₂ h₃ hs)

#print axioms noDivergentOrbit_of_noRemainingGapTwoTernary

end CollatzConjecture
