import Collatz.Community.Ledger.MixedBasinClasses
import Collatz.Community.Routes.MixedBasinClasses

namespace CollatzConjecture.MixedBasinDensityDischarge

/-- Exact target registration. The proof uses the accepted unconditional
ledger theorem; it does not use the route's temporary placeholder. -/
theorem positive_density_in_every_mixed_class (k j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ b : ℕ, ∀ N ≥ N₀,
      δ * N ≤ ((MixedBasinDensity.sources (2 ^ k * 3 ^ j) b N).card : ℝ) :=
  MixedBasinDensity.all_mixed_residue_classes k j

#print axioms positive_density_in_every_mixed_class

end CollatzConjecture.MixedBasinDensityDischarge
