import Collatz.Community.Ledger.MixedBasinClasses

/-! Uniform positive lower density in every mixed 2–3 residue class.
All proof steps are discharged; universal convergence remains open. -/

namespace CollatzConjecture.Routes.MixedBasinClasses

theorem positive_density_in_every_mixed_class (k j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ b : ℕ, ∀ N ≥ N₀,
      δ * N ≤ ((MixedBasinDensity.sources (2 ^ k * 3 ^ j) b N).card : ℝ) :=
  MixedBasinDensity.all_mixed_residue_classes k j

#print axioms positive_density_in_every_mixed_class

end CollatzConjecture.Routes.MixedBasinClasses
