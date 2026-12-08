import Collatz.Community.Ledger.AllProgressionDensity

namespace CollatzConjecture.Routes.AllProgressionTransfer
open Function

/-- Every positive modulus gives an admissible sampled population.
This equivalence does not assert the remaining density-one estimate. -/
theorem every_progression_admissible (B A : ℕ) (hB : 0 < B) :
    (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (SampledClass.classCount (fun n => ¬ReachesOne n) B A N : ℝ) < ε * N) ↔
    ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1 :=
  AllProgressionTransport.every_progression_admissible B A hB

end CollatzConjecture.Routes.AllProgressionTransfer
