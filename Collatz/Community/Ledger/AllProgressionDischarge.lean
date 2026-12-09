import Collatz.Community.Routes.AllProgressionTransfer
import Collatz.Community.Ledger.AllProgressionDensity

namespace CollatzConjecture.AllProgressionDischarge
open Function

theorem every_progression_verified (B A : ℕ) (hB : 0 < B) :
    (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (SampledClass.classCount (fun n => ¬ReachesOne n) B A N : ℝ) < ε * N) ↔
    ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1 :=
  AllProgressionTransport.every_progression_admissible B A hB

#print axioms every_progression_verified
end CollatzConjecture.AllProgressionDischarge
