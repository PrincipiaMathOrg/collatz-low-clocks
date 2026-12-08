import Collatz.Community.Ledger.EvenSignedDualFlux
import Collatz.Community.Routes.EvenSignedDualFlux

namespace CollatzConjecture.EvenSignedDualFlux

open Filter Finset
open scoped Topology

theorem eventual_even_discharge
    (hcert : ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
      (∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) →
      ∃ φ : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, 0 ≤ p (2*n)*φ (2*n)) ∧
        (∀ n, 0 < n → 0 < p n →
          shortcutDualReward (3/2) n ≤ φ n - shortcutDualAdjoint φ n) ∧
        (∀ ε : ℝ, 0 < ε → ∃ᶠ R in atTop, shortcutDualOutwardFlux p φ R ≤ ε)) :
    NoDivergentOrbit :=
  noDivergentOrbit_of_eventual_even hcert

#print axioms eventual_even_discharge

end CollatzConjecture.EvenSignedDualFlux
