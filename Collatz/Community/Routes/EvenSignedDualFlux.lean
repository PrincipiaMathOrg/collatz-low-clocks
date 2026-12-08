import Collatz.Community.Ledger.EvenSignedDualFlux

/-! One hypothesis-removal target. The outward-flux bound remains explicit. -/
namespace CollatzConjecture.Routes.EvenSignedDualFlux

open Filter Finset
open scoped Topology

theorem noDivergentOrbit_of_eventual_even
    (hcert : ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
      (∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) →
      ∃ φ : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, 0 ≤ p (2*n)*φ (2*n)) ∧
        (∀ n, 0 < n → 0 < p n →
          shortcutDualReward (3/2) n ≤ φ n - shortcutDualAdjoint φ n) ∧
        (∀ ε : ℝ, 0 < ε → ∃ᶠ R in atTop, shortcutDualOutwardFlux p φ R ≤ ε)) :
    NoDivergentOrbit := by
  exact CollatzConjecture.EvenSignedDualFlux.noDivergentOrbit_of_eventual_even hcert

end CollatzConjecture.Routes.EvenSignedDualFlux
