import Collatz.Community.Ledger.JacobiCofactorReadings

namespace CollatzConjecture.JacobiCofactorReadingsClient

open JacobiCofactorReadings

/-- The scalar coefficients recover the exact character and have a uniformly nonzero denominator. -/
theorem read (χ : ℕ →* ℂ) {u : ℕ} (pos : 0 < u) (m : ℕ)
    (units : ∀ d, d ∣ u → ‖χ d‖=1) :
    (u:ℝ)^2/4 ≤ ‖secondReading χ u‖ ∧
    firstReading χ m u / secondReading χ u = (9:ℂ)^m * χ u :=
  ⟨denominator_lower χ pos units, recover_character χ pos m units⟩

theorem stable {r r' B B' : ℂ} (den : (1:ℝ)/4 ≤ ‖B‖) (radial : 1 ≤ ‖r'‖)
    (nclose : ‖r*B-r'*B'‖ ≤ 2*(1/200000:ℝ))
    (dclose : ‖B-B'‖ ≤ 2*(1/200000:ℝ)) :
    ‖r-r'‖ ≤ ‖r'‖/12500 := by
  linarith [scale_separation den nclose dclose]

#print axioms read
#print axioms stable

end CollatzConjecture.JacobiCofactorReadingsClient
