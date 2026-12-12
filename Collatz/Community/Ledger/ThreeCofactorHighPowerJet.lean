import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.ThreeCofactorHighPowerJet

/-- At each cofactor `3 + 4*k`, the three inputs share their fourteenth ordinary shortcut iterate. -/
theorem high_power_jet_meet (k : ℕ) :
    let ψ := 2^12 * (3 + 4*k) - 1
    let y := 871625162 + 3^19*k
    shortcutStep^[14] (3^12*ψ) = y ∧
      shortcutStep^[14] (3^13*ψ) = y ∧
      shortcutStep^[14] (3^15*ψ) = y := by
  have shape : 2^12 * (3 + 4*k) - 1 = 12287 + 2^14*k := by omega
  have arm (a : ℕ) (clock : shortcutStep^[14] (a*12287) = 871625162 ∧
      shortcutSlope 14 (a*12287) * a = 3^19) :
      shortcutStep^[14] (a * (12287 + 2^14*k)) = 871625162 + 3^19*k := by
    rw [show a * (12287 + 2^14*k) = a*12287 + 2^14*(a*k) by ring,
      shortcutIterate_add_pow, clock.1, ← Nat.mul_assoc, clock.2]
  dsimp only
  rw [shape]
  exact ⟨arm (3^12) (by decide +kernel), arm (3^13) (by decide +kernel),
    arm (3^15) (by decide +kernel)⟩

#print axioms high_power_jet_meet

end CollatzConjecture.ThreeCofactorHighPowerJet
