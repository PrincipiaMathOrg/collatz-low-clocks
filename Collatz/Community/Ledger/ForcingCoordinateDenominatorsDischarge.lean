import Collatz.Community.Ledger.ForcingCoordinateDenominators
import Collatz.Community.Routes.ForcingCoordinateDenominators

namespace CollatzConjecture.ForcingCoordinateDenominators

open OptimalForcingNormalization

/-- Exact-target comparison; the proof uses only the independently proved ledger theorem. -/
theorem classification_discharge (w : List ℕ) (hd : 0 < cycleDenominator w)
    (fs : List (State w)) :
    (∀ i j, (inverseFamily w fs i j).den = cycleDenominatorNat w /
      Int.gcd (cycleDenominatorNat w : ℤ) (CycleForcing.cofactor w (fs.get j))) ∧
    (∀ i, Finset.univ.lcm (fun j => (inverseFamily w fs i j).den) = multiplier w fs) ∧
    (∀ i j, (∃ z : ℤ, inverseFamily w fs i j = (z : ℚ)) ↔
      (cycleDenominatorNat w : ℤ) ∣ CycleForcing.cofactor w (fs.get j)) :=
  classification w hd fs

#print axioms classification_discharge

end CollatzConjecture.ForcingCoordinateDenominators
