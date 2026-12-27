import Collatz.Community.Ledger.PureRawInverseExplicitPhase

namespace CollatzConjecture.PureAffineNormalCoordinates
open PureRawInverseComposition

set_option exponentiation.threshold 20000
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

-- Only the affine coefficients are used for the ternary-phase lemma.
private def coefficients : List Block := [⟨31,21,0,168547709540,false⟩]

private theorem modularPower (n m target : ℕ) (h : Nat.powMod 2 n m=target%m) :
    Nat.ModEq m ((2:ℕ)^n) target := by
  simpa only [Nat.ModEq,Nat.powMod_def] using h

theorem coordinates (v : ℕ) : ∃ C : ℕ, C%576=244 ∧
    10460353203*C+194317513316=(2:ℕ)^(812+66*(1770962586+10460353203*v)+31) := by
  have modular : Nat.powMod 2 (812+totalClock coefficients+66*1770962586) (9*scale coefficients)=
      (deficit coefficients+244*scale coefficients)%(9*scale coefficients) := by decide +kernel
  have h := PureRawInverseExplicitPhase.wordsOnPhase coefficients 1770962586
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (modularPower _ _ _ modular) (by decide +kernel) v
  simpa only [show scale coefficients = 10460353203 by decide,
    show deficit coefficients = 194317513316 by decide,
    show totalClock coefficients = 31 by decide] using h

#print axioms coordinates
end CollatzConjecture.PureAffineNormalCoordinates
