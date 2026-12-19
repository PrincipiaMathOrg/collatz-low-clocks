import Collatz.Community.Ledger.PureDyadicRelayGradeResidue

namespace CollatzConjecture.PureDyadicRelay664724588
open Function MixedLateSquare TriplingNineStackedThree

set_option exponentiation.threshold 10000
set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

theorem period468 (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let C := source (664724587+2^468*v)
    let B := source (664724588+2^468*v)
    (2:ℕ)^66*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  PureDyadicRelayGradeResidue.relay 664724587 664724588 447 471 468
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

#print axioms period468
end CollatzConjecture.PureDyadicRelay664724588
