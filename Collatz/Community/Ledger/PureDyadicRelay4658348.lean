import Collatz.Community.Ledger.PureDyadicRelayGradeResidue

namespace CollatzConjecture.PureDyadicRelay4658348
open Function MixedLateSquare TriplingNineStackedThree

set_option exponentiation.threshold 10000
set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

theorem period4442 (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let C := source (4658345+2^4442*v)
    let B := source (4658348+2^4442*v)
    (2:ℕ)^198*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  PureDyadicRelayGradeResidue.relay 4658345 4658348 4445 3972 4442
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

#print axioms period4442
end CollatzConjecture.PureDyadicRelay4658348
