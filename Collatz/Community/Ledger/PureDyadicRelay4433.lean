import Collatz.Community.Ledger.PureDyadicRelayPacked

namespace CollatzConjecture.PureDyadicRelay4433
open Function MixedLateSquare TriplingNineStackedThree PureDyadicRelayVerifier

set_option exponentiation.threshold 300000
set_option maxRecDepth 500000
set_option maxHeartbeats 50000000

private theorem evidence : Evidence 4398 4433 863668 782955 :=
  PureDyadicRelayPacked.evidenceOfCheck (by decide +kernel) (by decide +kernel)

theorem period863665 (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let C := source (4398+2^863665*v)
    let B := source (4433+2^863665*v)
    (2:ℕ)^2310*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases (s:=4398) (t:=4433) (l:=863668) (u:=782955) (p:=863665)
    (by decide) evidence (by decide) (by decide) v inv

#print axioms period863665
end CollatzConjecture.PureDyadicRelay4433
