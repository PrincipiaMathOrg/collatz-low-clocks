import Collatz.Community.Ledger.PureDyadicRelayVerifier

namespace CollatzConjecture.PureDyadicRelay3048
open Function MixedLateSquare TriplingNineStackedThree PureDyadicRelayVerifier

set_option exponentiation.threshold 220000
set_option maxRecDepth 160000
set_option maxHeartbeats 28000000

private theorem evidence : Evidence 3047 3048 1364 1374 := by
  unfold Evidence
  exact ⟨⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩⟩

theorem period1371 (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let C := source (3047+2^1371*v)
    let B := source (3048+2^1371*v)
    (2:ℕ)^66*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases (s:=3047) (t:=3048) (l:=1364) (u:=1374) (p:=1371)
    (by decide) evidence (by decide) (by decide) v inv

#print axioms period1371
end CollatzConjecture.PureDyadicRelay3048
