import Collatz.Community.Ledger.PureDyadicRelay5110Upper
import Collatz.Community.Ledger.PureDyadicRelay5110Donor

namespace CollatzConjecture.PureDyadicRelay5110
open Function MixedLateSquare TriplingNineStackedThree PureDyadicRelayVerifier

set_option exponentiation.threshold 350000
set_option maxRecDepth 500000
set_option maxHeartbeats 50000000

private theorem lowMatch :
    shortcutStep^[1598000] (low 5074)=shortcutStep^[1598000] (low 5110) ∧
    shortcutSlope 1598000 (low 5074)*3^(808+66*5074)=
      shortcutSlope 1598000 (low 5110)*3^(808+66*5110) := by
  have target :
      PureDyadicRelayPackedCount.evaluate 1598000 (low 5110)=
        (PureDyadicRelay5110Donor.endpoint,797045) := by decide +kernel
  apply PureDyadicRelayPackedCount.exactContact 1598000
  dsimp only
  rw [PureDyadicRelay5110Donor.checked,target]
  exact ⟨rfl, by decide⟩

private theorem evidence : Evidence 5074 5110 1598000 853533 :=
  ⟨lowMatch, PureDyadicRelay5110Upper.highMatch⟩

theorem period1597997 (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let C := source (5074+2^1597997*v)
    let B := source (5110+2^1597997*v)
    (2:ℕ)^2376*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases (s:=5074) (t:=5110) (l:=1598000) (u:=853533) (p:=1597997)
    (by decide) evidence (by decide) (by decide) v inv

#print axioms period1597997
end CollatzConjecture.PureDyadicRelay5110
