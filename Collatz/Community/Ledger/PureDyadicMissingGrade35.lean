import Collatz.Community.Ledger.PureFixedOffsetRelay

namespace CollatzConjecture.PureDyadicMissingGrade35
open TriplingNineStackedThree PureFixedOffsetRelay

set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

def gapSix : Template := ⟨806,6,12,802,512,41⟩

theorem gapSixValid : gapSix.Valid := by
  constructor <;> decide +kernel

theorem at546283469 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 546283469+2^32*v
    let C := gapSix.donor t
    let B := parent t
    64*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases gapSixValid 546283469 35 29 32
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

theorem at612122474 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 612122474+2^32*v
    let C := gapSix.donor t
    let B := parent t
    64*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases gapSixValid 612122474 35 33 32
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

#print axioms at546283469
#print axioms at612122474
end CollatzConjecture.PureDyadicMissingGrade35
