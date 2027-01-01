import Collatz.Community.Ledger.PureFixedOffsetRelay

namespace CollatzConjecture.PureFixedOffsetGap15
open TriplingNineStackedThree PureFixedOffsetRelay

set_option exponentiation.threshold 10000
set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

def gap15 : Template := ⟨797,15,1228,785,503,136⟩

theorem gap15Valid : gap15.Valid := by
  constructor <;> decide +kernel

theorem at47217373974990 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 47217373974990+2^47*v
    let C := gap15.donor t
    let B := parent t
    32768*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases gap15Valid 47217373974990 50 45 47
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

theorem at123564712628686 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 123564712628686+2^48*v
    let C := gap15.donor t
    let B := parent t
    32768*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases gap15Valid 123564712628686 51 49 48
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

theorem at161712075280846 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 161712075280846+2^48*v
    let C := gap15.donor t
    let B := parent t
    32768*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases gap15Valid 161712075280846 51 43 48
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

theorem at175366428214752 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 175366428214752+2^48*v
    let C := gap15.donor t
    let B := parent t
    32768*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases gap15Valid 175366428214752 51 41 48
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

#print axioms at47217373974990
#print axioms at123564712628686
#print axioms at161712075280846
#print axioms at175366428214752
end CollatzConjecture.PureFixedOffsetGap15
