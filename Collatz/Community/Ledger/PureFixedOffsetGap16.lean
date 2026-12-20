import Collatz.Community.Ledger.PureFixedOffsetRelay

namespace CollatzConjecture.PureFixedOffsetGap16
open TriplingNineStackedThree PureFixedOffsetRelay

set_option exponentiation.threshold 10000
set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

def offset1356 : Template := ⟨796,16,1356,781,501,34⟩
def offset5964 : Template := ⟨796,16,5964,780,499,17⟩

theorem offset1356Valid : offset1356.Valid := by
  constructor <;> decide +kernel

theorem offset5964Valid : offset5964.Valid := by
  constructor <;> decide +kernel

theorem at401514818137744 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 401514818137744+2^54*v
    let C := offset1356.donor t
    let B := parent t
    65536*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases offset1356Valid 401514818137744 56 57 54
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

theorem at291431735872 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 291431735872+2^57*v
    let C := offset1356.donor t
    let B := parent t
    65536*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases offset1356Valid 291431735872 60 57 57
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

theorem at121931959697137900 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 121931959697137900+2^57*v
    let C := offset5964.donor t
    let B := parent t
    65536*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases offset5964Valid 121931959697137900 60 54 57
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

#print axioms at401514818137744
#print axioms at291431735872
#print axioms at121931959697137900
end CollatzConjecture.PureFixedOffsetGap16
