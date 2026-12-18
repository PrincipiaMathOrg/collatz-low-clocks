import Collatz.Community.Ledger.PureFixedOffsetRelay

namespace CollatzConjecture.PureFixedOffsetCap42
open TriplingNineStackedThree PureFixedOffsetRelay

set_option exponentiation.threshold 10000
set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

def gap8 : Template := ⟨804,8,3276,790,505,25⟩
def gap9 : Template := ⟨803,9,1228,791,506,55⟩

theorem gap8Valid : gap8.Valid := by
  constructor <;> decide +kernel

theorem gap9Valid : gap9.Valid := by
  constructor <;> decide +kernel

theorem at237983470316 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 237983470316+2^39*v
    let C := gap8.donor t
    let B := parent t
    256*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases gap8Valid 237983470316 41 42 39
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

theorem at56214411177 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 56214411177+2^39*v
    let C := gap9.donor t
    let B := parent t
    512*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases gap9Valid 56214411177 42 41 39
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

theorem at106484290203 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 106484290203+2^39*v
    let C := gap9.donor t
    let B := parent t
    512*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases gap9Valid 106484290203 42 34 39
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

theorem at154297140891 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 154297140891+2^39*v
    let C := gap9.donor t
    let B := parent t
    512*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases gap9Valid 154297140891 42 41 39
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

#print axioms at237983470316
#print axioms at56214411177
#print axioms at106484290203
#print axioms at154297140891
end CollatzConjecture.PureFixedOffsetCap42
