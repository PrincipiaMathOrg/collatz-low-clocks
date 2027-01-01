import Collatz.Community.Ledger.PureConsecutiveResidual
import Collatz.Community.Ledger.PureConsecutiveReturn240

namespace CollatzConjecture.PureConsecutiveResidual240
open TriplingNineStackedThree PureOriginalClassLift

def covered (b : ℕ) : Prop :=
  ∃ t q, 240 ≤ t ∧ t<288 ∧ b=originalClass t q

theorem pay {b : ℕ} {P : ℕ → Prop} (hit : covered b)
    (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P b) :
    P b ↔ P (9*b-1) := by
  obtain ⟨t,q,lo,hi,rfl⟩:=hit
  exact PureConsecutiveReturn.currentPay t q
    (PureConsecutiveReturn240.certificates t lo hi).1 inv below

theorem payOriginal {b : ℕ} {P : ℕ → Prop} (hit : covered b)
    (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P b) :
    P b ↔ P (9*b-1) := by
  obtain ⟨t,q,lo,hi,rfl⟩:=hit
  exact PureConsecutiveReturn.originalPay t q
    (PureConsecutiveReturn240.certificates t lo hi).2 inv below

theorem criterion {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k, ¬2^8 ∣ 56 + 72 * k → ¬HeightThreeResidualRank.covered k →
        ¬PureCurrentResidualRank.covered k → ¬PureGradeBookAffordability.BookRow (244 + 288 * k) →
        ¬PureVariableOddResidual.covered (244 + 288 * k) →
        ¬PureOddPhaseBook.covered (244 + 288 * k) →
        ¬PureScaledPhaseBounds.covered (244 + 288 * k) →
        ¬PureScaledPhase243.covered (244 + 288 * k) →
        ¬PureScaledPhase729.covered (244 + 288 * k) →
        ¬PureConsecutiveResidual.covered (244 + 288 * k) →
        ¬covered (244 + 288 * k) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
    (∀ i, ¬2^6 ∣ 272 + 432 * i → i % 576 ≠ 76 →
        ¬ThreeHeightFourNineRank.Nine (91 + 144 * i) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
    (∀ h, ¬ (2^6 ∣ 46 + 162 * h ∨ 2^7 ∣ 56 + 216 * h ∨
        ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧
          (3 ^ (g + 8) * w) % 32 = 19) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  rw [PureConsecutiveResidual.criterion inv]
  constructor
  · rintro ⟨row,rest⟩
    exact ⟨fun k a b c d e f g j m old _ below => row k a b c d e f g j m old below,rest⟩
  · rintro ⟨row,rest⟩
    refine ⟨?_,rest⟩
    intro k a b c d e f g j m old below
    by_cases hit : covered (244+288*k)
    · exact pay hit inv below
    · exact row k a b c d e f g j m old hit below


#print axioms criterion
#print axioms payOriginal
end CollatzConjecture.PureConsecutiveResidual240
