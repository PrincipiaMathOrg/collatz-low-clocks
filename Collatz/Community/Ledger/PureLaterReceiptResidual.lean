import Collatz.Community.Ledger.PureBelowQuarterResidual
import Collatz.Community.Ledger.PureLaterBoth192

namespace CollatzConjecture.PureLaterReceiptResidual
open TriplingNineStackedThree MixedLateSquare

/-- A pure parent with affordable endpoints on both arms. -/
def covered (b : ℕ) : Prop :=
  ∃ t : ℕ, b = source t ∧
    PureLaterRankTransfer.PaidExit t (PureSuccessorLower5120.lowerExit t) ∧
    PureLaterRankTransfer.PaidExit t (PureExitSandwich.U (grade t))

theorem pay {b : ℕ} {P : ℕ → Prop} (hit : covered b)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P b) :
    P b ↔ P (9*b-1) := by
  obtain ⟨t, rfl, lower, upper⟩ := hit
  exact (PureLaterRankTransfer.bothRanks lower upper inv).2 below

theorem early (t : ℕ) (hi : t < 192) : covered (source t) :=
  ⟨t, rfl, PureLaterBoth192.certificates t hi⟩

/-- The new later receipts join the two existing consecutive banks. -/
theorem earlyComparison (t : ℕ) (hi : t < 288) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) := by
  by_cases h : t < 192
  · exact PureLaterBoth192.pureComparison t h inv
  have pure : source t = PureOriginalClassLift.originalClass t 0 := by
    simp [PureOriginalClassLift.originalClass]
  by_cases m : t < 240
  · have hit : PureConsecutiveResidual.covered (source t) :=
      ⟨t, 0, by omega, m, pure⟩
    exact ⟨PureConsecutiveResidual.payOriginal hit inv, PureConsecutiveResidual.pay hit inv⟩
  have hit : PureConsecutiveResidual240.covered (source t) :=
    ⟨t, 0, by omega, hi, pure⟩
  exact ⟨PureConsecutiveResidual240.payOriginal hit inv, PureConsecutiveResidual240.pay hit inv⟩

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
        ¬PureConsecutiveResidual240.covered (244 + 288 * k) →
        ¬PureSmallerHelperResidual.covered (244 + 288 * k) →
        ¬PureBelowQuarterResidual.covered (244 + 288 * k) →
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
  rw [PureBelowQuarterResidual.criterion inv]
  constructor
  · rintro ⟨row,rest⟩
    exact ⟨fun k a b c d e f g j m old older small quarter _ below => row k a b c d e f g j m old older small quarter below,rest⟩
  · rintro ⟨row,rest⟩
    refine ⟨?_,rest⟩
    intro k a b c d e f g j m old older small quarter below
    by_cases hit : covered (244+288*k)
    · exact pay hit inv below
    · exact row k a b c d e f g j m old older small quarter hit below

#print axioms pay
#print axioms early
#print axioms earlyComparison
#print axioms criterion
end CollatzConjecture.PureLaterReceiptResidual
