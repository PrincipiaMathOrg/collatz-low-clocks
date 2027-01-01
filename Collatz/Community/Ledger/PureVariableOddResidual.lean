import Collatz.Community.Ledger.PureVariableOddPayment

namespace CollatzConjecture.PureVariableOddResidual
open TriplingNineStackedThree
open PureVariableOddPayment (raw Receipt)
open private fromRaw from Collatz.Community.Ledger.PureVariableOddPayment

def covered (b : ℕ) : Prop :=
  ∃ h t n : ℕ, b=(2:ℕ)^(812+66*t)-12 ∧
    (raw 729 1181 15 h t n ∨ raw 243 415 16 h t n)

theorem pay {b : ℕ} {P : ℕ→Prop} (hit : covered b)
    (inv : ∀ j,P j ↔ P (shortcutStep j))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P b) :
    P b ↔ P (9*b-1) := by
  obtain ⟨h,t,n,rfl,cert⟩ := hit
  have receipt : Receipt h t := by
    rcases cert with hc|hc
    · exact fromRaw 729 1181 15 2631 74 h t n (by decide +kernel) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun c z q ca ez sp => PureVariableOddContacts.crossed667 h c z q ca ez sp) hc
    · exact fromRaw 243 415 16 877 10 h t n (by decide +kernel) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun c z q ca ez sp => PureVariableOddContacts.crossed91 h c z q ca ez sp) hc
  obtain ⟨_,_,_,label⟩ := receipt
  exact (label inv).2 below

theorem criterion {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k, ¬2^8 ∣ 56 + 72 * k → ¬HeightThreeResidualRank.covered k →
        ¬PureCurrentResidualRank.covered k → ¬PureGradeBookAffordability.BookRow (244 + 288 * k) →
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
  rw [PureGradeBookAffordability.criterion inv]
  constructor
  · rintro ⟨row,rest⟩
    exact ⟨fun k a b c d _ below => row k a b c d below,rest⟩
  · rintro ⟨row,rest⟩
    refine ⟨?_,rest⟩
    intro k a b c d below
    by_cases hit : covered (244+288*k)
    · exact pay hit inv below
    · exact row k a b c d hit below

#print axioms criterion
end CollatzConjecture.PureVariableOddResidual
