import Collatz.Community.Ledger.PureStrongClasses

/-!
# The seed-book classes are strong classes

Every class removed by `PureCurrentResidualRank` (the twelve `PureCurrentSeedBook` receipts)
is also a `PureStrongClasses.strong` class: `PureCurrentResidualRank.covered ⊆ strong`.
So `PureStrongClasses.criterion` holds with the `¬PureCurrentResidualRank.covered` hypothesis
dropped (`criterion_strong`): one uniform "strong receipt" removal covers both the seed book
and every later receipt (`t = 192, 511, 1024, 4096`, …).
-/

namespace CollatzConjecture.PureStrongSubsumes
open TriplingNineStackedThree ThreeHeightSixRank
open ThreeHeightFourNineRank (Nine)

theorem covered_strong {k : ℕ} (h : PureCurrentResidualRank.covered k) :
    PureStrongClasses.strong k := by
  obtain ⟨v, q, rfl⟩ := h
  exact ⟨_, _, _, q, PureCurrentSeedBook.verified v, rfl⟩

/-- `PureStrongClasses.criterion` without the seed-book hypothesis. -/
theorem criterion_strong {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    ((∀ k, ¬2^8∣56+72*k → ¬HeightThreeResidualRank.covered k → ¬PureStrongClasses.strong k →
      TriplingAgreementBelowWith W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
    (∀ i, ¬2^6∣272+432*i → i%576≠76 → ¬Nine (91+144*i) →
      TriplingAgreementBelowWith W P (91+144*i) →
      (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
    (∀ h, ¬ (2^6∣46+162*h ∨ 2^7∣56+216*h ∨
      ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
      TriplingAgreementBelowWith W P (82+288*h) →
      (P (82+288*h) ↔ P (9*(82+288*h)-1)))) := by
  rw [PureStrongClasses.criterion inv]
  constructor
  · rintro ⟨row, rest⟩
    exact ⟨fun k a b s below => row k a b (fun c => s (covered_strong c)) s below, rest⟩
  · rintro ⟨row, rest⟩
    exact ⟨fun k a b _ s below => row k a b s below, rest⟩

#print axioms covered_strong
#print axioms criterion_strong
end CollatzConjecture.PureStrongSubsumes
