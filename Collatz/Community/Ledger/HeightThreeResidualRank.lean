import Collatz.Community.Ledger.HeightThreeCurrentWallet
import Collatz.Community.Ledger.HeightThreeNamedClass
import Collatz.Community.Ledger.HeightThreeDyadicCount
namespace CollatzConjecture.HeightThreeResidualRank
open ThreeHeightSixRank
open ThreeHeightFourNineRank (Nine)
open HeightThreeDyadicCover TriplingNineStackedThree
/-- Row index k is twice j on precisely the height-three slice. -/
def covered (k : ℕ) : Prop := ∃ n j : ℕ, 256≤n ∧ k=2*j ∧ accepts n j

theorem old_duty (j : ℕ) : ¬2^8∣56+72*(2*j) := by omega

theorem named (n q : ℕ) (large : 256≤n) :
    covered (2*(2^(100*n-1)+2^(100*n)*q)) :=
  ⟨n,_,large,rfl,HeightThreeNamedClass.named n q large⟩

theorem criterion {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    ((∀ k, ¬2^8∣56+72*k → ¬covered k →
      TriplingAgreementBelowWith W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
    (∀ i, ¬2^6∣272+432*i → i%576≠76 → ¬Nine (91+144*i) →
      TriplingAgreementBelowWith W P (91+144*i) →
      (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
    (∀ h, ¬ (2^6∣46+162*h ∨ 2^7∣56+216*h ∨
      ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
      TriplingAgreementBelowWith W P (82+288*h) →
      (P (82+288*h) ↔ P (9*(82+288*h)-1)))) := by
  rw [ThreeHeightSixRank.residue_agreement_iff_remaining inv]
  constructor
  · rintro ⟨row,rest⟩
    exact ⟨fun k h _ => row k h,rest⟩
  · rintro ⟨row,rest⟩
    refine ⟨?_,rest⟩
    intro k old below
    by_cases yes : covered k
    · obtain ⟨n,j,big,rfl,mask⟩:=yes
      have e : 244+288*(2*j)=244+576*j := by ring
      rw [e] at below ⊢
      exact HeightThreeCurrentWallet.pay inv big mask below
    · exact row k old yes below

#print axioms criterion
end CollatzConjecture.HeightThreeResidualRank
