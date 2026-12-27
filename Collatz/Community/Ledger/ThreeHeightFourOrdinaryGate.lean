import Collatz.Community.Ledger.ThreeHeightOneLeafTransfer

/- The six-step prefixes meet through SignedFiveAdaptive's ordinary plus-four
identity. The entire thirteen-step words are checked here without a gate. -/
namespace CollatzConjecture.ThreeHeightFourOrdinaryGate
open TriplingAffineRoute TriplingTowerForkRoute
open private walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

private def noGate (_ : Form) : Bool := false

private theorem ordinary_ray {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (j : ℕ) : P (63451+73728*j)↔P (9*(63451+73728*j)-1) := by
  have gates : ∀ x : Form,0<value x j → value x j%9=1 → noGate x=true →
      (P (value x j)↔P (9*value x j-1)) := by
    intro x _ _ bad
    simp [noGate] at bad
  have lower := walk_label hp gates [2,2,1,2,2,2,1,1,1,2,2,1,1]
      (63451,73728) (16940,19683) (by decide +kernel)
  have upper := walk_label hp gates [1,2,1,2,2,1,1,1,2,1,1,1,2]
      (571058,663552) (16940,19683) (by decide +kernel)
  have eqn : 9*(63451+73728*j)-1=571058+663552*j := by omega
  rw [eqn]
  exact lower.trans upper.symm

theorem residue_agreement_iff_remaining
    {P : ℕ → Prop} (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9*n - 1))) ↔
    ((∀ k : ℕ, ¬2^19 ∣ 56 + 72*k →
        TriplingAgreementBelowWith ThreeHeightFourNineRank.W P (244 + 288*k) →
        (P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1))) ∧
     (∀ i : ℕ, ¬2^21 ∣ 272 + 432*i → i % 576 ≠ 76 → ¬ThreeHeightFourNineRank.Nine (91 + 144*i) → i % 512 ≠ 440 →
        TriplingAgreementBelowWith ThreeHeightFourNineRank.W P (91 + 144*i) →
        (P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1))) ∧
     (∀ h : ℕ, ¬((2^20 ∣ 46 + 162*h) ∨ (2^61 ∣ 56 + 216*h) ∨
          (∃ g w : ℕ, 3*(82 + 288*h) = 278 + 4^(g+11)*w ∧ (3^(g+8)*w) % 32 = 19)) → h % 2592 ≠ 1728 →
        TriplingAgreementBelowWith ThreeHeightFourNineRank.W P (82 + 288*h) →
        (P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1)))) := by
  constructor
  · intro global
    refine ⟨?_,?_,?_⟩
    · intro k _ _
      exact global _ (by omega) (by omega)
    · intro i _ _ _ _ _
      exact global _ (by omega) (by omega)
    · intro h _ _ _
      exact global _ (by omega) (by omega)
  · rintro ⟨row224,row303,row314⟩
    apply (ThreeHeightOneLeafTransfer.residue_agreement_iff_remaining hp).2
    refine ⟨row224,?_,row314⟩
    intro i low old nn below
    by_cases phase : i%512=440
    · have form : 91+144*i=63451+73728*(i/512) := by omega
      rw [form]
      exact ordinary_ray hp (i/512)
    · exact row303 i low old nn phase below

end CollatzConjecture.ThreeHeightFourOrdinaryGate
#print axioms CollatzConjecture.ThreeHeightFourOrdinaryGate.residue_agreement_iff_remaining
