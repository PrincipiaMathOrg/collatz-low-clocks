import Collatz.Community.Ledger.ThreeHeightFourNineRank

/- A complete height-one row314 progression, transferred from an alternative
profile certificate. All helpers use the already landed Nine rank. -/
namespace CollatzConjecture.ThreeHeightOneLeafTransfer
open TriplingNineStackedThree ThreeOriginalPrices ThreeSourceNormalForms
open TriplingAffineRoute TriplingTowerForkRoute
open private cheap224_price cheap303_price full Cheap
  from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private scale314 from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem caller_price (u : ℕ) :
    ThreeHeightFourNineRank.W (497746+746496*u)=14523826176*(497746+746496*u) := by
  have nc : ¬Cheap (497746+746496*u) := by
    rintro (⟨bad,_⟩|⟨bad,_,_,_⟩|bad) <;> omega
  rw [full _ nc]
  have form : 497746+746496*u=82+288*(1728+2592*u) := by ring
  rw [form,scale314]
  have stop : ¬4 ∣ 46+162*(1728+2592*u) := by omega
  have hi : ¬2^20 ∣ 46+162*(1728+2592*u) := by
    intro h
    exact stop ((by decide : (4:ℕ)∣2^20).trans h)
  have shared : ThreeSharedEndpointRank.W (82+288*(1728+2592*u))=
      243*(82+288*(1728+2592*u)) := by
    have q : (82+288*(1728+2592*u))/288=1728+2592*u := by omega
    unfold ThreeSharedEndpointRank.W
    rw [q,ite_eq_right (by
      rintro (off|⟨bad,_,_⟩|⟨bad,_⟩|⟨_,bad⟩)
      · exact off (Or.inr (Or.inr (by omega)))
      · omega
      · omega
      · exact hi bad),ite_eq_right (by rintro ⟨_,bad,_⟩;exact stop bad),
      residueRank_314,ite_eq_right (by omega)]
  rw [shared]
  ring

private theorem first_price (u : ℕ) :
    ThreeHeightFourNineRank.W (100679860+150994944*u)<
      ThreeHeightFourNineRank.W (497746+746496*u) := by
  have low : ¬2^19∣56+72*(349582+524288*u) := by
    intro h
    have small := (by decide : (16:ℕ)∣2^19).trans h
    omega
  have p := cheap224_price (349582+524288*u) low
  have form : 244+288*(349582+524288*u)=100679860+150994944*u := by ring
  rw [form] at p
  rw [caller_price]
  omega

private theorem second_price (u : ℕ) :
    ThreeHeightFourNineRank.W (2416316635+3623878656*u)<
      ThreeHeightFourNineRank.W (497746+746496*u) := by
  have form : 91+144*(16779976+25165824*u)=2416316635+3623878656*u := by ring
  have low : ¬2^21∣272+432*(16779976+25165824*u) := by
    intro h
    have small := (by decide : (32:ℕ)∣2^21).trans h
    omega
  have mark : (91+144*(16779976+25165824*u))%82944≠11035 := by omega
  have nn : ¬ThreeHeightFourNineRank.Nine (91+144*(16779976+25165824*u)) := by
    unfold ThreeHeightFourNineRank.Nine
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have p := cheap303_price (16779976+25165824*u) low mark nn (by omega)
  rw [form] at p
  rw [p,caller_price]
  omega

private def gate (x : Form) : Bool :=
  decide (x∈[(100679860,150994944),(2416316635,3623878656)])

private theorem new_ray {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (u : ℕ) (below : TriplingAgreementBelowWith ThreeHeightFourNineRank.W P (497746+746496*u)) :
    P (497746+746496*u)↔P (9*(497746+746496*u)-1) := by
  have gates : ∀ x : Form,0<value x u → value x u%9=1 → gate x=true →
      (P (value x u)↔P (9*value x u-1)) := by
    intro x px ax ok
    apply below _ px ax
    simp only [gate,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl | rfl
    · exact first_price u
    · exact second_price u
  have lower := walk_label hp gates [1, 0, 0, 0, 0, 3, 0, 0, 3, 0, 3, 0, 0, 3, 0, 0, 4, 2, 2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 3, 0, 0, 0, 0] (497746,746496) (816427696,1224440064) (by decide +kernel)
  have upper := walk_label hp gates [2, 1, 2, 1, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 3, 0, 5, 2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1] (4479713,6718464) (816427696,1224440064) (by decide +kernel)
  have eqn : 9*(497746+746496*u)-1=4479713+6718464*u := by omega
  rw [eqn]
  exact lower.trans upper.symm

theorem residue_agreement_iff_remaining
    {P : ℕ → Prop} (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9*n - 1))) ↔
    ((∀ k : ℕ, ¬2^19 ∣ 56 + 72*k →
        TriplingAgreementBelowWith ThreeHeightFourNineRank.W P (244 + 288*k) →
        (P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1))) ∧
     (∀ i : ℕ, ¬2^21 ∣ 272 + 432*i → i % 576 ≠ 76 → ¬ThreeHeightFourNineRank.Nine (91 + 144*i) →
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
    · intro i _ _ _ _
      exact global _ (by omega) (by omega)
    · intro h _ _ _
      exact global _ (by omega) (by omega)
  · rintro ⟨row224,row303,row314⟩
    apply (ThreeHeightFourNineRank.residue_agreement_iff_remaining hp).2
    refine ⟨row224,row303,?_⟩
    intro h unpaid below
    by_cases phase : h%2592=1728
    · have form : 82+288*h=497746+746496*(h/2592) := by omega
      rw [form] at below ⊢
      exact new_ray hp (h/2592) below
    · exact row314 h unpaid phase below

end CollatzConjecture.ThreeHeightOneLeafTransfer
#print axioms CollatzConjecture.ThreeHeightOneLeafTransfer.residue_agreement_iff_remaining
