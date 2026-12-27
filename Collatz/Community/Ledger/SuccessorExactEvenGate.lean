import Collatz.Community.Ledger.ExactEvenGatePrice
import Collatz.Community.Ledger.HeightThreeNormalForm
import Collatz.Community.Ledger.ThreeHeightSixFullRank
import Collatz.Community.Ledger.HeightThreeCurrentWallet

namespace CollatzConjecture.SuccessorExactEvenGate
open TriplingNineStackedThree
open private cap off_price earlier_floor from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private cheap_actual224 from Collatz.Community.Ledger.ThreeSharedEndpointRank

set_option exponentiation.threshold 600

def rate : ℕ := cap*weight 5

theorem price (k : ℕ) :
    ThreeHeightSixRank.W (10+288*k)=rate*(10+288*k) := by
  let c:=10+288*k
  have off : ¬Bottom c := by unfold Bottom;dsimp [c];omega
  have tierC : tier c=5 := by simp [tier,show c%144=10 by dsimp [c];omega]
  change ThreeHeightSixRank.W c=rate*c
  rw [off_price c off]
  unfold rank
  rw [ite_eq_left (ExactEvenGatePrice.free k),tierC]
  unfold rate
  ring

theorem exactBudget {x b : ℕ} (pos : 0<x) :
    (∀ k, 10+288*k<196609*x →
      ThreeHeightSixRank.W (10+288*k)<ThreeHeightSixRank.W b) ↔
    rate*ExactEvenGatePrice.last x<ThreeHeightSixRank.W b := by
  constructor
  · intro all
    have h:=all ((196609*x-11)/288) (ExactEvenGatePrice.maximum pos).1
    rwa [price] at h
  intro bound k fit
  rw [price]
  exact (Nat.mul_le_mul_left rate (((ExactEvenGatePrice.maximum pos).2 k).mp fit)).trans_lt bound

theorem callerPrice (j : ℕ) :
    ThreeHeightSixRank.W (244+576*j)=4617*(244+576*j) := by
  let b:=244+576*j
  have row : b%288=244 := by dsimp [b];omega
  have mod303 : b%144≠91 := by dsimp [b];omega
  have div : b/288=2*j := by dsimp [b];omega
  have no4 : ¬16∣56+72*(b/288) := by
    rw [div]
    rintro ⟨v,hv⟩
    omega
  have no8 : ¬2^8∣56+72*(b/288) := fun h =>
    no4 ((Nat.pow_dvd_pow 2 (by decide : 4≤8)).trans h)
  have no13 : ¬2^13∣56+72*(b/288) := fun h =>
    no4 ((Nat.pow_dvd_pow 2 (by decide : 4≤13)).trans h)
  have no21 : ¬2^21∣b-20 := by
    intro h
    have h' : 64∣b-20 := (Nat.pow_dvd_pow 2 (by decide : 6≤21)).trans h
    obtain ⟨v,hv⟩:=h'
    dsimp [b] at hv
    omega
  have cheap : ThreeCompanionSevenRank.Cheap7 b := Or.inl ⟨row,no8⟩
  have cheapShift : ThreeDeepShiftRank.Cheap b := Or.inl ⟨row,no8⟩
  have separate : ¬ThreeHeightSixGateCertificates.Height6 b := fun h=>mod303 h.1
  have allRows : (b%288=244 ∧ ¬2^13∣56+72*(b/288)) ∨
      (b%144=91 ∧ ¬2^12∣3*b-1 ∧ b%82944≠11035 ∧ ¬ThreeHeightFourNineRank.Nine b) ∨
      b%9437184=6010930 := Or.inl ⟨row,no13⟩
  have fourNine : (b%288=244 ∧ ¬2^21∣b-20) ∨
      (b%144=91 ∧ ¬2^21∣3*b-1 ∧ b%82944≠11035 ∧ ¬ThreeHeightFourNineRank.Nine b) ∨
      b%9437184=6010930 := Or.inl ⟨row,no21⟩
  change ThreeHeightSixRank.W b=4617*b
  calc
    _ = ThreeCompanionSevenRank.W b := by
      change (if ThreeCompanionSevenRank.Cheap7 b ∧ ¬ThreeHeightSixGateCertificates.Height6 b
        then ThreeCompanionSevenRank.W b else ThreeCompanionSevenRank.K*ThreeCompanionSevenRank.W b) = _
      exact ite_eq_left ⟨cheap,separate⟩
    _ = ThreeDeepShiftRank.W b := by
      change (if ThreeCompanionSevenRank.Cheap7 b
        then ThreeDeepShiftRank.W b else ThreeCompanionSevenRank.K*ThreeDeepShiftRank.W b) = _
      exact ite_eq_left cheap
    _ = ThreeAllRowsDropRank.W b := by
      change (if ThreeDeepShiftRank.Cheap b
        then ThreeAllRowsDropRank.W b else ThreeDeepShiftRank.K*ThreeAllRowsDropRank.W b) = _
      exact ite_eq_left cheapShift
    _ = ThreeHeightFourNineRank.W b := by
      change (if (b%288=244 ∧ ¬2^13∣56+72*(b/288)) ∨
        (b%144=91 ∧ ¬2^12∣3*b-1 ∧ b%82944≠11035 ∧ ¬ThreeHeightFourNineRank.Nine b) ∨
        b%9437184=6010930 then ThreeHeightFourNineRank.W b else 16777216*ThreeHeightFourNineRank.W b) = _
      exact ite_eq_left allRows
    _ = ThreeHeightFourTransferRank.W b := by
      change (if (b%288=244 ∧ ¬2^21∣b-20) ∨
        (b%144=91 ∧ ¬2^21∣3*b-1 ∧ b%82944≠11035 ∧ ¬ThreeHeightFourNineRank.Nine b) ∨
        b%9437184=6010930 then ThreeHeightFourTransferRank.W b else 1048576*ThreeHeightFourTransferRank.W b) = _
      exact ite_eq_left fourNine
    _ = 57*ThreeSharedEndpointRank.W b := by
      change (if b%144=91 ∧ ¬2^21∣3*b-1 ∧ b%82944≠11035
        then ThreeSharedEndpointRank.W b else 57*ThreeSharedEndpointRank.W b) = _
      exact ite_eq_right (fun h=>mod303 h.1)
    _ = 4617*b := by
      rw [show b=244+288*(2*j) by dsimp [b];omega,
        cheap_actual224 (2*j) (by omega) (by omega)]
      ring

theorem budget462 (j : ℕ) {x : ℕ} (pos : 0<x) (cost : 2^462*x<244+576*j) :
    rate*ExactEvenGatePrice.last x<ThreeHeightSixRank.W (244+576*j) := by
  rw [callerPrice]
  calc
    _ ≤ rate*(196609*x) := Nat.mul_le_mul_left _ (ExactEvenGatePrice.maximum pos).1.le
    _ = (rate*196609)*x := (Nat.mul_assoc ..).symm
    _ ≤ (4617*2^462)*x := Nat.mul_le_mul_right _ (by decide +kernel)
    _ = 4617*(2^462*x) := Nat.mul_assoc ..
    _ < _ := Nat.mul_lt_mul_of_pos_left cost (by decide)

private theorem lastQuarter (x : ℕ) (pos : 0<x) : x≤ExactEvenGatePrice.last x := by
  unfold ExactEvenGatePrice.last
  omega

theorem quarterLast (j : ℕ) :
    ThreeHeightSixRank.W (244+576*j)<rate*ExactEvenGatePrice.last ((244+576*j)/4) := by
  rw [callerPrice]
  let b:=244+576*j
  let x:=b/4
  have pos : 0<x := by dsimp [x,b];omega
  have bo : 4*x=b := by dsimp [x,b];omega
  have room := lastQuarter x pos
  change 4617*b<rate*ExactEvenGatePrice.last x
  calc
    _ = (4617*4)*x := by rw [←bo,←Nat.mul_assoc]
    _ < rate*x := Nat.mul_lt_mul_of_pos_right (by decide +kernel) pos
    _ ≤ _ := Nat.mul_le_mul_left _ room

theorem quarterUnaffordable (j : ℕ) :
    ¬ (∀ k, 10+288*k<196609*((244+576*j)/4) →
      ThreeHeightSixRank.W (10+288*k)<ThreeHeightSixRank.W (244+576*j)) := by
  intro all
  have pos : 0<(244+576*j)/4 := by omega
  exact (not_lt_of_ge (quarterLast j).le) ((exactBudget pos).1 all)

theorem quarterOriginalUnaffordable (j : ℕ) :
    ¬ (∀ k, 10+288*k<196609*((244+576*j)/4) →
      EvenCoverActualParent.W (10+288*k)<EvenCoverActualParent.W (244+576*j)) := by
  intro all
  let b:=244+576*j
  let x:=b/4
  have pos : 0<x := by dsimp [x,b];omega
  have bo : 4*x=b := by dsimp [x,b];omega
  have payment := (ExactEvenGatePrice.exact (B:=b) pos).1 all
  change ExactEvenGatePrice.rate*ExactEvenGatePrice.last x<
    EvenCoverActualParent.W (HeightThreeNormalForm.source j) at payment
  rw [HeightThreeNormalForm.price] at payment
  have no : 81000*b≤ExactEvenGatePrice.rate*ExactEvenGatePrice.last x := calc
    _ = (81000*4)*x := by rw [←bo,←Nat.mul_assoc]
    _ ≤ ExactEvenGatePrice.rate*x := Nat.mul_le_mul_right _ (by decide +kernel)
    _ ≤ _ := Nat.mul_le_mul_left _ (lastQuarter x pos)
  exact (not_lt_of_ge no) payment

private theorem endpointRate : rate*196609≤81*2^468 := by decide +kernel

theorem budget468 {x b : ℕ} (bot : Bottom b) (pos : 0<x) (cost : 2^468*x<b) :
    rate*ExactEvenGatePrice.last x<ThreeHeightSixRank.W b := by
  have floor : 81*b≤ThreeHeightSixRank.W b := by
    have older:=earlier_floor b bot
    change 81*b≤(if ThreeCompanionSevenRank.Cheap7 b ∧ ¬ThreeHeightSixGateCertificates.Height6 b
      then ThreeCompanionSevenRank.W b else ThreeCompanionSevenRank.K*ThreeCompanionSevenRank.W b)
    split
    · exact older
    · exact older.trans (Nat.le_mul_of_pos_left _ (by decide +kernel))
  calc
    _ ≤ rate*(196609*x) := Nat.mul_le_mul_left _ (ExactEvenGatePrice.maximum pos).1.le
    _ = (rate*196609)*x := (Nat.mul_assoc ..).symm
    _ ≤ (81*2^468)*x := Nat.mul_le_mul_right _ endpointRate
    _ = 81*(2^468*x) := Nat.mul_assoc ..
    _ < 81*b := Nat.mul_lt_mul_of_pos_left cost (by decide)
    _ ≤ _ := floor

theorem wallet {b x : ℕ} {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P b)
    (pos : 0<x) (cash : rate*ExactEvenGatePrice.last x<ThreeHeightSixRank.W b) :
    P x ↔ P 1 := by
  apply EvenCoverActualParent.wallet inv below pos
  intro k fit
  exact (exactBudget pos).2 cash k fit

#print axioms exactBudget
#print axioms callerPrice
#print axioms budget462
#print axioms quarterLast
#print axioms quarterUnaffordable
#print axioms quarterOriginalUnaffordable
#print axioms budget468
#print axioms wallet
end CollatzConjecture.SuccessorExactEvenGate
