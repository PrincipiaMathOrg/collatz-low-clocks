import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314OwnerFloorDiscount
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314ReceiverFloor20
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open Row314CriticalOriginal (old)
open Row314CostedPointed (K)
open Row314FootRank (b81_68)
open Row314AffineWordReplay (sound)
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

abbrev buyer (j : ℕ) := 12846783283858+19791209299968*j
abbrev donor (j : ℕ) := 80383057714+123834728448*j

theorem original_parameter (j : ℕ) : buyer j=82+576*(22303443201+2^35*j) := by
  unfold buyer; omega

theorem ticket (j : ℕ) : Row314PositiveFloor.Ticket (donor j) := by
  refine ⟨by unfold donor; omega,by unfold Row314OwnThreeFourFive.Raised donor; omega,?_⟩
  refine Or.inr (Or.inl ⟨969124+1492992*j,?_,?_⟩)
  · change donor j=82+288*(127+288*(969124+1492992*j))
    unfold donor; omega
  · refine ⟨b81_68,.of81_68,b81_68[20]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (82+288*(226+512*(969124+1492992*j)))%24461180928=45058490002%24461180928
    omega

theorem both (j : ℕ) :
    shortcutStep^[20] (buyer j) = donor j ∧
    shortcutStep^[20] (9*buyer j-1) = 9*donor j-1 := by
  refine ⟨sound 20 _ _ _ _ (by decide +kernel) j,?_⟩
  have upper : 9*buyer j-1=115621049554721+178120883699712*j := by unfold buyer; omega
  have target : 9*donor j-1=723447519425+1114512556032*j := by unfold donor; omega
  rw [upper,target]
  exact sound 20 _ _ _ _ (by decide +kernel) j

private theorem label {P : ℕ→Prop} (inv : ∀n,P n ↔ P (shortcutStep n))
    (n k : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k h => rw [Function.iterate_succ_apply'];exact h.trans (inv _)

theorem original (j : ℕ) {P : ℕ→Prop} (inv : ∀n,P n ↔ P (shortcutStep n))
    (room : K*2^30*buyer j ≤ old (buyer j))
    (prior : Row314CommonRank.Below old P (buyer j)) : ThreeLowPairRank.Q P (buyer j) := by
  have small : donor j < 2^30*buyer j := by unfold donor buyer;omega
  have price := (Row314PositiveFloor.cap (ticket j)).trans_lt
    (Nat.mul_lt_mul_of_pos_left small (show 0<K from Nat.succ_pos _))
  have cost : old (donor j)<old (buyer j) := price.trans_le (by simpa only [Nat.mul_assoc] using room)
  have bought := prior (donor j) (by unfold donor;omega) (by unfold donor;omega) cost
  obtain ⟨lo,hi⟩ := both j
  have l:=label inv (buyer j) 20
  have h:=label inv (9*buyer j-1) 20
  rw [lo] at l
  rw [hi] at h
  exact l.trans (bought.trans h.symm)

theorem original_of_unmarked (j : ℕ) (off : ¬Row314NestedSiblingRule.Mark Extra (buyer j))
    {P : ℕ→Prop} (inv : ∀n,P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below old P (buyer j)) : ThreeLowPairRank.Q P (buyer j) := by
  by_cases held : Row314TwoFamilyIndependentFootprints.Shield (buyer j)
  · have fee := Row314CriticalOriginal.at_shield (b:=buyer j) (by unfold buyer;omega) held off
    exact original j inv fee.ge prior
  · have own : Row314OwnTwoLift.OwnOne (buyer j) := by
      unfold Row314OwnTwoLift.OwnOne buyer
      constructor <;> omega
    exact Row314OwnerFloorDiscount.unmarked_unshielded inv own held off prior

#print axioms original_of_unmarked
#print axioms ticket
#print axioms both
#print axioms original
end CollatzConjecture.Row314ReceiverFloor20
