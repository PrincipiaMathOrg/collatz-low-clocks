import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314JointPriceDescent

open Row314CostedPointed (K)
open Row314CriticalOriginal (old L)
open Row314CommonRank (parent)
open Row314RepriceLower (DirectImages)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TwoFamilyIndependentPointed (fee)
open Row314OwnOneFullGradeTable (grade)
open Row314SmallerTransfers (Meets)
open private stock Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048

abbrev Joint (b : ℕ) := ReachesOne b ∧ ReachesOne (9*b-1)

def Attached (x d : ℕ) : Prop := Meets x d ∨ Meets x (9*d-1)

/-- The original caller keeps its actual grade even when grade is one. -/
theorem off_shield_floor {b : ℕ} (row : b%576=82) (unmarked : ¬Discounted b)
    (off : ¬Shield b) : K*2^128*b ≤ old b := by
  classical
  obtain ⟨h,addr,even⟩ : ∃ h, b=parent h ∧ h%2=0 :=
    ⟨b/288,by unfold parent; omega,by omega⟩
  have live : ThreeRow224Price.Live b := by
    rw [addr]
    exact Row314OwnOneTwinVariableClock.own1_live even
  have stockEq : stock b=fee b*b := ThreeRow314Price.at_open314 live (by omega)
  have ret : old b=K*stock b := Row314CostlyTerminalLift.at_retained unmarked
  have floor : 2^128 ≤ Row314FootRank.factor (grade (Row314FootRank.idx b)) := by
    calc
      2^128 = Row314FootRank.factor 1 := by decide
      _ ≤ _ := Row314FootRank.factor_mono (Row314OwnOneFullGradeTable.positive _)
  rw [ret,stockEq]
  delta fee
  rw [Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_grade grade row off,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right b (Nat.mul_le_mul_left K floor)

private theorem direct_row {d : ℕ} (member : DirectImages d) : d%576=82 := by
  cases member <;> omega

/-- The direct donor and its caller use the same original Batch price. -/
theorem direct_cheaper {b d : ℕ} (row : b%576=82) (unmarked : ¬Discounted b)
    (off : ¬Shield b) (member : DirectImages d) (fit : d<2^98*b) : old d<old b := by
  calc
    old d ≤ L*d := Row314CriticalOriginal.cap_shield (direct_row member)
      (Row314CarrySixShield.direct member)
    _ < L*(2^98*b) := Nat.mul_lt_mul_of_pos_left fit Row314CriticalOriginal.lp
    _ = K*2^128*b := by
      change (K*2^30)*(2^98*b)=K*2^128*b
      calc
        (K*2^30)*(2^98*b) = K*(2^30*2^98)*b := by ac_rfl
        _ = _ := by rfl
    _ ≤ old b := off_shield_floor row unmarked off

private theorem reaches_of_attached {x d : ℕ} (link : Attached x d) (both : Joint d) :
    ReachesOne x := by
  rcases link with first | second
  · exact (meet_labels invariant first).mpr both.1
  · exact (meet_labels invariant second).mpr both.2

/-- Select the donor at the failing physical arm, including when both arms fail. -/
theorem earlier {b dL dU : ℕ} (row : b%576=82) (unmarked : ¬Discounted b) (off : ¬Shield b)
    (lo : DirectImages dL) (hi : DirectImages dU) (sizeL : dL<2^98*b) (sizeU : dU<2^98*b)
    (atL : Attached b dL) (atU : Attached (9*b-1) dU) (failure : ¬Joint b) :
    ∃ d, (d=dL ∨ d=dU) ∧ DirectImages d ∧ d%576=82 ∧ old d<old b ∧ ¬Joint d := by
  classical
  by_cases low : ReachesOne b
  · refine ⟨dU,Or.inr rfl,hi,direct_row hi,direct_cheaper row unmarked off hi sizeU,?_⟩
    intro both
    exact failure ⟨low,reaches_of_attached atU both⟩
  · refine ⟨dL,Or.inl rfl,lo,direct_row lo,direct_cheaper row unmarked off lo sizeL,?_⟩
    exact fun both => low (reaches_of_attached atL both)

/-- The price induction needs one attached donor for each arm of this buyer. -/
theorem joint_of_prior {b dL dU : ℕ} (row : b%576=82) (unmarked : ¬Discounted b)
    (off : ¬Shield b) (lo : DirectImages dL) (hi : DirectImages dU)
    (sizeL : dL<2^98*b) (sizeU : dU<2^98*b)
    (atL : Attached b dL) (atU : Attached (9*b-1) dU)
    (prior : ∀ d, d%576=82 → old d<old b → Joint d) : Joint b := by
  classical
  by_contra bad
  obtain ⟨d,_,_,dr,small,fail⟩ := earlier row unmarked off lo hi sizeL sizeU atL atU bad
  exact fail (prior d dr small)

#print axioms off_shield_floor
#print axioms direct_cheaper
#print axioms earlier
#print axioms joint_of_prior

end CollatzConjecture.Row314JointPriceDescent
