import Collatz.Community.Ledger.OriginalH1PriceInjection
namespace CollatzConjecture.OriginalRetainedFirstPrice
open Row314CommonRank (Guard parent)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314OwnOneFullGradeTable (grade)
open Row314FootRank (factor idx)
open FifthBatchPhysical (cost stock)
open private live_of_guard from Collatz.Community.Ledger.Row314CommonRank

theorem floor {b : ℕ} (row : b%576=82) : 2^30≤fee b := by
  change 2^30≤Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade b
  rw [Row314TwoFamilyPrice.off_six grade (by omega)]
  by_cases flat : Shield b
  · rw [Row314FlexiblePrice.at_low grade row flat];rfl
  · rw [Row314FlexiblePrice.at_grade grade row flat]
    unfold factor
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem actual (extra : ℕ→Prop) {h : ℕ} (guard : Guard h) (row : parent h%576=82) :
    cost extra (parent h)=parent h ∨ K*(2^30*parent h)≤cost extra (parent h) := by
  classical
  by_cases marked : Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra (parent h)
  · exact .inl (Row314CostlyTerminalLift.at_discount marked)
  right
  have base : cost extra (parent h)=K*stock (parent h) := Row314CostlyTerminalLift.at_retained marked
  have phys : stock (parent h)=fee (parent h)*parent h :=
    ThreeRow314Price.at_open314 (live_of_guard guard) (by unfold parent;omega)
  rw [base,phys]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (floor row))

#print axioms floor
#print axioms actual
end CollatzConjecture.OriginalRetainedFirstPrice
