import Collatz.Community.Ledger.Lower16OwnerCrossed
namespace CollatzConjecture.Lower16OwnerMiddlePrice
open Lower16SiblingPrice (stock fee)
open Row314FootRank (Foot)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
theorem fits {L c : ℕ} (five : c%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised c) (f : Foot c) :
    stock L c ≤ 2^65*c :=by
  have eq : c=2098+2304*(c/2304) :=by omega
  have live : ThreeRow224Price.Live c :=by rw [eq];exact Original54CrossedRank.h2live _
  have price : fee c≤2^65 :=by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade c≤_
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.of_foot (A:=LowDonors) (X:=Donors) grade five nr f
  change ThreeRow314Price.weight L fee _ c≤_
  rw [ThreeRow314Price.at_open314 live (by omega)]
  exact Nat.mul_le_mul_right _ price
#print axioms fits
end CollatzConjecture.Lower16OwnerMiddlePrice
