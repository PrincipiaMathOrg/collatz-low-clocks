import Collatz.Community.Ledger.Lower16OwnerMiddlePrice
namespace CollatzConjecture.Lower16OwnerFootReversed0
open Lower16OwnerOldPaid (Cell d)
open Lower16OwnerCrossed (Purchases buy)
open NativeProfileFlow (companion)
open Lower16OwnerMiddlePrice (fits)
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096
def cell0 : Cell:=⟨621057,1594323,1079087200371161650,2770135983297921024,29,47,2^65⟩
theorem purchase0 : Purchases cell0 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(1079087200371161650+2770135983297921024*t)
  apply fits (by change (1079087200371161650+2770135983297921024*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell0];omega
  · exact companion .of6561_3174 7 (by decide +kernel) 1079087200371161650 2770135983297921024 (by decide +kernel) t
#print axioms purchase0
end CollatzConjecture.Lower16OwnerFootReversed0
