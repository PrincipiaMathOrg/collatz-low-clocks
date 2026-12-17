import Collatz.Community.Ledger.Row314Raw14TwoCrests
import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314BatchFloorDoubling

namespace CollatzConjecture.Row314Raw53Whole10277450
open Function
open Row314DirectAffineCoupons (Form val)
open Row314RegisteredCarryCharts (Chart FootEntry UsedEntry source buyer)
open Row314SignedCarryBuyer (Sign Crest)
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)
open Row314Raw53NativePhases (raw)
open Row314RunOneSourceOriginalClient (Witness)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4500000

private def foot_b81_42_0 : FootEntry :=
  ⟨⟨567730,373248⟩, Row314FootRank.b81_42[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_42, .b81_42, .of81_42, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩
private def unit_tickets729_575_0 : UsedEntry :=
  ⟨Row314JointOwnOne.tickets729_575[0]'(by decide +kernel), ⟨Row314JointOwnOne.tickets729_575, .btickets729_575, List.getElem_mem (by decide +kernel)⟩⟩

def leftPositive : Chart := ⟨foot_b81_42_0,unit_tickets729_575_0,(25200918414641,35184372088832),(62294750718,86973087744),10277450,14348907,70,false⟩
private def foot_b81_42_9 : FootEntry :=
  ⟨⟨567730,373248⟩, Row314FootRank.b81_42[9]'(by decide +kernel),
    ⟨Row314FootRank.b81_42, .b81_42, .of81_42, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

def evenNegative : Chart := ⟨foot_b81_42_9,unit_tickets729_575_0,(25200918414641,70368744177664),(62294750718,173946175488),10277450,28697814,75,true⟩

def floorDonor : Form := (303089260922953834205746,680020773533228910772224)

theorem floor_wallet (k : ℕ) : Row314RunOneSourceOriginal.stock (val floorDonor k) = val floorDonor k := by
  apply stock_floor (by dsimp [val,floorDonor]; omega)
    (by unfold Row314OwnThreeFourFive.Raised; dsimp [val,floorDonor]; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_33508,.b41472_33508Path,
    Row314JointInterior.b41472_33508[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (303089260922953834205746+680020773533228910772224*k)%1207959552=2183959090%1207959552
  omega

theorem three_charts : Row314SignedFloorBuyer.check 2924 6561 floorDonor 76 false .plus = true ∧
    Row314SignedCarryBuyer.check leftPositive .plus .zero = true ∧
    Row314Raw14TwoCrests.supported 25 evenNegative .zero .minus = true := by decide +kernel


#print axioms floor_wallet
#print axioms three_charts
end CollatzConjecture.Row314Raw53Whole10277450
