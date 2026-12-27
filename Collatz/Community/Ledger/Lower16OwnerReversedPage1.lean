import Collatz.Community.Ledger.Lower16OwnerCrossed
import Collatz.Community.Ledger.Lower16FundedShieldAPI
namespace CollatzConjecture.Lower16OwnerReversedPage1
open Lower16OwnerOldPaid (Cell d floor_bill shield_stock)
open Lower16OwnerCrossed (Purchases buy good)
open Lower16FundedShieldAPI (seeded ticket middle)
open Lower16SiblingPrice (stock)
open NativeProfileFlow (Ready interior called from127 admitFloor)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314FootRank
open Row314IndependentOwnOne
open Row314JointOwnOne
set_option maxRecDepth 50000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 2048
def c20 : Cell:=⟨58664,531441,417503001483497270674,3782158995862761504768,29,59,1073741824⟩
private theorem shield20 : ∀ t, Shield (417503001483497270674+3782158995862761504768*t) :=by
  exact seeded .b729_132 .of729_132 (by decide +kernel) 11 (by decide +kernel) 417503001483497270674 3782158995862761504768 15535656717200 140737488355328 52187875185437158834 472769874482845188096 (by decide +kernel) (by decide +kernel) (by decide +kernel) (ticket .breplace243_119 0 (by decide +kernel) 52187875185437158834 472769874482845188096 39324631065414 356241767399424 (by decide +kernel) (by decide +kernel))
theorem purchase20 : Purchases c20 :=by
  apply buy _ (by decide +kernel)
  intro L t
  have sh:=shield_stock (L:=L) (c:=417503001483497270674+3782158995862761504768*t) (by omega) (shield20 t)
  exact sh.le
def c21 : Cell:=⟨64419,531441,916920364189370432914,7564317991725523009536,29,60,1073741824⟩
private theorem shield21 : ∀ t, Shield (916920364189370432914+7564317991725523009536*t) :=by
  exact seeded .b729_572 .of729_572 (by decide +kernel) 6 (by decide +kernel) 916920364189370432914 7564317991725523009536 34119419416005 281474976710656 114615045523671304114 945539748965690376192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (ticket .breplace243_168 0 (by decide +kernel) 114615045523671304114 945539748965690376192 6072523621646 50096498540544 (by decide +kernel) (by decide +kernel))
theorem purchase21 : Purchases c21 :=by
  apply buy _ (by decide +kernel)
  intro L t
  have sh:=shield_stock (L:=L) (c:=916920364189370432914+7564317991725523009536*t) (by omega) (shield21 t)
  exact sh.le
def c22 : Cell:=⟨65738,531441,9746817510791585170,78794979080474198016,29,55,1073741824⟩
private theorem shield22 : ∀ t, Shield (9746817510791585170+78794979080474198016*t) :=by
  exact seeded .b243_3 .of243_3 (by decide +kernel) 16 (by decide +kernel) 9746817510791585170 78794979080474198016 1088063154478 8796093022208 1218352188848948146 9849372385059274752 (by decide +kernel) (by decide +kernel) (by decide +kernel) (ticket .breplace729_547 30 (by decide +kernel) 1218352188848948146 9849372385059274752 688539964943 5566277615616 (by decide +kernel) (by decide +kernel))
theorem purchase22 : Purchases c22 :=by
  apply buy _ (by decide +kernel)
  intro L t
  have sh:=shield_stock (L:=L) (c:=9746817510791585170+78794979080474198016*t) (by omega) (shield22 t)
  exact sh.le
def c23 : Cell:=⟨66606,531441,948049244813755301266,7564317991725523009536,29,60,1073741824⟩
private theorem shield23 : ∀ t, Shield (948049244813755301266+7564317991725523009536*t) :=by
  exact seeded .b729_143 .of729_143 (by decide +kernel) 11 (by decide +kernel) 948049244813755301266 7564317991725523009536 35277752653498 281474976710656 118506155601719412658 945539748965690376192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (ticket .breplace243_168 0 (by decide +kernel) 118506155601719412658 945539748965690376192 6278682051854 50096498540544 (by decide +kernel) (by decide +kernel))
theorem purchase23 : Purchases c23 :=by
  apply buy _ (by decide +kernel)
  intro L t
  have sh:=shield_stock (L:=L) (c:=948049244813755301266+7564317991725523009536*t) (by omega) (shield23 t)
  exact sh.le
#print axioms purchase20
end CollatzConjecture.Lower16OwnerReversedPage1
