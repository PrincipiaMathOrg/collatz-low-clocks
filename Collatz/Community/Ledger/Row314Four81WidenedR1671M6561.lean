import Collatz.Community.Ledger.Row314Four81UpperDirect
import Collatz.Community.Ledger.Row314Shared54Carry000

namespace CollatzConjecture.Row314Four81WidenedR1671M6561
open Row314Four81UpperDirect (Span trits Registered from_chart)
open Row314DirectAffineCoupons (val)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

private theorem stock0 : Registered (17409682,21233664) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 k

private theorem stock1 : Registered (931268242,679477248) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry2 k

private theorem stock2 : Registered (24487570,21233664) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 k

private theorem leaf13 : Span 1671 19683 :=
  from_chart (hs:=43) (hd:=97) (cross:=false) stock0 51322437565171280597276 604462909807314587353088 (by decide +kernel)

private theorem leaf25 : Span 8232 19683 :=
  from_chart (hs:=43) (hd:=97) (cross:=false) stock1 7900314817737796136927 18889465931478580854784 (by decide +kernel)

private theorem leaf49 : Span 14793 19683 :=
  from_chart (hs:=43) (hd:=97) (cross:=false) stock2 454297710770047672166001 604462909807314587353088 (by decide +kernel)

private theorem node1671_6561 : Span 1671 6561 := trits leaf13 leaf25 leaf49

theorem complete : Span 1671 6561 := node1671_6561
#print axioms complete
end CollatzConjecture.Row314Four81WidenedR1671M6561
