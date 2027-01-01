import Collatz.Community.Ledger.WalletLocalGerm29Z0
import Collatz.Community.Ledger.WalletLocalGerm29Z1
import Collatz.Community.Ledger.WalletLocalGerm29Z3
import Collatz.Community.Ledger.WalletLocalGerm29Z11
import Collatz.Community.Ledger.WalletLocalGerm29Z1841
import Collatz.Community.Ledger.WalletLocalGerm29Z11000161
import Collatz.Community.Ledger.Ray29SecondStock
import Collatz.Community.Ledger.WalletRay29Called
namespace CollatzConjecture.WalletLocalRay29Receipts
open WalletLocalGermTickets Ray29SecondPool
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000
theorem r0 : Ready ray29_0.d1.a ray29_0.d1.s :=by
  let e:=I .b41472_12772Path 0 117927328133533176370 70039981404865953792 0
  exact e.pay (by decide +kernel)
#print axioms r0
theorem r1 : Ready ray29_1.d1.a ray29_1.d1.s :=by
  let e:=I .b41472_19684Path 0 8735357663209211698 5188146770730811392 0
  exact e.pay (by decide +kernel)
#print axioms r1
theorem r3 : Ready ray29_3.d1.a ray29_3.d1.s :=by
  apply admitFloor (by decide +kernel)
  exact WalletRay29Called.called .of729_212 0 (by decide +kernel) .of81_28 1 (by decide +kernel) 28925993645 17179869184 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms r3
theorem r11 : Ready ray29_11.d1.a ray29_11.d1.s :=by
  let e:=I .b13824_12978Path 5 1091919034391284018 648518346341351424 0
  exact e.pay (by decide +kernel)
#print axioms r11
theorem r1841 : Ready ray29_1841.d1.a ray29_1841.d1.s :=by
  let e:=I .b41472_15538Path 0 64779416608628530 38474110879137792 0
  exact e.pay (by decide +kernel)
#print axioms r1841
theorem r11000161 : Ready ray29_11000161.d1.a ray29_11000161.d1.s :=by
  let e:=I .b41472_17586Path 8 26206072912323283762 15564440312192434176 0
  exact e.pay (by decide +kernel)
#print axioms r11000161
end CollatzConjecture.WalletLocalRay29Receipts
