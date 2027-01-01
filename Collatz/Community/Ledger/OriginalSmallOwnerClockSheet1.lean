import Collatz.Community.Ledger.OriginalSmallOwnerClockSheet0
import Collatz.Community.Ledger.RegistryChunkRange000
import Collatz.Community.Ledger.OriginalSmallOwnerClockAPI
namespace CollatzConjecture.OriginalSmallOwnerClockSheet1
open OriginalSmallOwnerClockAPI (page)
set_option maxRecDepth 30000
set_option cbv.maxSteps 2000000
set_option maxHeartbeats 30000000
theorem p5 : page 5=true :=by decide_cbv
theorem p6 : page 6=true :=by decide_cbv
theorem p7 : page 7=true :=by decide_cbv
theorem p8 : page 8=true :=by decide_cbv
theorem p9 : page 9=true :=by decide_cbv
#print axioms p9
end CollatzConjecture.OriginalSmallOwnerClockSheet1
