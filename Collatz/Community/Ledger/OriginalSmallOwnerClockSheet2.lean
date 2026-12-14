import Collatz.Community.Ledger.OriginalSmallOwnerClockSheet0
import Collatz.Community.Ledger.RegistryChunkRange000
import Collatz.Community.Ledger.OriginalSmallOwnerClockAPI
namespace CollatzConjecture.OriginalSmallOwnerClockSheet2
open OriginalSmallOwnerClockAPI (page)
set_option maxRecDepth 30000
set_option cbv.maxSteps 2000000
set_option maxHeartbeats 30000000
theorem p10 : page 10=true :=by decide_cbv
theorem p11 : page 11=true :=by decide_cbv
theorem p12 : page 12=true :=by decide_cbv
theorem p13 : page 13=true :=by decide_cbv
theorem p14 : page 14=true :=by decide_cbv
#print axioms p14
end CollatzConjecture.OriginalSmallOwnerClockSheet2
