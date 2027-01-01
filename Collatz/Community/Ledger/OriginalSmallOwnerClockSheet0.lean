import Collatz.Community.Ledger.RegistryChunkRange000
import Collatz.Community.Ledger.OriginalSmallOwnerClockAPI
namespace CollatzConjecture.OriginalSmallOwnerClockSheet0
open OriginalSmallOwnerClockAPI (page)
set_option maxRecDepth 30000
set_option cbv.maxSteps 2000000
set_option maxHeartbeats 30000000
theorem p0 : page 0=true :=by decide_cbv
theorem p1 : page 1=true :=by decide_cbv
theorem p2 : page 2=true :=by decide_cbv
theorem p3 : page 3=true :=by decide_cbv
theorem p4 : page 4=true :=by decide_cbv
#print axioms p4
end CollatzConjecture.OriginalSmallOwnerClockSheet0
