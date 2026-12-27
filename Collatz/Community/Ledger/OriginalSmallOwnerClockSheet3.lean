import Collatz.Community.Ledger.OriginalSmallOwnerClockSheet0
import Collatz.Community.Ledger.RegistryChunkRange000
import Collatz.Community.Ledger.OriginalSmallOwnerClockAPI
namespace CollatzConjecture.OriginalSmallOwnerClockSheet3
open OriginalSmallOwnerClockAPI (page)
set_option maxRecDepth 30000
set_option cbv.maxSteps 2000000
set_option maxHeartbeats 30000000
theorem p15 : page 15=true :=by decide_cbv
theorem p16 : page 16=true :=by decide_cbv
theorem p17 : page 17=true :=by decide_cbv
theorem p18 : page 18=true :=by decide_cbv
theorem p19 : page 19=true :=by decide_cbv
#print axioms p19
end CollatzConjecture.OriginalSmallOwnerClockSheet3
