import Collatz.Community.Ledger.OneFamilyRetainedArmCore

/-! # Retained-arm contact check, chunks 250..294 (part lean-35d77164c893)

Every ray decoded from chunks `250 ≤ i < 295` of `TriplingMersenneSupport.chunks` passes `rayOk`.
The check is a kernel computation. -/

namespace CollatzConjecture.OneFamilyRetainedArmContacts

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem slice5 : (List.range' 250 45).all chunkOk = true := by decide +kernel

end CollatzConjecture.OneFamilyRetainedArmContacts
