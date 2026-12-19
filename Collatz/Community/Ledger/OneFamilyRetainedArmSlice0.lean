import Collatz.Community.Ledger.OneFamilyRetainedArmCore

/-! # Retained-arm contact check, chunks 0..49 (part lean-35d77164c893)

Every ray decoded from chunks `0 ≤ i < 50` of `TriplingMersenneSupport.chunks` passes `rayOk`.
The check is a kernel computation. -/

namespace CollatzConjecture.OneFamilyRetainedArmContacts

set_option maxRecDepth 100000

theorem slice0 : (List.range' 0 50).all chunkOk = true := by decide +kernel

end CollatzConjecture.OneFamilyRetainedArmContacts
