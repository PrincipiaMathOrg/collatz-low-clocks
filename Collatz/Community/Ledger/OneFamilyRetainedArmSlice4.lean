import Collatz.Community.Ledger.OneFamilyRetainedArmCore

/-! # Retained-arm contact check, chunks 200..249 (part lean-35d77164c893)

Every ray decoded from chunks `200 ≤ i < 250` of `TriplingMersenneSupport.chunks` passes `rayOk`.
The check is a kernel computation. -/

namespace CollatzConjecture.OneFamilyRetainedArmContacts

set_option maxRecDepth 100000

theorem slice4 : (List.range' 200 50).all chunkOk = true := by decide +kernel

end CollatzConjecture.OneFamilyRetainedArmContacts
