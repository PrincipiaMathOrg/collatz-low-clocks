import Collatz.Community.Ledger.OneFamilyRetainedArmCore

/-! # Retained-arm contact check, chunks 50..99 (part lean-35d77164c893)

Every ray decoded from chunks `50 ≤ i < 100` of `TriplingMersenneSupport.chunks` passes `rayOk`.
The check is a kernel computation. -/

namespace CollatzConjecture.OneFamilyRetainedArmContacts

set_option maxRecDepth 100000

theorem slice1 : (List.range' 50 50).all chunkOk = true := by decide +kernel

end CollatzConjecture.OneFamilyRetainedArmContacts
