import Collatz.Community.Ledger.OneFamilyRetainedArmCore

/-! # Retained-arm contact check, chunks 150..199 (part lean-35d77164c893)

Every ray decoded from chunks `150 ≤ i < 200` of `TriplingMersenneSupport.chunks` passes `rayOk`.
The check is a kernel computation. -/

namespace CollatzConjecture.OneFamilyRetainedArmContacts

set_option maxRecDepth 100000

theorem slice3 : (List.range' 150 50).all chunkOk = true := by decide +kernel

end CollatzConjecture.OneFamilyRetainedArmContacts
