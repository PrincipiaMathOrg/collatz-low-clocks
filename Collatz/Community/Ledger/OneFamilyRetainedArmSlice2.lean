import Collatz.Community.Ledger.OneFamilyRetainedArmCore

/-! # Retained-arm contact check, chunks 100..149 (part lean-35d77164c893)

Every ray decoded from chunks `100 ≤ i < 150` of `TriplingMersenneSupport.chunks` passes `rayOk`.
The check is a kernel computation. -/

namespace CollatzConjecture.OneFamilyRetainedArmContacts

set_option maxRecDepth 100000

theorem slice2 : (List.range' 100 50).all chunkOk = true := by decide +kernel

end CollatzConjecture.OneFamilyRetainedArmContacts
