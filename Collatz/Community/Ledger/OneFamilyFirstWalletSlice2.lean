import Collatz.Community.Ledger.OneFamilyFirstWalletCore

/-! # First-wallet descent test, chunks 100..149 (part lean-7af371bcb47d)

Every ray decoded from chunks `100 ≤ i < 150` of `TriplingMersenneSupport.chunks` is `rayOk`.
The check is a kernel computation. -/

namespace CollatzConjecture.OneFamilyFirstWalletDescent

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem slice2 : (List.range' 100 50).all chunkOk = true := by decide +kernel

end CollatzConjecture.OneFamilyFirstWalletDescent
