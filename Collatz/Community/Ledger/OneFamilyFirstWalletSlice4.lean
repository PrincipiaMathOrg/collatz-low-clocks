import Collatz.Community.Ledger.OneFamilyFirstWalletCore

/-! # First-wallet descent test, chunks 200..249 (part lean-7af371bcb47d)

Every ray decoded from chunks `200 ≤ i < 250` of `TriplingMersenneSupport.chunks` is `rayOk`.
The check is a kernel computation. -/

namespace CollatzConjecture.OneFamilyFirstWalletDescent

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem slice4 : (List.range' 200 50).all chunkOk = true := by decide +kernel

end CollatzConjecture.OneFamilyFirstWalletDescent
