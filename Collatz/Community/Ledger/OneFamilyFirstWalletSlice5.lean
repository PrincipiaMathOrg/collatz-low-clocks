import Collatz.Community.Ledger.OneFamilyFirstWalletCore

/-! # First-wallet descent test, chunks 250..294 (part lean-7af371bcb47d)

Every ray decoded from chunks `250 ≤ i < 295` of `TriplingMersenneSupport.chunks` is `rayOk`.
The check is a kernel computation. -/

namespace CollatzConjecture.OneFamilyFirstWalletDescent

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem slice5 : (List.range' 250 45).all chunkOk = true := by decide +kernel

end CollatzConjecture.OneFamilyFirstWalletDescent
