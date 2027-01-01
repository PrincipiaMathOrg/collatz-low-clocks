import Collatz.Community.Ledger.OneFamilyFirstWalletCore

/-! # First-wallet descent test, chunks 50..99 (part lean-7af371bcb47d)

Every ray decoded from chunks `50 ≤ i < 100` of `TriplingMersenneSupport.chunks` is `rayOk`.
The check is a kernel computation. -/

namespace CollatzConjecture.OneFamilyFirstWalletDescent

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem slice1 : (List.range' 50 50).all chunkOk = true := by decide +kernel

end CollatzConjecture.OneFamilyFirstWalletDescent
