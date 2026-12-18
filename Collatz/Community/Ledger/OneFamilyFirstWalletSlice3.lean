import Collatz.Community.Ledger.OneFamilyFirstWalletCore

/-! # First-wallet descent test, chunks 150..199 (part lean-7af371bcb47d)

Every ray decoded from chunks `150 ≤ i < 200` of `TriplingMersenneSupport.chunks` is `rayOk`.
The check is a kernel computation. -/

namespace CollatzConjecture.OneFamilyFirstWalletDescent

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem slice3 : (List.range' 150 50).all chunkOk = true := by decide +kernel

end CollatzConjecture.OneFamilyFirstWalletDescent
