import Collatz.Community.Ledger.WalletPhysicalBlock838
namespace CollatzConjecture.WalletBlock838First
open WalletPhysicalBlock838 (Check)
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
theorem eight : (List.range 8).all (fun i=>decide (Check i))=true :=by decide +kernel
#print axioms eight
end CollatzConjecture.WalletBlock838First
