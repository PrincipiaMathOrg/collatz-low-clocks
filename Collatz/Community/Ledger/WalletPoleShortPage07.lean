import Collatz.Community.Ledger.WalletPoleShortReceipts
namespace CollatzConjecture.WalletPoleShortPage07
open WalletPoleShortReceipts (Entry test)
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
def rows : List Entry := [
⟨846641625,5,true,⟨29295543442551077196,64840882448303620272⟩,⟨4267193388703617769596,9444732965739290427392⟩⟩]
theorem checked : rows.all test=true := by decide +kernel
#print axioms checked
end CollatzConjecture.WalletPoleShortPage07
