import Collatz.Community.Ledger.WalletPoleUniform
namespace CollatzConjecture.WalletUniversalPoleRow
open WalletPoleUniform (Row Valid)
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
def sheet : Row := ⟨⟨1,9⟩,⟨2,32⟩,⟨29254317205220369,150094635296999121⟩,⟨7498827933589810,38474110879137792⟩,5,44,5,36,9,68630377364883,0⟩
theorem sound : Valid sheet := by decide +kernel
theorem least_terminal : sheet.Y.constant+1<3^sheet.tri := by decide +kernel
#print axioms sound
end CollatzConjecture.WalletUniversalPoleRow
