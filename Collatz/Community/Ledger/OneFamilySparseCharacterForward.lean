import Collatz.Community.Ledger.OneFamilySparseCharacterWindow

namespace CollatzConjecture.OneFamilySparseCharacterForward
open OneFamilySparseCharacterWindow (B)
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
theorem miss : ResistantTwoBlockNative.forwardCheck B (9*B-1)=false := by decide +kernel
end CollatzConjecture.OneFamilySparseCharacterForward
