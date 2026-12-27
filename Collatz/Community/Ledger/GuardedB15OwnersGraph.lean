import Collatz.Community.Ledger.GuardedB15OwnersBlock0
import Collatz.Community.Ledger.GuardedB15OwnersBlock1

namespace CollatzConjecture.GuardedB15OwnersGraph
open GuardedB15Owners

theorem complete : Good 0 4865 := join GuardedB15OwnersBlock0.complete GuardedB15OwnersBlock1.complete

/-- **Owners.** Every composite-five terminal path ending at the Guarded (2,15) line
`6582034 + 18874368 t` starts on one of the 21 owner families of `GuardedB15Owners.fams`. -/
theorem owners {i u t : ℕ} (path : Row314CompFiveGraph.Used i u (6582034 + 18874368*t)) :
    In i u t := GuardedB15Owners.owners complete path

#print axioms owners
end CollatzConjecture.GuardedB15OwnersGraph
