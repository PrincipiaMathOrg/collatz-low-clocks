import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check chunk for length-14 cycle words beginning with `1`, sum `23`. -/

namespace CollatzConjecture.CycleWordCheck14e

open CollatzConjecture.CycleWordDecideSplit

set_option maxHeartbeats 0 in
theorem chunk : checkFrom [1, 2, 1] 11 23 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck14e
