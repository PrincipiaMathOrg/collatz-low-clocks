import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check chunk for length-14 cycle words beginning with `1`, sum `23`. -/

namespace CollatzConjecture.CycleWordCheck14g

open CollatzConjecture.CycleWordDecideSplit

set_option maxHeartbeats 0 in
theorem chunk : checkFrom [1, 3] 12 23 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck14g
