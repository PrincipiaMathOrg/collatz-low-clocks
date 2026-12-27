import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check chunk for length-14 cycle words beginning with `1`, sum `23`. -/

namespace CollatzConjecture.CycleWordCheck14h

open CollatzConjecture.CycleWordDecideSplit

set_option maxHeartbeats 0 in
theorem chunk : ∀ a < 22, 3 ≤ a → checkFrom [1, a + 1] 12 23 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck14h
