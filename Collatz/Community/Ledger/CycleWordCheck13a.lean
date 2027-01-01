import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check chunk for length-13 cycle words beginning with `1`, sum `21`. -/

namespace CollatzConjecture.CycleWordCheck13a

open CollatzConjecture.CycleWordDecideSplit

theorem chunk : checkFrom [1, 1] 11 21 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck13a
