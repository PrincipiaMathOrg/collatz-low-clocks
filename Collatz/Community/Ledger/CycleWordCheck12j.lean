import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check chunk for length-12 cycle words beginning with `1`. -/

namespace CollatzConjecture.CycleWordCheck12j

open CollatzConjecture.CycleWordDecideSplit

theorem chunk : checkFrom [1, 1, 2] 9 23 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck12j
