import Mathlib
import Collatz.Community.Ledger.CycleMinBoundA

/-! Cycle minima are at least `2^20` (part 2): chunk `r % 3 = 1`. -/

namespace CollatzConjecture.CycleMinBound

open CollatzConjecture.FastSieve

theorem m1 : ((surv 1024 20).filter fun r => r % 3 = 1).all okMin = true := by decide +kernel

end CollatzConjecture.CycleMinBound
