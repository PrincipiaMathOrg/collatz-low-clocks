import Mathlib
import Collatz.Community.Ledger.CycleMinBoundA

/-! Cycle minima are at least `2^20` (part 3): chunk `r % 3 = 2`. -/

namespace CollatzConjecture.CycleMinBound

open CollatzConjecture.FastSieve

theorem m2 : ((surv 1024 20).filter fun r => r % 3 = 2).all okMin = true := by decide +kernel

end CollatzConjecture.CycleMinBound
