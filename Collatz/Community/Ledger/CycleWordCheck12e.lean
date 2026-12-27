import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check chunk for length-12 cycle words beginning with `1`. -/

namespace CollatzConjecture.CycleWordCheck12e

open CollatzConjecture.CycleWordDecideSplit

theorem chunk : ∀ a < 20, 1 ≤ a → checkFrom [1, 1, a + 1] 9 22 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck12e
