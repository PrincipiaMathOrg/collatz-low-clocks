import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check chunk for length-13 cycle words beginning with `1`, sum `21`. -/

namespace CollatzConjecture.CycleWordCheck13b

open CollatzConjecture.CycleWordDecideSplit

theorem chunk : ∀ a < 20, 1 ≤ a → checkFrom [1, a + 1] 11 21 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck13b
