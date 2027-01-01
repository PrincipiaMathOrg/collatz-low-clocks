import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check chunk for length-12 cycle words beginning with `1`. -/

namespace CollatzConjecture.CycleWordCheck12g

open CollatzConjecture.CycleWordDecideSplit

theorem chunk : ∀ a < 21, 2 ≤ a → checkFrom [1, a + 1] 10 22 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck12g
