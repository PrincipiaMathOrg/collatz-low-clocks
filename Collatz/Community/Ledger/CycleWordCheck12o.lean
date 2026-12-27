import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check chunk for length-12 cycle words beginning with `1`. -/

namespace CollatzConjecture.CycleWordCheck12o

open CollatzConjecture.CycleWordDecideSplit

theorem chunk : ∀ a < 22, 3 ≤ a → checkFrom [1, a + 1] 10 23 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck12o
