import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check chunk for length-12 cycle words beginning with `1`. -/

namespace CollatzConjecture.CycleWordCheck12i

open CollatzConjecture.CycleWordDecideSplit

theorem chunk : ∀ a < 20, 1 ≤ a → checkFrom [1, 1, 1, a + 1] 8 23 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck12i
