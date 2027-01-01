import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check: length-11 words of sum 20 beginning with a letter `≥ 2`. -/

namespace CollatzConjecture.CycleWordCheck11d

open CollatzConjecture.CycleWordDecideSplit

theorem check_11_20_h2 : ∀ a < 20, 1 ≤ a → checkFrom [a + 1] 10 20 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck11d
