import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check: length-11 words of sum 21 beginning with a letter `≥ 3`. -/

namespace CollatzConjecture.CycleWordCheck11h

open CollatzConjecture.CycleWordDecideSplit

theorem check_11_21_h3 : ∀ a < 21, 2 ≤ a → checkFrom [a + 1] 10 21 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck11h
