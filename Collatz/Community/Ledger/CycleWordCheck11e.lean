import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check: length-11 words of sum 21 beginning with `1, 1`. -/

namespace CollatzConjecture.CycleWordCheck11e

open CollatzConjecture.CycleWordDecideSplit

theorem check_11_21_h11 : checkFrom [1, 1] 9 21 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck11e
