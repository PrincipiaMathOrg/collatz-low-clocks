import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check: length-11 words of sum 20 beginning with `1`. -/

namespace CollatzConjecture.CycleWordCheck11c

open CollatzConjecture.CycleWordDecideSplit

theorem check_11_20_h1 : checkFrom [1] 10 20 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck11c
