import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check: length-11 words of sum 21 beginning with `2`. -/

namespace CollatzConjecture.CycleWordCheck11g

open CollatzConjecture.CycleWordDecideSplit

theorem check_11_21_h2 : checkFrom [2] 10 21 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck11g
