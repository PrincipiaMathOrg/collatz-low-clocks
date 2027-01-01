import Collatz.Community.Ledger.CycleWordDecide

/-! Kernel checks: no positive word of length 10 and sum 19 has an integral root. -/

namespace CollatzConjecture.CycleWordCheck10c

open CollatzConjecture.CycleWordDecide

theorem check_10_19 : check 10 19 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck10c
