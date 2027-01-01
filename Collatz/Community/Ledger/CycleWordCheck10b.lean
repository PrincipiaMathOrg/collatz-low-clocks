import Collatz.Community.Ledger.CycleWordDecide

/-! Kernel checks: no positive word of length 10 and sum 18 has an integral root. -/

namespace CollatzConjecture.CycleWordCheck10b

open CollatzConjecture.CycleWordDecide

theorem check_10_18 : check 10 18 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck10b
