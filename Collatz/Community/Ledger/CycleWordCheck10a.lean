import Collatz.Community.Ledger.CycleWordDecide

/-! Kernel checks: no positive word of length 10 and sum 17 has an integral root. -/

namespace CollatzConjecture.CycleWordCheck10a

open CollatzConjecture.CycleWordDecide

theorem check_10_17 : check 10 17 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck10a
