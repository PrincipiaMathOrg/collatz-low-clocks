import Collatz.Community.Ledger.CycleWordDecide

/-! Kernel checks: no positive word of length 11 and sum 19 has an integral root. -/

namespace CollatzConjecture.CycleWordCheck11b

open CollatzConjecture.CycleWordDecide

theorem check_11_19 : check 11 19 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck11b
