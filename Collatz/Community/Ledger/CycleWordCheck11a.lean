import Collatz.Community.Ledger.CycleWordDecide

/-! Kernel checks: no positive word of length 11 and sum 18 has an integral root. -/

namespace CollatzConjecture.CycleWordCheck11a

open CollatzConjecture.CycleWordDecide

theorem check_11_18 : check 11 18 = true := by decide +kernel

end CollatzConjecture.CycleWordCheck11a
