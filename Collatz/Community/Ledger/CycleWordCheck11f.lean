import Collatz.Community.Ledger.CycleWordDecideSplit

/-! Kernel check: length-11 words of sum 21 beginning with `1, b`, `b ≥ 2`. -/

namespace CollatzConjecture.CycleWordCheck11f

open CollatzConjecture.CycleWordDecideSplit

theorem check_11_21_h12 : ∀ a < 20, 1 ≤ a → checkFrom [1, a + 1] 9 21 = true := by
  decide +kernel

end CollatzConjecture.CycleWordCheck11f
