import Collatz.Ledger.SignedShortcutClock
namespace CollatzConjecture.OriginalSourceAnchor
open Function
def donor (t : ℕ) := 154954+1179648*t
theorem contacts (t : ℕ) : shortcutStep^[17] (donor t)=shortcutStep^[17] (9*donor t-1) := by
  have low : donor t=154954+2^17*(9*t) := by unfold donor;omega
  have high : 9*donor t-1=1394585+2^17*(81*t) := by unfold donor;omega
  rw [high,low,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[17] 154954=7757 by decide +kernel,
    show shortcutStep^[17] 1394585=7757 by decide +kernel,
    show shortcutSlope 17 154954=6561 by decide +kernel,
    show shortcutSlope 17 1394585=729 by decide +kernel]
  ring
theorem row (t : ℕ) : donor t=10+288*(538+4096*t) := by unfold donor;omega
#print axioms contacts
end CollatzConjecture.OriginalSourceAnchor
