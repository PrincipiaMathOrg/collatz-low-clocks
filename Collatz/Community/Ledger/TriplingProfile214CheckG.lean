import Collatz.Community.Ledger.TriplingProfile214Root
import Collatz.Community.Ledger.TriplingProfile214Words

/-! Kernel check of subtrees 84–97 of the (2;1,4) certificate. -/

namespace CollatzConjecture.TriplingProfile214

theorem ok84 : check root look s84 83 96 = true := by decide +kernel
theorem ok85 : check root look s85 11 96 = true := by decide +kernel
theorem ok86 : check root look s86 43 96 = true := by decide +kernel
theorem ok87 : check root look s87 75 96 = true := by decide +kernel
theorem ok88 : check root look s88 27 96 = true := by decide +kernel
theorem ok89 : check root look s89 59 96 = true := by decide +kernel
theorem ok90 : check root look s90 91 96 = true := by decide +kernel
theorem ok91 : check root look s91 7 144 = true := by decide +kernel
theorem ok92 : check root look s92 55 144 = true := by decide +kernel
theorem ok93 : check root look s93 103 144 = true := by decide +kernel
theorem ok94 : check root look s94 23 96 = true := by decide +kernel
theorem ok95 : check root look s95 71 96 = true := by decide +kernel
theorem ok96 : check root look s96 39 96 = true := by decide +kernel
theorem ok97 : check root look s97 87 96 = true := by decide +kernel

end CollatzConjecture.TriplingProfile214
