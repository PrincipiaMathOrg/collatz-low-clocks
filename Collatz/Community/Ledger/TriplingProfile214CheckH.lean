import Collatz.Community.Ledger.TriplingProfile214Root
import Collatz.Community.Ledger.TriplingProfile214Words

/-! Kernel check of subtrees 98–104 of the (2;1,4) certificate. -/

namespace CollatzConjecture.TriplingProfile214

theorem ok98 : check root look s98 15 96 = true := by decide +kernel
theorem ok99 : check root look s99 63 96 = true := by decide +kernel
theorem ok100 : check root look s100 31 144 = true := by decide +kernel
theorem ok101 : check root look s101 79 144 = true := by decide +kernel
theorem ok102 : check root look s102 127 144 = true := by decide +kernel
theorem ok103 : check root look s103 47 96 = true := by decide +kernel
theorem ok104 : check root look s104 95 96 = true := by decide +kernel

end CollatzConjecture.TriplingProfile214
