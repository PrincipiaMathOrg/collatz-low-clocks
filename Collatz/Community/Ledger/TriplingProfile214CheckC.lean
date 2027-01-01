import Collatz.Community.Ledger.TriplingProfile214Root
import Collatz.Community.Ledger.TriplingProfile214Words

/-! Kernel check of subtrees 28–41 of the (2;1,4) certificate. -/

namespace CollatzConjecture.TriplingProfile214

theorem ok28 : check root look s28 2 96 = true := by decide +kernel
theorem ok29 : check root look s29 34 96 = true := by decide +kernel
theorem ok30 : check root look s30 66 96 = true := by decide +kernel
theorem ok31 : check root look s31 18 96 = true := by decide +kernel
theorem ok32 : check root look s32 50 96 = true := by decide +kernel
theorem ok33 : check root look s33 82 96 = true := by decide +kernel
theorem ok34 : check root look s34 10 96 = true := by decide +kernel
theorem ok35 : check root look s35 42 96 = true := by decide +kernel
theorem ok36 : check root look s36 74 96 = true := by decide +kernel
theorem ok37 : check root look s37 26 96 = true := by decide +kernel
theorem ok38 : check root look s38 58 96 = true := by decide +kernel
theorem ok39 : check root look s39 90 96 = true := by decide +kernel
theorem ok40 : check root look s40 6 96 = true := by decide +kernel
theorem ok41 : check root look s41 38 96 = true := by decide +kernel

end CollatzConjecture.TriplingProfile214
