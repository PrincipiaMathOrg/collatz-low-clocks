import Collatz.Community.Ledger.TriplingProfile214Root
import Collatz.Community.Ledger.TriplingProfile214Words

/-! Kernel check of subtrees 56–69 of the (2;1,4) certificate. -/

namespace CollatzConjecture.TriplingProfile214

theorem ok56 : check root look s56 65 96 = true := by decide +kernel
theorem ok57 : check root look s57 33 96 = true := by decide +kernel
theorem ok58 : check root look s58 81 96 = true := by decide +kernel
theorem ok59 : check root look s59 9 96 = true := by decide +kernel
theorem ok60 : check root look s60 41 96 = true := by decide +kernel
theorem ok61 : check root look s61 73 96 = true := by decide +kernel
theorem ok62 : check root look s62 25 96 = true := by decide +kernel
theorem ok63 : check root look s63 57 96 = true := by decide +kernel
theorem ok64 : check root look s64 89 96 = true := by decide +kernel
theorem ok65 : check root look s65 5 96 = true := by decide +kernel
theorem ok66 : check root look s66 53 96 = true := by decide +kernel
theorem ok67 : check root look s67 21 96 = true := by decide +kernel
theorem ok68 : check root look s68 69 96 = true := by decide +kernel
theorem ok69 : check root look s69 37 144 = true := by decide +kernel

end CollatzConjecture.TriplingProfile214
