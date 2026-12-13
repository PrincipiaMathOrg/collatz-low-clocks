import Collatz.Community.Ledger.TriplingProfile214Root
import Collatz.Community.Ledger.TriplingProfile214Words

/-! Kernel check of subtrees 42–55 of the (2;1,4) certificate. -/

namespace CollatzConjecture.TriplingProfile214

theorem ok42 : check root look s42 70 96 = true := by decide +kernel
theorem ok43 : check root look s43 22 96 = true := by decide +kernel
theorem ok44 : check root look s44 54 96 = true := by decide +kernel
theorem ok45 : check root look s45 86 96 = true := by decide +kernel
theorem ok46 : check root look s46 14 96 = true := by decide +kernel
theorem ok47 : check root look s47 46 96 = true := by decide +kernel
theorem ok48 : check root look s48 78 96 = true := by decide +kernel
theorem ok49 : check root look s49 30 96 = true := by decide +kernel
theorem ok50 : check root look s50 62 96 = true := by decide +kernel
theorem ok51 : check root look s51 94 96 = true := by decide +kernel
theorem ok52 : check root look s52 1 144 = true := by decide +kernel
theorem ok53 : check root look s53 49 144 = true := by decide +kernel
theorem ok54 : check root look s54 97 144 = true := by decide +kernel
theorem ok55 : check root look s55 17 96 = true := by decide +kernel

end CollatzConjecture.TriplingProfile214
