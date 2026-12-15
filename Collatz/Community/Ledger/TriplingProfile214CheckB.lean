import Collatz.Community.Ledger.TriplingProfile214Root
import Collatz.Community.Ledger.TriplingProfile214Words

/-! Kernel check of subtrees 14–27 of the (2;1,4) certificate. -/

namespace CollatzConjecture.TriplingProfile214

theorem ok14 : check root look s14 4 144 = true := by decide +kernel
theorem ok15 : check root look s15 52 144 = true := by decide +kernel
theorem ok16 : check root look s16 100 144 = true := by decide +kernel
theorem ok17 : check root look s17 20 96 = true := by decide +kernel
theorem ok18 : check root look s18 68 96 = true := by decide +kernel
theorem ok19 : check root look s19 36 96 = true := by decide +kernel
theorem ok20 : check root look s20 84 96 = true := by decide +kernel
theorem ok21 : check root look s21 12 96 = true := by decide +kernel
theorem ok22 : check root look s22 60 96 = true := by decide +kernel
theorem ok23 : check root look s23 28 144 = true := by decide +kernel
theorem ok24 : check root look s24 76 144 = true := by decide +kernel
theorem ok25 : check root look s25 124 144 = true := by decide +kernel
theorem ok26 : check root look s26 44 96 = true := by decide +kernel
theorem ok27 : check root look s27 92 96 = true := by decide +kernel

end CollatzConjecture.TriplingProfile214
