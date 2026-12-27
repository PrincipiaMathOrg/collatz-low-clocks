import Collatz.Community.Ledger.TriplingProfile214Root
import Collatz.Community.Ledger.TriplingProfile214Words

/-! Kernel check of subtrees 70–83 of the (2;1,4) certificate. -/

namespace CollatzConjecture.TriplingProfile214

theorem ok70 : check root look s70 85 144 = true := by decide +kernel
theorem ok71 : check root look s71 133 144 = true := by decide +kernel
theorem ok72 : check root look s72 13 144 = true := by decide +kernel
theorem ok73 : check root look s73 61 144 = true := by decide +kernel
theorem ok74 : check root look s74 109 144 = true := by decide +kernel
theorem ok75 : check root look s75 29 96 = true := by decide +kernel
theorem ok76 : check root look s76 77 96 = true := by decide +kernel
theorem ok77 : check root look s77 45 96 = true := by decide +kernel
theorem ok78 : check root look s78 93 96 = true := by decide +kernel
theorem ok79 : check root look s79 3 96 = true := by decide +kernel
theorem ok80 : check root look s80 35 96 = true := by decide +kernel
theorem ok81 : check root look s81 67 96 = true := by decide +kernel
theorem ok82 : check root look s82 19 96 = true := by decide +kernel
theorem ok83 : check root look s83 51 96 = true := by decide +kernel

end CollatzConjecture.TriplingProfile214
