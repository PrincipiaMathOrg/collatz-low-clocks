import Collatz.Community.Ledger.TriplingProfile214Root
import Collatz.Community.Ledger.TriplingProfile214Words

/-! Kernel check of subtrees 0–13 of the (2;1,4) certificate. -/

namespace CollatzConjecture.TriplingProfile214

theorem ok0 : check root look s0 0 96 = true := by decide +kernel
theorem ok1 : check root look s1 48 96 = true := by decide +kernel
theorem ok2 : check root look s2 16 144 = true := by decide +kernel
theorem ok3 : check root look s3 64 144 = true := by decide +kernel
theorem ok4 : check root look s4 112 144 = true := by decide +kernel
theorem ok5 : check root look s5 32 96 = true := by decide +kernel
theorem ok6 : check root look s6 80 96 = true := by decide +kernel
theorem ok7 : check root look s7 8 96 = true := by decide +kernel
theorem ok8 : check root look s8 56 96 = true := by decide +kernel
theorem ok9 : check root look s9 24 96 = true := by decide +kernel
theorem ok10 : check root look s10 72 96 = true := by decide +kernel
theorem ok11 : check root look s11 40 144 = true := by decide +kernel
theorem ok12 : check root look s12 88 144 = true := by decide +kernel
theorem ok13 : check root look s13 136 144 = true := by decide +kernel

end CollatzConjecture.TriplingProfile214
