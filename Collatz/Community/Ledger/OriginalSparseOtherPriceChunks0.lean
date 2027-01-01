import Collatz.Community.Ledger.OriginalSparseOtherPriceCheck

/-! Kernel certificates of the 185000 price test for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseOtherPriceChunks0
open OriginalSparseOtherPriceCheck (otherAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_000 : otherAt 0 = true := by decide +kernel

private theorem checked_001 : otherAt 1 = true := by decide +kernel

private theorem checked_002 : otherAt 2 = true := by decide +kernel

private theorem checked_003 : otherAt 3 = true := by decide +kernel

private theorem checked_004 : otherAt 4 = true := by decide +kernel

private theorem checked_005 : otherAt 5 = true := by decide +kernel

private theorem checked_006 : otherAt 6 = true := by decide +kernel

private theorem checked_007 : otherAt 7 = true := by decide +kernel

private theorem checked_008 : otherAt 8 = true := by decide +kernel

private theorem checked_009 : otherAt 9 = true := by decide +kernel

private theorem checked_010 : otherAt 10 = true := by decide +kernel

private theorem checked_011 : otherAt 11 = true := by decide +kernel

private theorem checked_012 : otherAt 12 = true := by decide +kernel

private theorem checked_013 : otherAt 13 = true := by decide +kernel

private theorem checked_014 : otherAt 14 = true := by decide +kernel

private theorem checked_015 : otherAt 15 = true := by decide +kernel

private theorem checked_016 : otherAt 16 = true := by decide +kernel

private theorem checked_017 : otherAt 17 = true := by decide +kernel

private theorem checked_018 : otherAt 18 = true := by decide +kernel

private theorem checked_019 : otherAt 19 = true := by decide +kernel

private theorem checked_020 : otherAt 20 = true := by decide +kernel

private theorem checked_021 : otherAt 21 = true := by decide +kernel

private theorem checked_022 : otherAt 22 = true := by decide +kernel

private theorem checked_023 : otherAt 23 = true := by decide +kernel

private theorem checked_024 : otherAt 24 = true := by decide +kernel

private theorem checked_025 : otherAt 25 = true := by decide +kernel

private theorem checked_026 : otherAt 26 = true := by decide +kernel

private theorem checked_027 : otherAt 27 = true := by decide +kernel

private theorem checked_028 : otherAt 28 = true := by decide +kernel

private theorem checked_029 : otherAt 29 = true := by decide +kernel

private theorem checked_030 : otherAt 30 = true := by decide +kernel

private theorem checked_031 : otherAt 31 = true := by decide +kernel

private theorem checked_032 : otherAt 32 = true := by decide +kernel

private theorem checked_033 : otherAt 33 = true := by decide +kernel

private theorem checked_034 : otherAt 34 = true := by decide +kernel

private theorem checked_035 : otherAt 35 = true := by decide +kernel

private theorem checked_036 : otherAt 36 = true := by decide +kernel

theorem checked (i : Fin 37) : otherAt (0 + i.val) = true := by
  fin_cases i
  · exact checked_000
  · exact checked_001
  · exact checked_002
  · exact checked_003
  · exact checked_004
  · exact checked_005
  · exact checked_006
  · exact checked_007
  · exact checked_008
  · exact checked_009
  · exact checked_010
  · exact checked_011
  · exact checked_012
  · exact checked_013
  · exact checked_014
  · exact checked_015
  · exact checked_016
  · exact checked_017
  · exact checked_018
  · exact checked_019
  · exact checked_020
  · exact checked_021
  · exact checked_022
  · exact checked_023
  · exact checked_024
  · exact checked_025
  · exact checked_026
  · exact checked_027
  · exact checked_028
  · exact checked_029
  · exact checked_030
  · exact checked_031
  · exact checked_032
  · exact checked_033
  · exact checked_034
  · exact checked_035
  · exact checked_036

#print axioms checked

end CollatzConjecture.OriginalSparseOtherPriceChunks0
