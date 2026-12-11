import Collatz.Community.Ledger.OriginalSparseSharpPriceCheck

/-! Kernel certificates for this block of canonical paper chunks. -/
namespace CollatzConjecture.OriginalSparseSharpPriceChunks0
open OriginalSparseSharpPriceCheck (checkAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem checked_000 : checkAt 0 = true := by decide +kernel

private theorem checked_001 : checkAt 1 = true := by decide +kernel

private theorem checked_002 : checkAt 2 = true := by decide +kernel

private theorem checked_003 : checkAt 3 = true := by decide +kernel

private theorem checked_004 : checkAt 4 = true := by decide +kernel

private theorem checked_005 : checkAt 5 = true := by decide +kernel

private theorem checked_006 : checkAt 6 = true := by decide +kernel

private theorem checked_007 : checkAt 7 = true := by decide +kernel

private theorem checked_008 : checkAt 8 = true := by decide +kernel

private theorem checked_009 : checkAt 9 = true := by decide +kernel

private theorem checked_010 : checkAt 10 = true := by decide +kernel

private theorem checked_011 : checkAt 11 = true := by decide +kernel

private theorem checked_012 : checkAt 12 = true := by decide +kernel

private theorem checked_013 : checkAt 13 = true := by decide +kernel

private theorem checked_014 : checkAt 14 = true := by decide +kernel

private theorem checked_015 : checkAt 15 = true := by decide +kernel

private theorem checked_016 : checkAt 16 = true := by decide +kernel

private theorem checked_017 : checkAt 17 = true := by decide +kernel

private theorem checked_018 : checkAt 18 = true := by decide +kernel

private theorem checked_019 : checkAt 19 = true := by decide +kernel

private theorem checked_020 : checkAt 20 = true := by decide +kernel

private theorem checked_021 : checkAt 21 = true := by decide +kernel

private theorem checked_022 : checkAt 22 = true := by decide +kernel

private theorem checked_023 : checkAt 23 = true := by decide +kernel

private theorem checked_024 : checkAt 24 = true := by decide +kernel

private theorem checked_025 : checkAt 25 = true := by decide +kernel

private theorem checked_026 : checkAt 26 = true := by decide +kernel

private theorem checked_027 : checkAt 27 = true := by decide +kernel

private theorem checked_028 : checkAt 28 = true := by decide +kernel

private theorem checked_029 : checkAt 29 = true := by decide +kernel

private theorem checked_030 : checkAt 30 = true := by decide +kernel

private theorem checked_031 : checkAt 31 = true := by decide +kernel

private theorem checked_032 : checkAt 32 = true := by decide +kernel

private theorem checked_033 : checkAt 33 = true := by decide +kernel

private theorem checked_034 : checkAt 34 = true := by decide +kernel

private theorem checked_035 : checkAt 35 = true := by decide +kernel

private theorem checked_036 : checkAt 36 = true := by decide +kernel

theorem checked (i : Fin 37) : checkAt (0 + i.val) = true := by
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

end CollatzConjecture.OriginalSparseSharpPriceChunks0
