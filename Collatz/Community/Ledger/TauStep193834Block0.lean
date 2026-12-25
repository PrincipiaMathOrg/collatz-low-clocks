import Collatz.Community.Ledger.TauStep193834Defs

/-! Ray separation test of `TauStep193834Defs.sepOK` on chunks `0 ≤ i < 59` of the paper table. -/

namespace CollatzConjecture.TauStep193834Block0

open TauStep193834Defs

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem sep_000 : sepAt 0 = true := by decide +kernel
private theorem sep_001 : sepAt 1 = true := by decide +kernel
private theorem sep_002 : sepAt 2 = true := by decide +kernel
private theorem sep_003 : sepAt 3 = true := by decide +kernel
private theorem sep_004 : sepAt 4 = true := by decide +kernel
private theorem sep_005 : sepAt 5 = true := by decide +kernel
private theorem sep_006 : sepAt 6 = true := by decide +kernel
private theorem sep_007 : sepAt 7 = true := by decide +kernel
private theorem sep_008 : sepAt 8 = true := by decide +kernel
private theorem sep_009 : sepAt 9 = true := by decide +kernel
private theorem sep_010 : sepAt 10 = true := by decide +kernel
private theorem sep_011 : sepAt 11 = true := by decide +kernel
private theorem sep_012 : sepAt 12 = true := by decide +kernel
private theorem sep_013 : sepAt 13 = true := by decide +kernel
private theorem sep_014 : sepAt 14 = true := by decide +kernel
private theorem sep_015 : sepAt 15 = true := by decide +kernel
private theorem sep_016 : sepAt 16 = true := by decide +kernel
private theorem sep_017 : sepAt 17 = true := by decide +kernel
private theorem sep_018 : sepAt 18 = true := by decide +kernel
private theorem sep_019 : sepAt 19 = true := by decide +kernel
private theorem sep_020 : sepAt 20 = true := by decide +kernel
private theorem sep_021 : sepAt 21 = true := by decide +kernel
private theorem sep_022 : sepAt 22 = true := by decide +kernel
private theorem sep_023 : sepAt 23 = true := by decide +kernel
private theorem sep_024 : sepAt 24 = true := by decide +kernel
private theorem sep_025 : sepAt 25 = true := by decide +kernel
private theorem sep_026 : sepAt 26 = true := by decide +kernel
private theorem sep_027 : sepAt 27 = true := by decide +kernel
private theorem sep_028 : sepAt 28 = true := by decide +kernel
private theorem sep_029 : sepAt 29 = true := by decide +kernel
private theorem sep_030 : sepAt 30 = true := by decide +kernel
private theorem sep_031 : sepAt 31 = true := by decide +kernel
private theorem sep_032 : sepAt 32 = true := by decide +kernel
private theorem sep_033 : sepAt 33 = true := by decide +kernel
private theorem sep_034 : sepAt 34 = true := by decide +kernel
private theorem sep_035 : sepAt 35 = true := by decide +kernel
private theorem sep_036 : sepAt 36 = true := by decide +kernel
private theorem sep_037 : sepAt 37 = true := by decide +kernel
private theorem sep_038 : sepAt 38 = true := by decide +kernel
private theorem sep_039 : sepAt 39 = true := by decide +kernel
private theorem sep_040 : sepAt 40 = true := by decide +kernel
private theorem sep_041 : sepAt 41 = true := by decide +kernel
private theorem sep_042 : sepAt 42 = true := by decide +kernel
private theorem sep_043 : sepAt 43 = true := by decide +kernel
private theorem sep_044 : sepAt 44 = true := by decide +kernel
private theorem sep_045 : sepAt 45 = true := by decide +kernel
private theorem sep_046 : sepAt 46 = true := by decide +kernel
private theorem sep_047 : sepAt 47 = true := by decide +kernel
private theorem sep_048 : sepAt 48 = true := by decide +kernel
private theorem sep_049 : sepAt 49 = true := by decide +kernel
private theorem sep_050 : sepAt 50 = true := by decide +kernel
private theorem sep_051 : sepAt 51 = true := by decide +kernel
private theorem sep_052 : sepAt 52 = true := by decide +kernel
private theorem sep_053 : sepAt 53 = true := by decide +kernel
private theorem sep_054 : sepAt 54 = true := by decide +kernel
private theorem sep_055 : sepAt 55 = true := by decide +kernel
private theorem sep_056 : sepAt 56 = true := by decide +kernel
private theorem sep_057 : sepAt 57 = true := by decide +kernel
private theorem sep_058 : sepAt 58 = true := by decide +kernel

theorem block : ∀ i, 0 ≤ i → i < 59 → sepAt i = true := by
  intro i h1 h2
  interval_cases i
  · exact sep_000
  · exact sep_001
  · exact sep_002
  · exact sep_003
  · exact sep_004
  · exact sep_005
  · exact sep_006
  · exact sep_007
  · exact sep_008
  · exact sep_009
  · exact sep_010
  · exact sep_011
  · exact sep_012
  · exact sep_013
  · exact sep_014
  · exact sep_015
  · exact sep_016
  · exact sep_017
  · exact sep_018
  · exact sep_019
  · exact sep_020
  · exact sep_021
  · exact sep_022
  · exact sep_023
  · exact sep_024
  · exact sep_025
  · exact sep_026
  · exact sep_027
  · exact sep_028
  · exact sep_029
  · exact sep_030
  · exact sep_031
  · exact sep_032
  · exact sep_033
  · exact sep_034
  · exact sep_035
  · exact sep_036
  · exact sep_037
  · exact sep_038
  · exact sep_039
  · exact sep_040
  · exact sep_041
  · exact sep_042
  · exact sep_043
  · exact sep_044
  · exact sep_045
  · exact sep_046
  · exact sep_047
  · exact sep_048
  · exact sep_049
  · exact sep_050
  · exact sep_051
  · exact sep_052
  · exact sep_053
  · exact sep_054
  · exact sep_055
  · exact sep_056
  · exact sep_057
  · exact sep_058

end CollatzConjecture.TauStep193834Block0
