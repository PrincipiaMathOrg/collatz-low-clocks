import Collatz.Community.Ledger.RegistryTiedCensusCore

namespace CollatzConjecture.RegistryTiedCensusCertificate
open RegistryTiedCensusCore
set_option cbv.warning false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

private theorem row_000 : testChunk 0 expected[0]! = true := by decide +kernel
private theorem row_001 : testChunk 1 expected[1]! = true := by decide +kernel
private theorem row_002 : testChunk 2 expected[2]! = true := by decide +kernel
private theorem row_003 : testChunk 3 expected[3]! = true := by decide +kernel
private theorem row_004 : testChunk 4 expected[4]! = true := by decide +kernel
private theorem row_005 : testChunk 5 expected[5]! = true := by decide +kernel
private theorem row_006 : testChunk 6 expected[6]! = true := by decide +kernel
private theorem row_007 : testChunk 7 expected[7]! = true := by decide +kernel
private theorem row_008 : testChunk 8 expected[8]! = true := by decide +kernel
private theorem row_009 : testChunk 9 expected[9]! = true := by decide +kernel
private theorem row_010 : testChunk 10 expected[10]! = true := by decide +kernel
private theorem row_011 : testChunk 11 expected[11]! = true := by decide +kernel
private theorem row_012 : testChunk 12 expected[12]! = true := by decide +kernel
private theorem row_013 : testChunk 13 expected[13]! = true := by decide +kernel
private theorem row_014 : testChunk 14 expected[14]! = true := by decide +kernel
private theorem row_015 : testChunk 15 expected[15]! = true := by decide +kernel
private theorem row_016 : testChunk 16 expected[16]! = true := by decide +kernel
private theorem row_017 : testChunk 17 expected[17]! = true := by decide +kernel
private theorem row_018 : testChunk 18 expected[18]! = true := by decide +kernel
private theorem row_019 : testChunk 19 expected[19]! = true := by decide +kernel
private theorem row_020 : testChunk 20 expected[20]! = true := by decide +kernel
private theorem row_021 : testChunk 21 expected[21]! = true := by decide +kernel
private theorem row_022 : testChunk 22 expected[22]! = true := by decide +kernel
private theorem row_023 : testChunk 23 expected[23]! = true := by decide +kernel
private theorem row_024 : testChunk 24 expected[24]! = true := by decide +kernel
private theorem row_025 : testChunk 25 expected[25]! = true := by decide +kernel
private theorem row_026 : testChunk 26 expected[26]! = true := by decide +kernel
private theorem row_027 : testChunk 27 expected[27]! = true := by decide +kernel
private theorem row_028 : testChunk 28 expected[28]! = true := by decide +kernel
private theorem row_029 : testChunk 29 expected[29]! = true := by decide +kernel
private theorem row_030 : testChunk 30 expected[30]! = true := by decide +kernel
private theorem row_031 : testChunk 31 expected[31]! = true := by decide +kernel
private theorem row_032 : testChunk 32 expected[32]! = true := by decide +kernel
private theorem row_033 : testChunk 33 expected[33]! = true := by decide +kernel
private theorem row_034 : testChunk 34 expected[34]! = true := by decide +kernel
private theorem row_035 : testChunk 35 expected[35]! = true := by decide +kernel
private theorem row_036 : testChunk 36 expected[36]! = true := by decide +kernel
private theorem row_037 : testChunk 37 expected[37]! = true := by decide +kernel
private theorem row_038 : testChunk 38 expected[38]! = true := by decide +kernel
private theorem row_039 : testChunk 39 expected[39]! = true := by decide +kernel
private theorem row_040 : testChunk 40 expected[40]! = true := by decide +kernel
private theorem row_041 : testChunk 41 expected[41]! = true := by decide +kernel
private theorem row_042 : testChunk 42 expected[42]! = true := by decide +kernel
private theorem row_043 : testChunk 43 expected[43]! = true := by decide +kernel
private theorem row_044 : testChunk 44 expected[44]! = true := by decide +kernel
private theorem row_045 : testChunk 45 expected[45]! = true := by decide +kernel
private theorem row_046 : testChunk 46 expected[46]! = true := by decide +kernel
private theorem row_047 : testChunk 47 expected[47]! = true := by decide +kernel
private theorem row_048 : testChunk 48 expected[48]! = true := by decide +kernel
private theorem row_049 : testChunk 49 expected[49]! = true := by decide +kernel

theorem checked_000 : testBlock 0 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_000
  · exact row_001
  · exact row_002
  · exact row_003
  · exact row_004
  · exact row_005
  · exact row_006
  · exact row_007
  · exact row_008
  · exact row_009

theorem checked_010 : testBlock 10 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_010
  · exact row_011
  · exact row_012
  · exact row_013
  · exact row_014
  · exact row_015
  · exact row_016
  · exact row_017
  · exact row_018
  · exact row_019

theorem checked_020 : testBlock 20 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_020
  · exact row_021
  · exact row_022
  · exact row_023
  · exact row_024
  · exact row_025
  · exact row_026
  · exact row_027
  · exact row_028
  · exact row_029

theorem checked_030 : testBlock 30 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_030
  · exact row_031
  · exact row_032
  · exact row_033
  · exact row_034
  · exact row_035
  · exact row_036
  · exact row_037
  · exact row_038
  · exact row_039

theorem checked_040 : testBlock 40 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_040
  · exact row_041
  · exact row_042
  · exact row_043
  · exact row_044
  · exact row_045
  · exact row_046
  · exact row_047
  · exact row_048
  · exact row_049

end CollatzConjecture.RegistryTiedCensusCertificate
