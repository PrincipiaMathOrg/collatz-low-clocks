import Collatz.Community.Ledger.RegistryTiedCensusCore

namespace CollatzConjecture.RegistryTiedCensusCertificate
open RegistryTiedCensusCore
set_option cbv.warning false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

private theorem row_050 : testChunk 50 expected[50]! = true := by decide +kernel
private theorem row_051 : testChunk 51 expected[51]! = true := by decide +kernel
private theorem row_052 : testChunk 52 expected[52]! = true := by decide +kernel
private theorem row_053 : testChunk 53 expected[53]! = true := by decide +kernel
private theorem row_054 : testChunk 54 expected[54]! = true := by decide +kernel
private theorem row_055 : testChunk 55 expected[55]! = true := by decide +kernel
private theorem row_056 : testChunk 56 expected[56]! = true := by decide +kernel
private theorem row_057 : testChunk 57 expected[57]! = true := by decide +kernel
private theorem row_058 : testChunk 58 expected[58]! = true := by decide +kernel
private theorem row_059 : testChunk 59 expected[59]! = true := by decide +kernel
private theorem row_060 : testChunk 60 expected[60]! = true := by decide +kernel
private theorem row_061 : testChunk 61 expected[61]! = true := by decide +kernel
private theorem row_062 : testChunk 62 expected[62]! = true := by decide +kernel
private theorem row_063 : testChunk 63 expected[63]! = true := by decide +kernel
private theorem row_064 : testChunk 64 expected[64]! = true := by decide +kernel
private theorem row_065 : testChunk 65 expected[65]! = true := by decide +kernel
private theorem row_066 : testChunk 66 expected[66]! = true := by decide +kernel
private theorem row_067 : testChunk 67 expected[67]! = true := by decide +kernel
private theorem row_068 : testChunk 68 expected[68]! = true := by decide +kernel
private theorem row_069 : testChunk 69 expected[69]! = true := by decide +kernel
private theorem row_070 : testChunk 70 expected[70]! = true := by decide +kernel
private theorem row_071 : testChunk 71 expected[71]! = true := by decide +kernel
private theorem row_072 : testChunk 72 expected[72]! = true := by decide +kernel
private theorem row_073 : testChunk 73 expected[73]! = true := by decide +kernel
private theorem row_074 : testChunk 74 expected[74]! = true := by decide +kernel
private theorem row_075 : testChunk 75 expected[75]! = true := by decide +kernel
private theorem row_076 : testChunk 76 expected[76]! = true := by decide +kernel
private theorem row_077 : testChunk 77 expected[77]! = true := by decide +kernel
private theorem row_078 : testChunk 78 expected[78]! = true := by decide +kernel
private theorem row_079 : testChunk 79 expected[79]! = true := by decide +kernel
private theorem row_080 : testChunk 80 expected[80]! = true := by decide +kernel
private theorem row_081 : testChunk 81 expected[81]! = true := by decide +kernel
private theorem row_082 : testChunk 82 expected[82]! = true := by decide +kernel
private theorem row_083 : testChunk 83 expected[83]! = true := by decide +kernel
private theorem row_084 : testChunk 84 expected[84]! = true := by decide +kernel
private theorem row_085 : testChunk 85 expected[85]! = true := by decide +kernel
private theorem row_086 : testChunk 86 expected[86]! = true := by decide +kernel
private theorem row_087 : testChunk 87 expected[87]! = true := by decide +kernel
private theorem row_088 : testChunk 88 expected[88]! = true := by decide +kernel
private theorem row_089 : testChunk 89 expected[89]! = true := by decide +kernel
private theorem row_090 : testChunk 90 expected[90]! = true := by decide +kernel
private theorem row_091 : testChunk 91 expected[91]! = true := by decide +kernel
private theorem row_092 : testChunk 92 expected[92]! = true := by decide +kernel
private theorem row_093 : testChunk 93 expected[93]! = true := by decide +kernel
private theorem row_094 : testChunk 94 expected[94]! = true := by decide +kernel
private theorem row_095 : testChunk 95 expected[95]! = true := by decide +kernel
private theorem row_096 : testChunk 96 expected[96]! = true := by decide +kernel
private theorem row_097 : testChunk 97 expected[97]! = true := by decide +kernel
private theorem row_098 : testChunk 98 expected[98]! = true := by decide +kernel
private theorem row_099 : testChunk 99 expected[99]! = true := by decide +kernel

theorem checked_050 : testBlock 50 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_050
  · exact row_051
  · exact row_052
  · exact row_053
  · exact row_054
  · exact row_055
  · exact row_056
  · exact row_057
  · exact row_058
  · exact row_059

theorem checked_060 : testBlock 60 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_060
  · exact row_061
  · exact row_062
  · exact row_063
  · exact row_064
  · exact row_065
  · exact row_066
  · exact row_067
  · exact row_068
  · exact row_069

theorem checked_070 : testBlock 70 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_070
  · exact row_071
  · exact row_072
  · exact row_073
  · exact row_074
  · exact row_075
  · exact row_076
  · exact row_077
  · exact row_078
  · exact row_079

theorem checked_080 : testBlock 80 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_080
  · exact row_081
  · exact row_082
  · exact row_083
  · exact row_084
  · exact row_085
  · exact row_086
  · exact row_087
  · exact row_088
  · exact row_089

theorem checked_090 : testBlock 90 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_090
  · exact row_091
  · exact row_092
  · exact row_093
  · exact row_094
  · exact row_095
  · exact row_096
  · exact row_097
  · exact row_098
  · exact row_099

end CollatzConjecture.RegistryTiedCensusCertificate
