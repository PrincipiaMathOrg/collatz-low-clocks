import Collatz.Community.Ledger.TauStep193834Defs

/-! Ray separation test of `TauStep193834Defs.sepOK` on chunks `59 ≤ i < 118` of the paper table. -/

namespace CollatzConjecture.TauStep193834Block1

open TauStep193834Defs

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem sep_059 : sepAt 59 = true := by decide +kernel
private theorem sep_060 : sepAt 60 = true := by decide +kernel
private theorem sep_061 : sepAt 61 = true := by decide +kernel
private theorem sep_062 : sepAt 62 = true := by decide +kernel
private theorem sep_063 : sepAt 63 = true := by decide +kernel
private theorem sep_064 : sepAt 64 = true := by decide +kernel
private theorem sep_065 : sepAt 65 = true := by decide +kernel
private theorem sep_066 : sepAt 66 = true := by decide +kernel
private theorem sep_067 : sepAt 67 = true := by decide +kernel
private theorem sep_068 : sepAt 68 = true := by decide +kernel
private theorem sep_069 : sepAt 69 = true := by decide +kernel
private theorem sep_070 : sepAt 70 = true := by decide +kernel
private theorem sep_071 : sepAt 71 = true := by decide +kernel
private theorem sep_072 : sepAt 72 = true := by decide +kernel
private theorem sep_073 : sepAt 73 = true := by decide +kernel
private theorem sep_074 : sepAt 74 = true := by decide +kernel
private theorem sep_075 : sepAt 75 = true := by decide +kernel
private theorem sep_076 : sepAt 76 = true := by decide +kernel
private theorem sep_077 : sepAt 77 = true := by decide +kernel
private theorem sep_078 : sepAt 78 = true := by decide +kernel
private theorem sep_079 : sepAt 79 = true := by decide +kernel
private theorem sep_080 : sepAt 80 = true := by decide +kernel
private theorem sep_081 : sepAt 81 = true := by decide +kernel
private theorem sep_082 : sepAt 82 = true := by decide +kernel
private theorem sep_083 : sepAt 83 = true := by decide +kernel
private theorem sep_084 : sepAt 84 = true := by decide +kernel
private theorem sep_085 : sepAt 85 = true := by decide +kernel
private theorem sep_086 : sepAt 86 = true := by decide +kernel
private theorem sep_087 : sepAt 87 = true := by decide +kernel
private theorem sep_088 : sepAt 88 = true := by decide +kernel
private theorem sep_089 : sepAt 89 = true := by decide +kernel
private theorem sep_090 : sepAt 90 = true := by decide +kernel
private theorem sep_091 : sepAt 91 = true := by decide +kernel
private theorem sep_092 : sepAt 92 = true := by decide +kernel
private theorem sep_093 : sepAt 93 = true := by decide +kernel
private theorem sep_094 : sepAt 94 = true := by decide +kernel
private theorem sep_095 : sepAt 95 = true := by decide +kernel
private theorem sep_096 : sepAt 96 = true := by decide +kernel
private theorem sep_097 : sepAt 97 = true := by decide +kernel
private theorem sep_098 : sepAt 98 = true := by decide +kernel
private theorem sep_099 : sepAt 99 = true := by decide +kernel
private theorem sep_100 : sepAt 100 = true := by decide +kernel
private theorem sep_101 : sepAt 101 = true := by decide +kernel
private theorem sep_102 : sepAt 102 = true := by decide +kernel
private theorem sep_103 : sepAt 103 = true := by decide +kernel
private theorem sep_104 : sepAt 104 = true := by decide +kernel
private theorem sep_105 : sepAt 105 = true := by decide +kernel
private theorem sep_106 : sepAt 106 = true := by decide +kernel
private theorem sep_107 : sepAt 107 = true := by decide +kernel
private theorem sep_108 : sepAt 108 = true := by decide +kernel
private theorem sep_109 : sepAt 109 = true := by decide +kernel
private theorem sep_110 : sepAt 110 = true := by decide +kernel
private theorem sep_111 : sepAt 111 = true := by decide +kernel
private theorem sep_112 : sepAt 112 = true := by decide +kernel
private theorem sep_113 : sepAt 113 = true := by decide +kernel
private theorem sep_114 : sepAt 114 = true := by decide +kernel
private theorem sep_115 : sepAt 115 = true := by decide +kernel
private theorem sep_116 : sepAt 116 = true := by decide +kernel
private theorem sep_117 : sepAt 117 = true := by decide +kernel

theorem block : ∀ i, 59 ≤ i → i < 118 → sepAt i = true := by
  intro i h1 h2
  interval_cases i
  · exact sep_059
  · exact sep_060
  · exact sep_061
  · exact sep_062
  · exact sep_063
  · exact sep_064
  · exact sep_065
  · exact sep_066
  · exact sep_067
  · exact sep_068
  · exact sep_069
  · exact sep_070
  · exact sep_071
  · exact sep_072
  · exact sep_073
  · exact sep_074
  · exact sep_075
  · exact sep_076
  · exact sep_077
  · exact sep_078
  · exact sep_079
  · exact sep_080
  · exact sep_081
  · exact sep_082
  · exact sep_083
  · exact sep_084
  · exact sep_085
  · exact sep_086
  · exact sep_087
  · exact sep_088
  · exact sep_089
  · exact sep_090
  · exact sep_091
  · exact sep_092
  · exact sep_093
  · exact sep_094
  · exact sep_095
  · exact sep_096
  · exact sep_097
  · exact sep_098
  · exact sep_099
  · exact sep_100
  · exact sep_101
  · exact sep_102
  · exact sep_103
  · exact sep_104
  · exact sep_105
  · exact sep_106
  · exact sep_107
  · exact sep_108
  · exact sep_109
  · exact sep_110
  · exact sep_111
  · exact sep_112
  · exact sep_113
  · exact sep_114
  · exact sep_115
  · exact sep_116
  · exact sep_117

end CollatzConjecture.TauStep193834Block1
