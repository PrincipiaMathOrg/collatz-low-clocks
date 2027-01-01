import Collatz.Community.Ledger.RegistryTiedCensusCore

namespace CollatzConjecture.RegistryTiedCensusCertificate
open RegistryTiedCensusCore
set_option cbv.warning false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

private theorem row_100 : testChunk 100 expected[100]! = true := by decide +kernel
private theorem row_101 : testChunk 101 expected[101]! = true := by decide +kernel
private theorem row_102 : testChunk 102 expected[102]! = true := by decide +kernel
private theorem row_103 : testChunk 103 expected[103]! = true := by decide +kernel
private theorem row_104 : testChunk 104 expected[104]! = true := by decide +kernel
private theorem row_105 : testChunk 105 expected[105]! = true := by decide +kernel
private theorem row_106 : testChunk 106 expected[106]! = true := by decide +kernel
private theorem row_107 : testChunk 107 expected[107]! = true := by decide +kernel
private theorem row_108 : testChunk 108 expected[108]! = true := by decide +kernel
private theorem row_109 : testChunk 109 expected[109]! = true := by decide +kernel
private theorem row_110 : testChunk 110 expected[110]! = true := by decide +kernel
private theorem row_111 : testChunk 111 expected[111]! = true := by decide +kernel
private theorem row_112 : testChunk 112 expected[112]! = true := by decide +kernel
private theorem row_113 : testChunk 113 expected[113]! = true := by decide +kernel
private theorem row_114 : testChunk 114 expected[114]! = true := by decide +kernel
private theorem row_115 : testChunk 115 expected[115]! = true := by decide +kernel
private theorem row_116 : testChunk 116 expected[116]! = true := by decide +kernel
private theorem row_117 : testChunk 117 expected[117]! = true := by decide +kernel
private theorem row_118 : testChunk 118 expected[118]! = true := by decide +kernel
private theorem row_119 : testChunk 119 expected[119]! = true := by decide +kernel
private theorem row_120 : testChunk 120 expected[120]! = true := by decide +kernel
private theorem row_121 : testChunk 121 expected[121]! = true := by decide +kernel
private theorem row_122 : testChunk 122 expected[122]! = true := by decide +kernel
private theorem row_123 : testChunk 123 expected[123]! = true := by decide +kernel
private theorem row_124 : testChunk 124 expected[124]! = true := by decide +kernel
private theorem row_125 : testChunk 125 expected[125]! = true := by decide +kernel
private theorem row_126 : testChunk 126 expected[126]! = true := by decide +kernel
private theorem row_127 : testChunk 127 expected[127]! = true := by decide +kernel
private theorem row_128 : testChunk 128 expected[128]! = true := by decide +kernel
private theorem row_129 : testChunk 129 expected[129]! = true := by decide +kernel
private theorem row_130 : testChunk 130 expected[130]! = true := by decide +kernel
private theorem row_131 : testChunk 131 expected[131]! = true := by decide +kernel
private theorem row_132 : testChunk 132 expected[132]! = true := by decide +kernel
private theorem row_133 : testChunk 133 expected[133]! = true := by decide +kernel
private theorem row_134 : testChunk 134 expected[134]! = true := by decide +kernel
private theorem row_135 : testChunk 135 expected[135]! = true := by decide +kernel
private theorem row_136 : testChunk 136 expected[136]! = true := by decide +kernel
private theorem row_137 : testChunk 137 expected[137]! = true := by decide +kernel
private theorem row_138 : testChunk 138 expected[138]! = true := by decide +kernel
private theorem row_139 : testChunk 139 expected[139]! = true := by decide +kernel
private theorem row_140 : testChunk 140 expected[140]! = true := by decide +kernel
private theorem row_141 : testChunk 141 expected[141]! = true := by decide +kernel
private theorem row_142 : testChunk 142 expected[142]! = true := by decide +kernel
private theorem row_143 : testChunk 143 expected[143]! = true := by decide +kernel
private theorem row_144 : testChunk 144 expected[144]! = true := by decide +kernel
private theorem row_145 : testChunk 145 expected[145]! = true := by decide +kernel
private theorem row_146 : testChunk 146 expected[146]! = true := by decide +kernel
private theorem row_147 : testChunk 147 expected[147]! = true := by decide +kernel
private theorem row_148 : testChunk 148 expected[148]! = true := by decide +kernel
private theorem row_149 : testChunk 149 expected[149]! = true := by decide +kernel

theorem checked_100 : testBlock 100 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_100
  · exact row_101
  · exact row_102
  · exact row_103
  · exact row_104
  · exact row_105
  · exact row_106
  · exact row_107
  · exact row_108
  · exact row_109

theorem checked_110 : testBlock 110 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_110
  · exact row_111
  · exact row_112
  · exact row_113
  · exact row_114
  · exact row_115
  · exact row_116
  · exact row_117
  · exact row_118
  · exact row_119

theorem checked_120 : testBlock 120 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_120
  · exact row_121
  · exact row_122
  · exact row_123
  · exact row_124
  · exact row_125
  · exact row_126
  · exact row_127
  · exact row_128
  · exact row_129

theorem checked_130 : testBlock 130 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_130
  · exact row_131
  · exact row_132
  · exact row_133
  · exact row_134
  · exact row_135
  · exact row_136
  · exact row_137
  · exact row_138
  · exact row_139

theorem checked_140 : testBlock 140 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_140
  · exact row_141
  · exact row_142
  · exact row_143
  · exact row_144
  · exact row_145
  · exact row_146
  · exact row_147
  · exact row_148
  · exact row_149

end CollatzConjecture.RegistryTiedCensusCertificate
