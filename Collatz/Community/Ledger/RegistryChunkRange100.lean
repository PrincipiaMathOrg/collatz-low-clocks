import Collatz.Community.Ledger.RegistryPermutationChecks

/-! Individually kernel-checked canonical registry chunks. Each computation proves the original check through the verified dyadic-witness implementation. -/
namespace CollatzConjecture.RegistryChunkCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_100 : RegistryChunkData.chunkOK 100=true := RegistryPermutationChecks.cert_sound (i:=100) (by decide +kernel)
private theorem checked_101 : RegistryChunkData.chunkOK 101=true := RegistryPermutationChecks.cert_sound (i:=101) (by decide +kernel)
private theorem checked_102 : RegistryChunkData.chunkOK 102=true := RegistryPermutationChecks.cert_sound (i:=102) (by decide +kernel)
private theorem checked_103 : RegistryChunkData.chunkOK 103=true := RegistryPermutationChecks.cert_sound (i:=103) (by decide +kernel)
private theorem checked_104 : RegistryChunkData.chunkOK 104=true := RegistryPermutationChecks.cert_sound (i:=104) (by decide +kernel)
private theorem checked_105 : RegistryChunkData.chunkOK 105=true := RegistryPermutationChecks.cert_sound (i:=105) (by decide +kernel)
private theorem checked_106 : RegistryChunkData.chunkOK 106=true := RegistryPermutationChecks.cert_sound (i:=106) (by decide +kernel)
private theorem checked_107 : RegistryChunkData.chunkOK 107=true := RegistryPermutationChecks.cert_sound (i:=107) (by decide +kernel)
private theorem checked_108 : RegistryChunkData.chunkOK 108=true := RegistryPermutationChecks.cert_sound (i:=108) (by decide +kernel)
private theorem checked_109 : RegistryChunkData.chunkOK 109=true := RegistryPermutationChecks.cert_sound (i:=109) (by decide +kernel)
private theorem checked_110 : RegistryChunkData.chunkOK 110=true := RegistryPermutationChecks.cert_sound (i:=110) (by decide +kernel)
private theorem checked_111 : RegistryChunkData.chunkOK 111=true := RegistryPermutationChecks.cert_sound (i:=111) (by decide +kernel)
private theorem checked_112 : RegistryChunkData.chunkOK 112=true := RegistryPermutationChecks.cert_sound (i:=112) (by decide +kernel)
private theorem checked_113 : RegistryChunkData.chunkOK 113=true := RegistryPermutationChecks.cert_sound (i:=113) (by decide +kernel)
private theorem checked_114 : RegistryChunkData.chunkOK 114=true := RegistryPermutationChecks.cert_sound (i:=114) (by decide +kernel)
private theorem checked_115 : RegistryChunkData.chunkOK 115=true := RegistryPermutationChecks.cert_sound (i:=115) (by decide +kernel)
private theorem checked_116 : RegistryChunkData.chunkOK 116=true := RegistryPermutationChecks.cert_sound (i:=116) (by decide +kernel)
private theorem checked_117 : RegistryChunkData.chunkOK 117=true := RegistryPermutationChecks.cert_sound (i:=117) (by decide +kernel)
private theorem checked_118 : RegistryChunkData.chunkOK 118=true := RegistryPermutationChecks.cert_sound (i:=118) (by decide +kernel)
private theorem checked_119 : RegistryChunkData.chunkOK 119=true := RegistryPermutationChecks.cert_sound (i:=119) (by decide +kernel)
private theorem checked_120 : RegistryChunkData.chunkOK 120=true := RegistryPermutationChecks.cert_sound (i:=120) (by decide +kernel)
private theorem checked_121 : RegistryChunkData.chunkOK 121=true := RegistryPermutationChecks.cert_sound (i:=121) (by decide +kernel)
private theorem checked_122 : RegistryChunkData.chunkOK 122=true := RegistryPermutationChecks.cert_sound (i:=122) (by decide +kernel)
private theorem checked_123 : RegistryChunkData.chunkOK 123=true := RegistryPermutationChecks.cert_sound (i:=123) (by decide +kernel)
private theorem checked_124 : RegistryChunkData.chunkOK 124=true := RegistryPermutationChecks.cert_sound (i:=124) (by decide +kernel)
private theorem checked_125 : RegistryChunkData.chunkOK 125=true := RegistryPermutationChecks.cert_sound (i:=125) (by decide +kernel)
private theorem checked_126 : RegistryChunkData.chunkOK 126=true := RegistryPermutationChecks.cert_sound (i:=126) (by decide +kernel)
private theorem checked_127 : RegistryChunkData.chunkOK 127=true := RegistryPermutationChecks.cert_sound (i:=127) (by decide +kernel)
private theorem checked_128 : RegistryChunkData.chunkOK 128=true := RegistryPermutationChecks.cert_sound (i:=128) (by decide +kernel)
private theorem checked_129 : RegistryChunkData.chunkOK 129=true := RegistryPermutationChecks.cert_sound (i:=129) (by decide +kernel)
private theorem checked_130 : RegistryChunkData.chunkOK 130=true := RegistryPermutationChecks.cert_sound (i:=130) (by decide +kernel)
private theorem checked_131 : RegistryChunkData.chunkOK 131=true := RegistryPermutationChecks.cert_sound (i:=131) (by decide +kernel)
private theorem checked_132 : RegistryChunkData.chunkOK 132=true := RegistryPermutationChecks.cert_sound (i:=132) (by decide +kernel)
private theorem checked_133 : RegistryChunkData.chunkOK 133=true := RegistryPermutationChecks.cert_sound (i:=133) (by decide +kernel)
private theorem checked_134 : RegistryChunkData.chunkOK 134=true := RegistryPermutationChecks.cert_sound (i:=134) (by decide +kernel)
private theorem checked_135 : RegistryChunkData.chunkOK 135=true := RegistryPermutationChecks.cert_sound (i:=135) (by decide +kernel)
private theorem checked_136 : RegistryChunkData.chunkOK 136=true := RegistryPermutationChecks.cert_sound (i:=136) (by decide +kernel)
private theorem checked_137 : RegistryChunkData.chunkOK 137=true := RegistryPermutationChecks.cert_sound (i:=137) (by decide +kernel)
private theorem checked_138 : RegistryChunkData.chunkOK 138=true := RegistryPermutationChecks.cert_sound (i:=138) (by decide +kernel)
private theorem checked_139 : RegistryChunkData.chunkOK 139=true := RegistryPermutationChecks.cert_sound (i:=139) (by decide +kernel)
private theorem checked_140 : RegistryChunkData.chunkOK 140=true := RegistryPermutationChecks.cert_sound (i:=140) (by decide +kernel)
private theorem checked_141 : RegistryChunkData.chunkOK 141=true := RegistryPermutationChecks.cert_sound (i:=141) (by decide +kernel)
private theorem checked_142 : RegistryChunkData.chunkOK 142=true := RegistryPermutationChecks.cert_sound (i:=142) (by decide +kernel)
private theorem checked_143 : RegistryChunkData.chunkOK 143=true := RegistryPermutationChecks.cert_sound (i:=143) (by decide +kernel)
private theorem checked_144 : RegistryChunkData.chunkOK 144=true := RegistryPermutationChecks.cert_sound (i:=144) (by decide +kernel)
private theorem checked_145 : RegistryChunkData.chunkOK 145=true := RegistryPermutationChecks.cert_sound (i:=145) (by decide +kernel)
private theorem checked_146 : RegistryChunkData.chunkOK 146=true := RegistryPermutationChecks.cert_sound (i:=146) (by decide +kernel)
private theorem checked_147 : RegistryChunkData.chunkOK 147=true := RegistryPermutationChecks.cert_sound (i:=147) (by decide +kernel)
private theorem checked_148 : RegistryChunkData.chunkOK 148=true := RegistryPermutationChecks.cert_sound (i:=148) (by decide +kernel)
private theorem checked_149 : RegistryChunkData.chunkOK 149=true := RegistryPermutationChecks.cert_sound (i:=149) (by decide +kernel)

theorem range_100_150 (i : ℕ) (lo : 100 ≤ i) (hi : i < 150) : RegistryChunkData.chunkOK i=true := by
  interval_cases i
  · exact checked_100
  · exact checked_101
  · exact checked_102
  · exact checked_103
  · exact checked_104
  · exact checked_105
  · exact checked_106
  · exact checked_107
  · exact checked_108
  · exact checked_109
  · exact checked_110
  · exact checked_111
  · exact checked_112
  · exact checked_113
  · exact checked_114
  · exact checked_115
  · exact checked_116
  · exact checked_117
  · exact checked_118
  · exact checked_119
  · exact checked_120
  · exact checked_121
  · exact checked_122
  · exact checked_123
  · exact checked_124
  · exact checked_125
  · exact checked_126
  · exact checked_127
  · exact checked_128
  · exact checked_129
  · exact checked_130
  · exact checked_131
  · exact checked_132
  · exact checked_133
  · exact checked_134
  · exact checked_135
  · exact checked_136
  · exact checked_137
  · exact checked_138
  · exact checked_139
  · exact checked_140
  · exact checked_141
  · exact checked_142
  · exact checked_143
  · exact checked_144
  · exact checked_145
  · exact checked_146
  · exact checked_147
  · exact checked_148
  · exact checked_149

end CollatzConjecture.RegistryChunkCertificates
