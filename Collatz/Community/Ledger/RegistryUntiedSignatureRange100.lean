import Collatz.Community.Ledger.RegistryUntiedSignatureKernel

namespace CollatzConjecture.RegistryUntiedSignatureCertificate
open RegistryUntiedSignatureKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

private theorem row_100 : test 100=true := by decide +kernel
private theorem row_101 : test 101=true := by decide +kernel
private theorem row_102 : test 102=true := by decide +kernel
private theorem row_103 : test 103=true := by decide +kernel
private theorem row_104 : test 104=true := by decide +kernel
private theorem row_105 : test 105=true := by decide +kernel
private theorem row_106 : test 106=true := by decide +kernel
private theorem row_107 : test 107=true := by decide +kernel
private theorem row_108 : test 108=true := by decide +kernel
private theorem row_109 : test 109=true := by decide +kernel
private theorem row_110 : test 110=true := by decide +kernel
private theorem row_111 : test 111=true := by decide +kernel
private theorem row_112 : test 112=true := by decide +kernel
private theorem row_113 : test 113=true := by decide +kernel
private theorem row_114 : test 114=true := by decide +kernel
private theorem row_115 : test 115=true := by decide +kernel
private theorem row_116 : test 116=true := by decide +kernel
private theorem row_117 : test 117=true := by decide +kernel
private theorem row_118 : test 118=true := by decide +kernel
private theorem row_119 : test 119=true := by decide +kernel
private theorem row_120 : test 120=true := by decide +kernel
private theorem row_121 : test 121=true := by decide +kernel
private theorem row_122 : test 122=true := by decide +kernel
private theorem row_123 : test 123=true := by decide +kernel
private theorem row_124 : test 124=true := by decide +kernel
private theorem row_125 : test 125=true := by decide +kernel
private theorem row_126 : test 126=true := by decide +kernel
private theorem row_127 : test 127=true := by decide +kernel
private theorem row_128 : test 128=true := by decide +kernel
private theorem row_129 : test 129=true := by decide +kernel
private theorem row_130 : test 130=true := by decide +kernel
private theorem row_131 : test 131=true := by decide +kernel
private theorem row_132 : test 132=true := by decide +kernel
private theorem row_133 : test 133=true := by decide +kernel
private theorem row_134 : test 134=true := by decide +kernel
private theorem row_135 : test 135=true := by decide +kernel
private theorem row_136 : test 136=true := by decide +kernel
private theorem row_137 : test 137=true := by decide +kernel
private theorem row_138 : test 138=true := by decide +kernel
private theorem row_139 : test 139=true := by decide +kernel
private theorem row_140 : test 140=true := by decide +kernel
private theorem row_141 : test 141=true := by decide +kernel
private theorem row_142 : test 142=true := by decide +kernel
private theorem row_143 : test 143=true := by decide +kernel
private theorem row_144 : test 144=true := by decide +kernel
private theorem row_145 : test 145=true := by decide +kernel
private theorem row_146 : test 146=true := by decide +kernel
private theorem row_147 : test 147=true := by decide +kernel
private theorem row_148 : test 148=true := by decide +kernel
private theorem row_149 : test 149=true := by decide +kernel

theorem range_100 (i : ℕ) (lo : 100 ≤ i) (hi : i < 150) : test i=true := by
  interval_cases i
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

end CollatzConjecture.RegistryUntiedSignatureCertificate
