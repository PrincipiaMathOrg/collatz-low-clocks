import Collatz.Community.Ledger.TauStep193834Defs

/-! Ray separation test of `TauStep193834Defs.sepOK` on chunks `118 ≤ i < 177` of the paper table. -/

namespace CollatzConjecture.TauStep193834Block2

open TauStep193834Defs

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem sep_118 : sepAt 118 = true := by decide +kernel
private theorem sep_119 : sepAt 119 = true := by decide +kernel
private theorem sep_120 : sepAt 120 = true := by decide +kernel
private theorem sep_121 : sepAt 121 = true := by decide +kernel
private theorem sep_122 : sepAt 122 = true := by decide +kernel
private theorem sep_123 : sepAt 123 = true := by decide +kernel
private theorem sep_124 : sepAt 124 = true := by decide +kernel
private theorem sep_125 : sepAt 125 = true := by decide +kernel
private theorem sep_126 : sepAt 126 = true := by decide +kernel
private theorem sep_127 : sepAt 127 = true := by decide +kernel
private theorem sep_128 : sepAt 128 = true := by decide +kernel
private theorem sep_129 : sepAt 129 = true := by decide +kernel
private theorem sep_130 : sepAt 130 = true := by decide +kernel
private theorem sep_131 : sepAt 131 = true := by decide +kernel
private theorem sep_132 : sepAt 132 = true := by decide +kernel
private theorem sep_133 : sepAt 133 = true := by decide +kernel
private theorem sep_134 : sepAt 134 = true := by decide +kernel
private theorem sep_135 : sepAt 135 = true := by decide +kernel
private theorem sep_136 : sepAt 136 = true := by decide +kernel
private theorem sep_137 : sepAt 137 = true := by decide +kernel
private theorem sep_138 : sepAt 138 = true := by decide +kernel
private theorem sep_139 : sepAt 139 = true := by decide +kernel
private theorem sep_140 : sepAt 140 = true := by decide +kernel
private theorem sep_141 : sepAt 141 = true := by decide +kernel
private theorem sep_142 : sepAt 142 = true := by decide +kernel
private theorem sep_143 : sepAt 143 = true := by decide +kernel
private theorem sep_144 : sepAt 144 = true := by decide +kernel
private theorem sep_145 : sepAt 145 = true := by decide +kernel
private theorem sep_146 : sepAt 146 = true := by decide +kernel
private theorem sep_147 : sepAt 147 = true := by decide +kernel
private theorem sep_148 : sepAt 148 = true := by decide +kernel
private theorem sep_149 : sepAt 149 = true := by decide +kernel
private theorem sep_150 : sepAt 150 = true := by decide +kernel
private theorem sep_151 : sepAt 151 = true := by decide +kernel
private theorem sep_152 : sepAt 152 = true := by decide +kernel
private theorem sep_153 : sepAt 153 = true := by decide +kernel
private theorem sep_154 : sepAt 154 = true := by decide +kernel
private theorem sep_155 : sepAt 155 = true := by decide +kernel
private theorem sep_156 : sepAt 156 = true := by decide +kernel
private theorem sep_157 : sepAt 157 = true := by decide +kernel
private theorem sep_158 : sepAt 158 = true := by decide +kernel
private theorem sep_159 : sepAt 159 = true := by decide +kernel
private theorem sep_160 : sepAt 160 = true := by decide +kernel
private theorem sep_161 : sepAt 161 = true := by decide +kernel
private theorem sep_162 : sepAt 162 = true := by decide +kernel
private theorem sep_163 : sepAt 163 = true := by decide +kernel
private theorem sep_164 : sepAt 164 = true := by decide +kernel
private theorem sep_165 : sepAt 165 = true := by decide +kernel
private theorem sep_166 : sepAt 166 = true := by decide +kernel
private theorem sep_167 : sepAt 167 = true := by decide +kernel
private theorem sep_168 : sepAt 168 = true := by decide +kernel
private theorem sep_169 : sepAt 169 = true := by decide +kernel
private theorem sep_170 : sepAt 170 = true := by decide +kernel
private theorem sep_171 : sepAt 171 = true := by decide +kernel
private theorem sep_172 : sepAt 172 = true := by decide +kernel
private theorem sep_173 : sepAt 173 = true := by decide +kernel
private theorem sep_174 : sepAt 174 = true := by decide +kernel
private theorem sep_175 : sepAt 175 = true := by decide +kernel
private theorem sep_176 : sepAt 176 = true := by decide +kernel

theorem block : ∀ i, 118 ≤ i → i < 177 → sepAt i = true := by
  intro i h1 h2
  interval_cases i
  · exact sep_118
  · exact sep_119
  · exact sep_120
  · exact sep_121
  · exact sep_122
  · exact sep_123
  · exact sep_124
  · exact sep_125
  · exact sep_126
  · exact sep_127
  · exact sep_128
  · exact sep_129
  · exact sep_130
  · exact sep_131
  · exact sep_132
  · exact sep_133
  · exact sep_134
  · exact sep_135
  · exact sep_136
  · exact sep_137
  · exact sep_138
  · exact sep_139
  · exact sep_140
  · exact sep_141
  · exact sep_142
  · exact sep_143
  · exact sep_144
  · exact sep_145
  · exact sep_146
  · exact sep_147
  · exact sep_148
  · exact sep_149
  · exact sep_150
  · exact sep_151
  · exact sep_152
  · exact sep_153
  · exact sep_154
  · exact sep_155
  · exact sep_156
  · exact sep_157
  · exact sep_158
  · exact sep_159
  · exact sep_160
  · exact sep_161
  · exact sep_162
  · exact sep_163
  · exact sep_164
  · exact sep_165
  · exact sep_166
  · exact sep_167
  · exact sep_168
  · exact sep_169
  · exact sep_170
  · exact sep_171
  · exact sep_172
  · exact sep_173
  · exact sep_174
  · exact sep_175
  · exact sep_176

end CollatzConjecture.TauStep193834Block2
