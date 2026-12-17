import Collatz.Community.Ledger.RegistryTiedCensusCore

namespace CollatzConjecture.RegistryTiedCensusCertificate
open RegistryTiedCensusCore
set_option cbv.warning false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

private theorem row_150 : testChunk 150 expected[150]! = true := by decide +kernel
private theorem row_151 : testChunk 151 expected[151]! = true := by decide +kernel
private theorem row_152 : testChunk 152 expected[152]! = true := by decide +kernel
private theorem row_153 : testChunk 153 expected[153]! = true := by decide +kernel
private theorem row_154 : testChunk 154 expected[154]! = true := by decide +kernel
private theorem row_155 : testChunk 155 expected[155]! = true := by decide +kernel
private theorem row_156 : testChunk 156 expected[156]! = true := by decide +kernel
private theorem row_157 : testChunk 157 expected[157]! = true := by decide +kernel
private theorem row_158 : testChunk 158 expected[158]! = true := by decide +kernel
private theorem row_159 : testChunk 159 expected[159]! = true := by decide +kernel
private theorem row_160 : testChunk 160 expected[160]! = true := by decide +kernel
private theorem row_161 : testChunk 161 expected[161]! = true := by decide +kernel
private theorem row_162 : testChunk 162 expected[162]! = true := by decide +kernel
private theorem row_163 : testChunk 163 expected[163]! = true := by decide +kernel
private theorem row_164 : testChunk 164 expected[164]! = true := by decide +kernel
private theorem row_165 : testChunk 165 expected[165]! = true := by decide +kernel
private theorem row_166 : testChunk 166 expected[166]! = true := by decide +kernel
private theorem row_167 : testChunk 167 expected[167]! = true := by decide +kernel
private theorem row_168 : testChunk 168 expected[168]! = true := by decide +kernel
private theorem row_169 : testChunk 169 expected[169]! = true := by decide +kernel
private theorem row_170 : testChunk 170 expected[170]! = true := by decide +kernel
private theorem row_171 : testChunk 171 expected[171]! = true := by decide +kernel
private theorem row_172 : testChunk 172 expected[172]! = true := by decide +kernel
private theorem row_173 : testChunk 173 expected[173]! = true := by decide +kernel
private theorem row_174 : testChunk 174 expected[174]! = true := by decide +kernel
private theorem row_175 : testChunk 175 expected[175]! = true := by decide +kernel
private theorem row_176 : testChunk 176 expected[176]! = true := by decide +kernel
private theorem row_177 : testChunk 177 expected[177]! = true := by decide +kernel
private theorem row_178 : testChunk 178 expected[178]! = true := by decide +kernel
private theorem row_179 : testChunk 179 expected[179]! = true := by decide +kernel
private theorem row_180 : testChunk 180 expected[180]! = true := by decide +kernel
private theorem row_181 : testChunk 181 expected[181]! = true := by decide +kernel
private theorem row_182 : testChunk 182 expected[182]! = true := by decide +kernel
private theorem row_183 : testChunk 183 expected[183]! = true := by decide +kernel
private theorem row_184 : testChunk 184 expected[184]! = true := by decide +kernel
private theorem row_185 : testChunk 185 expected[185]! = true := by decide +kernel
private theorem row_186 : testChunk 186 expected[186]! = true := by decide +kernel
private theorem row_187 : testChunk 187 expected[187]! = true := by decide +kernel
private theorem row_188 : testChunk 188 expected[188]! = true := by decide +kernel
private theorem row_189 : testChunk 189 expected[189]! = true := by decide +kernel
private theorem row_190 : testChunk 190 expected[190]! = true := by decide +kernel
private theorem row_191 : testChunk 191 expected[191]! = true := by decide +kernel
private theorem row_192 : testChunk 192 expected[192]! = true := by decide +kernel
private theorem row_193 : testChunk 193 expected[193]! = true := by decide +kernel
private theorem row_194 : testChunk 194 expected[194]! = true := by decide +kernel
private theorem row_195 : testChunk 195 expected[195]! = true := by decide +kernel
private theorem row_196 : testChunk 196 expected[196]! = true := by decide +kernel
private theorem row_197 : testChunk 197 expected[197]! = true := by decide +kernel
private theorem row_198 : testChunk 198 expected[198]! = true := by decide +kernel
private theorem row_199 : testChunk 199 expected[199]! = true := by decide +kernel

theorem checked_150 : testBlock 150 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_150
  · exact row_151
  · exact row_152
  · exact row_153
  · exact row_154
  · exact row_155
  · exact row_156
  · exact row_157
  · exact row_158
  · exact row_159

theorem checked_160 : testBlock 160 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_160
  · exact row_161
  · exact row_162
  · exact row_163
  · exact row_164
  · exact row_165
  · exact row_166
  · exact row_167
  · exact row_168
  · exact row_169

theorem checked_170 : testBlock 170 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_170
  · exact row_171
  · exact row_172
  · exact row_173
  · exact row_174
  · exact row_175
  · exact row_176
  · exact row_177
  · exact row_178
  · exact row_179

theorem checked_180 : testBlock 180 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_180
  · exact row_181
  · exact row_182
  · exact row_183
  · exact row_184
  · exact row_185
  · exact row_186
  · exact row_187
  · exact row_188
  · exact row_189

theorem checked_190 : testBlock 190 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_190
  · exact row_191
  · exact row_192
  · exact row_193
  · exact row_194
  · exact row_195
  · exact row_196
  · exact row_197
  · exact row_198
  · exact row_199

end CollatzConjecture.RegistryTiedCensusCertificate
