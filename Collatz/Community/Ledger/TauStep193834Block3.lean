import Collatz.Community.Ledger.TauStep193834Defs

/-! Ray separation test of `TauStep193834Defs.sepOK` on chunks `177 ≤ i < 236` of the paper table. -/

namespace CollatzConjecture.TauStep193834Block3

open TauStep193834Defs

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem sep_177 : sepAt 177 = true := by decide +kernel
private theorem sep_178 : sepAt 178 = true := by decide +kernel
private theorem sep_179 : sepAt 179 = true := by decide +kernel
private theorem sep_180 : sepAt 180 = true := by decide +kernel
private theorem sep_181 : sepAt 181 = true := by decide +kernel
private theorem sep_182 : sepAt 182 = true := by decide +kernel
private theorem sep_183 : sepAt 183 = true := by decide +kernel
private theorem sep_184 : sepAt 184 = true := by decide +kernel
private theorem sep_185 : sepAt 185 = true := by decide +kernel
private theorem sep_186 : sepAt 186 = true := by decide +kernel
private theorem sep_187 : sepAt 187 = true := by decide +kernel
private theorem sep_188 : sepAt 188 = true := by decide +kernel
private theorem sep_189 : sepAt 189 = true := by decide +kernel
private theorem sep_190 : sepAt 190 = true := by decide +kernel
private theorem sep_191 : sepAt 191 = true := by decide +kernel
private theorem sep_192 : sepAt 192 = true := by decide +kernel
private theorem sep_193 : sepAt 193 = true := by decide +kernel
private theorem sep_194 : sepAt 194 = true := by decide +kernel
private theorem sep_195 : sepAt 195 = true := by decide +kernel
private theorem sep_196 : sepAt 196 = true := by decide +kernel
private theorem sep_197 : sepAt 197 = true := by decide +kernel
private theorem sep_198 : sepAt 198 = true := by decide +kernel
private theorem sep_199 : sepAt 199 = true := by decide +kernel
private theorem sep_200 : sepAt 200 = true := by decide +kernel
private theorem sep_201 : sepAt 201 = true := by decide +kernel
private theorem sep_202 : sepAt 202 = true := by decide +kernel
private theorem sep_203 : sepAt 203 = true := by decide +kernel
private theorem sep_204 : sepAt 204 = true := by decide +kernel
private theorem sep_205 : sepAt 205 = true := by decide +kernel
private theorem sep_206 : sepAt 206 = true := by decide +kernel
private theorem sep_207 : sepAt 207 = true := by decide +kernel
private theorem sep_208 : sepAt 208 = true := by decide +kernel
private theorem sep_209 : sepAt 209 = true := by decide +kernel
private theorem sep_210 : sepAt 210 = true := by decide +kernel
private theorem sep_211 : sepAt 211 = true := by decide +kernel
private theorem sep_212 : sepAt 212 = true := by decide +kernel
private theorem sep_213 : sepAt 213 = true := by decide +kernel
private theorem sep_214 : sepAt 214 = true := by decide +kernel
private theorem sep_215 : sepAt 215 = true := by decide +kernel
private theorem sep_216 : sepAt 216 = true := by decide +kernel
private theorem sep_217 : sepAt 217 = true := by decide +kernel
private theorem sep_218 : sepAt 218 = true := by decide +kernel
private theorem sep_219 : sepAt 219 = true := by decide +kernel
private theorem sep_220 : sepAt 220 = true := by decide +kernel
private theorem sep_221 : sepAt 221 = true := by decide +kernel
private theorem sep_222 : sepAt 222 = true := by decide +kernel
private theorem sep_223 : sepAt 223 = true := by decide +kernel
private theorem sep_224 : sepAt 224 = true := by decide +kernel
private theorem sep_225 : sepAt 225 = true := by decide +kernel
private theorem sep_226 : sepAt 226 = true := by decide +kernel
private theorem sep_227 : sepAt 227 = true := by decide +kernel
private theorem sep_228 : sepAt 228 = true := by decide +kernel
private theorem sep_229 : sepAt 229 = true := by decide +kernel
private theorem sep_230 : sepAt 230 = true := by decide +kernel
private theorem sep_231 : sepAt 231 = true := by decide +kernel
private theorem sep_232 : sepAt 232 = true := by decide +kernel
private theorem sep_233 : sepAt 233 = true := by decide +kernel
private theorem sep_234 : sepAt 234 = true := by decide +kernel
private theorem sep_235 : sepAt 235 = true := by decide +kernel

theorem block : ∀ i, 177 ≤ i → i < 236 → sepAt i = true := by
  intro i h1 h2
  interval_cases i
  · exact sep_177
  · exact sep_178
  · exact sep_179
  · exact sep_180
  · exact sep_181
  · exact sep_182
  · exact sep_183
  · exact sep_184
  · exact sep_185
  · exact sep_186
  · exact sep_187
  · exact sep_188
  · exact sep_189
  · exact sep_190
  · exact sep_191
  · exact sep_192
  · exact sep_193
  · exact sep_194
  · exact sep_195
  · exact sep_196
  · exact sep_197
  · exact sep_198
  · exact sep_199
  · exact sep_200
  · exact sep_201
  · exact sep_202
  · exact sep_203
  · exact sep_204
  · exact sep_205
  · exact sep_206
  · exact sep_207
  · exact sep_208
  · exact sep_209
  · exact sep_210
  · exact sep_211
  · exact sep_212
  · exact sep_213
  · exact sep_214
  · exact sep_215
  · exact sep_216
  · exact sep_217
  · exact sep_218
  · exact sep_219
  · exact sep_220
  · exact sep_221
  · exact sep_222
  · exact sep_223
  · exact sep_224
  · exact sep_225
  · exact sep_226
  · exact sep_227
  · exact sep_228
  · exact sep_229
  · exact sep_230
  · exact sep_231
  · exact sep_232
  · exact sep_233
  · exact sep_234
  · exact sep_235

end CollatzConjecture.TauStep193834Block3
