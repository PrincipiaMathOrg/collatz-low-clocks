import Collatz.Community.Ledger.RegistryTiedCensusCore

namespace CollatzConjecture.RegistryTiedCensusCertificate
open RegistryTiedCensusCore
set_option cbv.warning false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

private theorem row_200 : testChunk 200 expected[200]! = true := by decide +kernel
private theorem row_201 : testChunk 201 expected[201]! = true := by decide +kernel
private theorem row_202 : testChunk 202 expected[202]! = true := by decide +kernel
private theorem row_203 : testChunk 203 expected[203]! = true := by decide +kernel
private theorem row_204 : testChunk 204 expected[204]! = true := by decide +kernel
private theorem row_205 : testChunk 205 expected[205]! = true := by decide +kernel
private theorem row_206 : testChunk 206 expected[206]! = true := by decide +kernel
private theorem row_207 : testChunk 207 expected[207]! = true := by decide +kernel
private theorem row_208 : testChunk 208 expected[208]! = true := by decide +kernel
private theorem row_209 : testChunk 209 expected[209]! = true := by decide +kernel
private theorem row_210 : testChunk 210 expected[210]! = true := by decide +kernel
private theorem row_211 : testChunk 211 expected[211]! = true := by decide +kernel
private theorem row_212 : testChunk 212 expected[212]! = true := by decide +kernel
private theorem row_213 : testChunk 213 expected[213]! = true := by decide +kernel
private theorem row_214 : testChunk 214 expected[214]! = true := by decide +kernel
private theorem row_215 : testChunk 215 expected[215]! = true := by decide +kernel
private theorem row_216 : testChunk 216 expected[216]! = true := by decide +kernel
private theorem row_217 : testChunk 217 expected[217]! = true := by decide +kernel
private theorem row_218 : testChunk 218 expected[218]! = true := by decide +kernel
private theorem row_219 : testChunk 219 expected[219]! = true := by decide +kernel
private theorem row_220 : testChunk 220 expected[220]! = true := by decide +kernel
private theorem row_221 : testChunk 221 expected[221]! = true := by decide +kernel
private theorem row_222 : testChunk 222 expected[222]! = true := by decide +kernel
private theorem row_223 : testChunk 223 expected[223]! = true := by decide +kernel
private theorem row_224 : testChunk 224 expected[224]! = true := by decide +kernel
private theorem row_225 : testChunk 225 expected[225]! = true := by decide +kernel
private theorem row_226 : testChunk 226 expected[226]! = true := by decide +kernel
private theorem row_227 : testChunk 227 expected[227]! = true := by decide +kernel
private theorem row_228 : testChunk 228 expected[228]! = true := by decide +kernel
private theorem row_229 : testChunk 229 expected[229]! = true := by decide +kernel
private theorem row_230 : testChunk 230 expected[230]! = true := by decide +kernel
private theorem row_231 : testChunk 231 expected[231]! = true := by decide +kernel
private theorem row_232 : testChunk 232 expected[232]! = true := by decide +kernel
private theorem row_233 : testChunk 233 expected[233]! = true := by decide +kernel
private theorem row_234 : testChunk 234 expected[234]! = true := by decide +kernel
private theorem row_235 : testChunk 235 expected[235]! = true := by decide +kernel
private theorem row_236 : testChunk 236 expected[236]! = true := by decide +kernel
private theorem row_237 : testChunk 237 expected[237]! = true := by decide +kernel
private theorem row_238 : testChunk 238 expected[238]! = true := by decide +kernel
private theorem row_239 : testChunk 239 expected[239]! = true := by decide +kernel
private theorem row_240 : testChunk 240 expected[240]! = true := by decide +kernel
private theorem row_241 : testChunk 241 expected[241]! = true := by decide +kernel
private theorem row_242 : testChunk 242 expected[242]! = true := by decide +kernel
private theorem row_243 : testChunk 243 expected[243]! = true := by decide +kernel
private theorem row_244 : testChunk 244 expected[244]! = true := by decide +kernel
private theorem row_245 : testChunk 245 expected[245]! = true := by decide +kernel
private theorem row_246 : testChunk 246 expected[246]! = true := by decide +kernel
private theorem row_247 : testChunk 247 expected[247]! = true := by decide +kernel
private theorem row_248 : testChunk 248 expected[248]! = true := by decide +kernel
private theorem row_249 : testChunk 249 expected[249]! = true := by decide +kernel

theorem checked_200 : testBlock 200 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_200
  · exact row_201
  · exact row_202
  · exact row_203
  · exact row_204
  · exact row_205
  · exact row_206
  · exact row_207
  · exact row_208
  · exact row_209

theorem checked_210 : testBlock 210 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_210
  · exact row_211
  · exact row_212
  · exact row_213
  · exact row_214
  · exact row_215
  · exact row_216
  · exact row_217
  · exact row_218
  · exact row_219

theorem checked_220 : testBlock 220 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_220
  · exact row_221
  · exact row_222
  · exact row_223
  · exact row_224
  · exact row_225
  · exact row_226
  · exact row_227
  · exact row_228
  · exact row_229

theorem checked_230 : testBlock 230 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_230
  · exact row_231
  · exact row_232
  · exact row_233
  · exact row_234
  · exact row_235
  · exact row_236
  · exact row_237
  · exact row_238
  · exact row_239

theorem checked_240 : testBlock 240 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_240
  · exact row_241
  · exact row_242
  · exact row_243
  · exact row_244
  · exact row_245
  · exact row_246
  · exact row_247
  · exact row_248
  · exact row_249

end CollatzConjecture.RegistryTiedCensusCertificate
