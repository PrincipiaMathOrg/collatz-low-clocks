import Collatz.Community.Ledger.RegistryTiedCensusCore

namespace CollatzConjecture.RegistryTiedCensusCertificate
open RegistryTiedCensusCore
set_option cbv.warning false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

private theorem row_250 : testChunk 250 expected[250]! = true := by decide +kernel
private theorem row_251 : testChunk 251 expected[251]! = true := by decide +kernel
private theorem row_252 : testChunk 252 expected[252]! = true := by decide +kernel
private theorem row_253 : testChunk 253 expected[253]! = true := by decide +kernel
private theorem row_254 : testChunk 254 expected[254]! = true := by decide +kernel
private theorem row_255 : testChunk 255 expected[255]! = true := by decide +kernel
private theorem row_256 : testChunk 256 expected[256]! = true := by decide +kernel
private theorem row_257 : testChunk 257 expected[257]! = true := by decide +kernel
private theorem row_258 : testChunk 258 expected[258]! = true := by decide +kernel
private theorem row_259 : testChunk 259 expected[259]! = true := by decide +kernel
private theorem row_260 : testChunk 260 expected[260]! = true := by decide +kernel
private theorem row_261 : testChunk 261 expected[261]! = true := by decide +kernel
private theorem row_262 : testChunk 262 expected[262]! = true := by decide +kernel
private theorem row_263 : testChunk 263 expected[263]! = true := by decide +kernel
private theorem row_264 : testChunk 264 expected[264]! = true := by decide +kernel
private theorem row_265 : testChunk 265 expected[265]! = true := by decide +kernel
private theorem row_266 : testChunk 266 expected[266]! = true := by decide +kernel
private theorem row_267 : testChunk 267 expected[267]! = true := by decide +kernel
private theorem row_268 : testChunk 268 expected[268]! = true := by decide +kernel
private theorem row_269 : testChunk 269 expected[269]! = true := by decide +kernel
private theorem row_270 : testChunk 270 expected[270]! = true := by decide +kernel
private theorem row_271 : testChunk 271 expected[271]! = true := by decide +kernel
private theorem row_272 : testChunk 272 expected[272]! = true := by decide +kernel
private theorem row_273 : testChunk 273 expected[273]! = true := by decide +kernel
private theorem row_274 : testChunk 274 expected[274]! = true := by decide +kernel
private theorem row_275 : testChunk 275 expected[275]! = true := by decide +kernel
private theorem row_276 : testChunk 276 expected[276]! = true := by decide +kernel
private theorem row_277 : testChunk 277 expected[277]! = true := by decide +kernel
private theorem row_278 : testChunk 278 expected[278]! = true := by decide +kernel
private theorem row_279 : testChunk 279 expected[279]! = true := by decide +kernel
private theorem row_280 : testChunk 280 expected[280]! = true := by decide +kernel
private theorem row_281 : testChunk 281 expected[281]! = true := by decide +kernel
private theorem row_282 : testChunk 282 expected[282]! = true := by decide +kernel
private theorem row_283 : testChunk 283 expected[283]! = true := by decide +kernel
private theorem row_284 : testChunk 284 expected[284]! = true := by decide +kernel
private theorem row_285 : testChunk 285 expected[285]! = true := by decide +kernel
private theorem row_286 : testChunk 286 expected[286]! = true := by decide +kernel
private theorem row_287 : testChunk 287 expected[287]! = true := by decide +kernel
private theorem row_288 : testChunk 288 expected[288]! = true := by decide +kernel
private theorem row_289 : testChunk 289 expected[289]! = true := by decide +kernel
private theorem row_290 : testChunk 290 expected[290]! = true := by decide +kernel
private theorem row_291 : testChunk 291 expected[291]! = true := by decide +kernel
private theorem row_292 : testChunk 292 expected[292]! = true := by decide +kernel
private theorem row_293 : testChunk 293 expected[293]! = true := by decide +kernel
private theorem row_294 : testChunk 294 expected[294]! = true := by decide +kernel

theorem checked_250 : testBlock 250 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_250
  · exact row_251
  · exact row_252
  · exact row_253
  · exact row_254
  · exact row_255
  · exact row_256
  · exact row_257
  · exact row_258
  · exact row_259

theorem checked_260 : testBlock 260 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_260
  · exact row_261
  · exact row_262
  · exact row_263
  · exact row_264
  · exact row_265
  · exact row_266
  · exact row_267
  · exact row_268
  · exact row_269

theorem checked_270 : testBlock 270 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_270
  · exact row_271
  · exact row_272
  · exact row_273
  · exact row_274
  · exact row_275
  · exact row_276
  · exact row_277
  · exact row_278
  · exact row_279

theorem checked_280 : testBlock 280 10=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_280
  · exact row_281
  · exact row_282
  · exact row_283
  · exact row_284
  · exact row_285
  · exact row_286
  · exact row_287
  · exact row_288
  · exact row_289

theorem checked_290 : testBlock 290 5=true := by
  apply block_from_chunks
  intro j hj
  interval_cases j
  · exact row_290
  · exact row_291
  · exact row_292
  · exact row_293
  · exact row_294

end CollatzConjecture.RegistryTiedCensusCertificate
