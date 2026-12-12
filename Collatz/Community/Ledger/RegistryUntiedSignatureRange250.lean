import Collatz.Community.Ledger.RegistryUntiedSignatureKernel

namespace CollatzConjecture.RegistryUntiedSignatureCertificate
open RegistryUntiedSignatureKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

private theorem row_250 : test 250=true := by decide +kernel
private theorem row_251 : test 251=true := by decide +kernel
private theorem row_252 : test 252=true := by decide +kernel
private theorem row_253 : test 253=true := by decide +kernel
private theorem row_254 : test 254=true := by decide +kernel
private theorem row_255 : test 255=true := by decide +kernel
private theorem row_256 : test 256=true := by decide +kernel
private theorem row_257 : test 257=true := by decide +kernel
private theorem row_258 : test 258=true := by decide +kernel
private theorem row_259 : test 259=true := by decide +kernel
private theorem row_260 : test 260=true := by decide +kernel
private theorem row_261 : test 261=true := by decide +kernel
private theorem row_262 : test 262=true := by decide +kernel
private theorem row_263 : test 263=true := by decide +kernel
private theorem row_264 : test 264=true := by decide +kernel
private theorem row_265 : test 265=true := by decide +kernel
private theorem row_266 : test 266=true := by decide +kernel
private theorem row_267 : test 267=true := by decide +kernel
private theorem row_268 : test 268=true := by decide +kernel
private theorem row_269 : test 269=true := by decide +kernel
private theorem row_270 : test 270=true := by decide +kernel
private theorem row_271 : test 271=true := by decide +kernel
private theorem row_272 : test 272=true := by decide +kernel
private theorem row_273 : test 273=true := by decide +kernel
private theorem row_274 : test 274=true := by decide +kernel
private theorem row_275 : test 275=true := by decide +kernel
private theorem row_276 : test 276=true := by decide +kernel
private theorem row_277 : test 277=true := by decide +kernel
private theorem row_278 : test 278=true := by decide +kernel
private theorem row_279 : test 279=true := by decide +kernel
private theorem row_280 : test 280=true := by decide +kernel
private theorem row_281 : test 281=true := by decide +kernel
private theorem row_282 : test 282=true := by decide +kernel
private theorem row_283 : test 283=true := by decide +kernel
private theorem row_284 : test 284=true := by decide +kernel
private theorem row_285 : test 285=true := by decide +kernel
private theorem row_286 : test 286=true := by decide +kernel
private theorem row_287 : test 287=true := by decide +kernel
private theorem row_288 : test 288=true := by decide +kernel
private theorem row_289 : test 289=true := by decide +kernel
private theorem row_290 : test 290=true := by decide +kernel
private theorem row_291 : test 291=true := by decide +kernel
private theorem row_292 : test 292=true := by decide +kernel
private theorem row_293 : test 293=true := by decide +kernel
private theorem row_294 : test 294=true := by decide +kernel

theorem range_250 (i : ℕ) (lo : 250 ≤ i) (hi : i < 295) : test i=true := by
  interval_cases i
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
  · exact row_290
  · exact row_291
  · exact row_292
  · exact row_293
  · exact row_294

end CollatzConjecture.RegistryUntiedSignatureCertificate
