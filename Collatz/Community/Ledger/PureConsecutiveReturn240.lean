import Collatz.Community.Ledger.PureWideAffineEval

namespace CollatzConjecture.PureConsecutiveReturn240
open PureConsecutiveReturn

set_option exponentiation.threshold 220000
set_option maxRecDepth 190000
set_option maxHeartbeats 24000000

private theorem row240 : strongShort 240 ∧ PureExitCertificates.Certified 240 :=
  PureWideAffineEval.grade240
private theorem row241 : strongShort 241 ∧ PureExitCertificates.Certified 241 :=
  PureWideAffineEval.certify 241 77 6285 368 (by decide +kernel)
private theorem row242 : strongShort 242 ∧ PureExitCertificates.Certified 242 :=
  PureWideAffineEval.certify 242 89 6271 416 (by decide +kernel)
private theorem row243 : strongShort 243 ∧ PureExitCertificates.Certified 243 :=
  PureWideAffineEval.certify 243 123 6236 441 (by decide +kernel)
private theorem row244 : strongShort 244 ∧ PureExitCertificates.Certified 244 :=
  PureWideAffineEval.certify 244 106 6195 382 (by decide +kernel)
private theorem row245 : strongShort 245 ∧ PureExitCertificates.Certified 245 :=
  PureWideAffineEval.certify 245 93 6152 380 (by decide +kernel)
private theorem row246 : strongShort 246 ∧ PureExitCertificates.Certified 246 :=
  PureWideAffineEval.certify 246 87 6121 344 (by decide +kernel)
private theorem row247 : strongShort 247 ∧ PureExitCertificates.Certified 247 :=
  PureWideAffineEval.certify 247 83 6231 361 (by decide +kernel)
private theorem row248 : strongShort 248 ∧ PureExitCertificates.Certified 248 :=
  PureWideAffineEval.certify 248 78 6461 361 (by decide +kernel)
private theorem row249 : strongShort 249 ∧ PureExitCertificates.Certified 249 :=
  PureWideAffineEval.certify 249 72 6433 376 (by decide +kernel)
private theorem row250 : strongShort 250 ∧ PureExitCertificates.Certified 250 :=
  PureWideAffineEval.certify 250 77 6401 433 (by decide +kernel)
private theorem row251 : strongShort 251 ∧ PureExitCertificates.Certified 251 :=
  PureWideAffineEval.certify 251 101 6591 406 (by decide +kernel)
private theorem row252 : strongShort 252 ∧ PureExitCertificates.Certified 252 :=
  PureWideAffineEval.certify 252 102 6564 391 (by decide +kernel)
private theorem row253 : strongShort 253 ∧ PureExitCertificates.Certified 253 :=
  PureWideAffineEval.certify 253 69 6699 348 (by decide +kernel)
private theorem row254 : strongShort 254 ∧ PureExitCertificates.Certified 254 :=
  PureWideAffineEval.certify 254 80 6470 385 (by decide +kernel)
private theorem row255 : strongShort 255 ∧ PureExitCertificates.Certified 255 :=
  PureWideAffineEval.certify 255 73 6623 408 (by decide +kernel)
private theorem row256 : strongShort 256 ∧ PureExitCertificates.Certified 256 :=
  PureWideAffineEval.certify 256 85 6582 390 (by decide +kernel)
private theorem row257 : strongShort 257 ∧ PureExitCertificates.Certified 257 :=
  PureWideAffineEval.certify 257 85 6552 365 (by decide +kernel)
private theorem row258 : strongShort 258 ∧ PureExitCertificates.Certified 258 :=
  PureWideAffineEval.certify 258 84 6516 352 (by decide +kernel)
private theorem row259 : strongShort 259 ∧ PureExitCertificates.Certified 259 :=
  PureWideAffineEval.certify 259 100 6484 444 (by decide +kernel)
private theorem row260 : strongShort 260 ∧ PureExitCertificates.Certified 260 :=
  PureWideAffineEval.certify 260 119 6771 415 (by decide +kernel)
private theorem row261 : strongShort 261 ∧ PureExitCertificates.Certified 261 :=
  PureWideAffineEval.certify 261 86 6720 446 (by decide +kernel)
private theorem row262 : strongShort 262 ∧ PureExitCertificates.Certified 262 :=
  PureWideAffineEval.certify 262 95 6674 420 (by decide +kernel)
private theorem row263 : strongShort 263 ∧ PureExitCertificates.Certified 263 :=
  PureWideAffineEval.certify 263 83 6628 379 (by decide +kernel)
private theorem row264 : strongShort 264 ∧ PureExitCertificates.Certified 264 :=
  PureWideAffineEval.certify 264 94 6697 389 (by decide +kernel)
private theorem row265 : strongShort 265 ∧ PureExitCertificates.Certified 265 :=
  PureWideAffineEval.certify 265 133 6649 454 (by decide +kernel)
private theorem row266 : strongShort 266 ∧ PureExitCertificates.Certified 266 :=
  PureWideAffineEval.certify 266 104 6741 388 (by decide +kernel)
private theorem row267 : strongShort 267 ∧ PureExitCertificates.Certified 267 :=
  PureWideAffineEval.certify 267 95 6702 374 (by decide +kernel)
private theorem row268 : strongShort 268 ∧ PureExitCertificates.Certified 268 :=
  PureWideAffineEval.certify 268 82 6865 411 (by decide +kernel)
private theorem row269 : strongShort 269 ∧ PureExitCertificates.Certified 269 :=
  PureWideAffineEval.certify 269 96 6612 406 (by decide +kernel)
private theorem row270 : strongShort 270 ∧ PureExitCertificates.Certified 270 :=
  PureWideAffineEval.certify 270 99 7036 373 (by decide +kernel)
private theorem row271 : strongShort 271 ∧ PureExitCertificates.Certified 271 :=
  PureWideAffineEval.certify 271 82 6998 381 (by decide +kernel)
private theorem row272 : strongShort 272 ∧ PureExitCertificates.Certified 272 :=
  PureWideAffineEval.certify 272 102 6951 384 (by decide +kernel)
private theorem row273 : strongShort 273 ∧ PureExitCertificates.Certified 273 :=
  PureWideAffineEval.certify 273 110 6918 384 (by decide +kernel)
private theorem row274 : strongShort 274 ∧ PureExitCertificates.Certified 274 :=
  PureWideAffineEval.certify 274 103 6867 451 (by decide +kernel)
private theorem row275 : strongShort 275 ∧ PureExitCertificates.Certified 275 :=
  PureWideAffineEval.certify 275 101 7001 380 (by decide +kernel)
private theorem row276 : strongShort 276 ∧ PureExitCertificates.Certified 276 :=
  PureWideAffineEval.certify 276 126 6969 397 (by decide +kernel)
private theorem row277 : strongShort 277 ∧ PureExitCertificates.Certified 277 :=
  PureWideAffineEval.certify 277 86 7237 363 (by decide +kernel)
private theorem row278 : strongShort 278 ∧ PureExitCertificates.Certified 278 :=
  PureWideAffineEval.certify 278 99 7195 406 (by decide +kernel)
private theorem row279 : strongShort 279 ∧ PureExitCertificates.Certified 279 :=
  PureWideAffineEval.certify 279 116 7146 406 (by decide +kernel)
private theorem row280 : strongShort 280 ∧ PureExitCertificates.Certified 280 :=
  PureWideAffineEval.certify 280 87 7258 376 (by decide +kernel)
private theorem row281 : strongShort 281 ∧ PureExitCertificates.Certified 281 :=
  PureWideAffineEval.certify 281 124 7207 449 (by decide +kernel)
private theorem row282 : strongShort 282 ∧ PureExitCertificates.Certified 282 :=
  PureWideAffineEval.certify 282 82 7175 394 (by decide +kernel)
private theorem row283 : strongShort 283 ∧ PureExitCertificates.Certified 283 :=
  PureWideAffineEval.certify 283 96 7141 413 (by decide +kernel)
private theorem row284 : strongShort 284 ∧ PureExitCertificates.Certified 284 :=
  PureWideAffineEval.certify 284 106 7284 422 (by decide +kernel)
private theorem row285 : strongShort 285 ∧ PureExitCertificates.Certified 285 :=
  PureWideAffineEval.certify 285 86 7236 371 (by decide +kernel)
private theorem row286 : strongShort 286 ∧ PureExitCertificates.Certified 286 :=
  PureWideAffineEval.certify 286 113 7184 474 (by decide +kernel)
private theorem row287 : strongShort 287 ∧ PureExitCertificates.Certified 287 :=
  PureWideAffineEval.certify 287 128 7200 399 (by decide +kernel)

private theorem group240 (i : Fin 48) :
    strongShort (240+i.val) ∧ PureExitCertificates.Certified (240+i.val) := by
  fin_cases i
  · exact row240
  · exact row241
  · exact row242
  · exact row243
  · exact row244
  · exact row245
  · exact row246
  · exact row247
  · exact row248
  · exact row249
  · exact row250
  · exact row251
  · exact row252
  · exact row253
  · exact row254
  · exact row255
  · exact row256
  · exact row257
  · exact row258
  · exact row259
  · exact row260
  · exact row261
  · exact row262
  · exact row263
  · exact row264
  · exact row265
  · exact row266
  · exact row267
  · exact row268
  · exact row269
  · exact row270
  · exact row271
  · exact row272
  · exact row273
  · exact row274
  · exact row275
  · exact row276
  · exact row277
  · exact row278
  · exact row279
  · exact row280
  · exact row281
  · exact row282
  · exact row283
  · exact row284
  · exact row285
  · exact row286
  · exact row287

theorem certificates (t : ℕ) (lo : 240≤t) (hi : t<288) :
    strongShort t ∧ PureExitCertificates.Certified t := by
  have hc:=group240 ⟨t-240,by omega⟩
  change strongShort (240+(t-240)) ∧ PureExitCertificates.Certified (240+(t-240)) at hc
  rwa [Nat.add_sub_of_le lo] at hc

#print axioms certificates
end CollatzConjecture.PureConsecutiveReturn240
