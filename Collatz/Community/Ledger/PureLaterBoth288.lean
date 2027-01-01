import Collatz.Community.Ledger.PureLaterReceiptResidual

namespace CollatzConjecture.PureLaterBoth288
open MixedLateSquare TriplingNineStackedThree PureLaterRankTransfer

set_option exponentiation.threshold 45000
set_option maxRecDepth 120000
set_option maxHeartbeats 22000000

def Paid (t : ℕ) : Prop :=
  PaidExit t (PureSuccessorLower5120.lowerExit t) ∧ PaidExit t (PureExitSandwich.U (grade t))

private theorem certify (t l u : ℕ)
    (lower : check t l (PureSuccessorLower5120.lowerExit t)=true)
    (upper : check t u (PureExitSandwich.U (grade t))=true) : Paid t :=
  ⟨of_check t l _ lower, of_check t u _ upper⟩

private theorem row288 : Paid 288 := certify 288 7160 372 (by decide +kernel) (by decide +kernel)
private theorem row289 : Paid 289 := certify 289 7121 397 (by decide +kernel) (by decide +kernel)
private theorem row290 : Paid 290 := certify 290 7353 367 (by decide +kernel) (by decide +kernel)
private theorem row291 : Paid 291 := certify 291 7316 430 (by decide +kernel) (by decide +kernel)
private theorem row292 : Paid 292 := certify 292 7287 438 (by decide +kernel) (by decide +kernel)
private theorem row293 : Paid 293 := certify 293 7251 404 (by decide +kernel) (by decide +kernel)
private theorem row294 : Paid 294 := certify 294 7293 408 (by decide +kernel) (by decide +kernel)
private theorem row295 : Paid 295 := certify 295 7261 417 (by decide +kernel) (by decide +kernel)
private theorem row296 : Paid 296 := certify 296 7228 471 (by decide +kernel) (by decide +kernel)
private theorem row297 : Paid 297 := certify 297 7596 369 (by decide +kernel) (by decide +kernel)
private theorem row298 : Paid 298 := certify 298 7395 384 (by decide +kernel) (by decide +kernel)
private theorem row299 : Paid 299 := certify 299 7518 415 (by decide +kernel) (by decide +kernel)
private theorem row300 : Paid 300 := certify 300 7485 403 (by decide +kernel) (by decide +kernel)
private theorem row301 : Paid 301 := certify 301 7446 400 (by decide +kernel) (by decide +kernel)
private theorem row302 : Paid 302 := certify 302 7678 369 (by decide +kernel) (by decide +kernel)
private theorem row303 : Paid 303 := certify 303 7630 420 (by decide +kernel) (by decide +kernel)
private theorem row304 : Paid 304 := certify 304 7598 378 (by decide +kernel) (by decide +kernel)
private theorem row305 : Paid 305 := certify 305 7779 402 (by decide +kernel) (by decide +kernel)
private theorem row306 : Paid 306 := certify 306 7795 427 (by decide +kernel) (by decide +kernel)
private theorem row307 : Paid 307 := certify 307 7754 445 (by decide +kernel) (by decide +kernel)
private theorem row308 : Paid 308 := certify 308 7727 372 (by decide +kernel) (by decide +kernel)
private theorem row309 : Paid 309 := certify 309 7690 390 (by decide +kernel) (by decide +kernel)
private theorem row310 : Paid 310 := certify 310 7739 406 (by decide +kernel) (by decide +kernel)
private theorem row311 : Paid 311 := certify 311 7701 409 (by decide +kernel) (by decide +kernel)
private theorem row312 : Paid 312 := certify 312 7671 379 (by decide +kernel) (by decide +kernel)
private theorem row313 : Paid 313 := certify 313 7640 436 (by decide +kernel) (by decide +kernel)
private theorem row314 : Paid 314 := certify 314 7603 448 (by decide +kernel) (by decide +kernel)
private theorem row315 : Paid 315 := certify 315 8015 462 (by decide +kernel) (by decide +kernel)
private theorem row316 : Paid 316 := certify 316 7969 434 (by decide +kernel) (by decide +kernel)
private theorem row317 : Paid 317 := certify 317 7926 520 (by decide +kernel) (by decide +kernel)
private theorem row318 : Paid 318 := certify 318 8016 478 (by decide +kernel) (by decide +kernel)
private theorem row319 : Paid 319 := certify 319 7985 434 (by decide +kernel) (by decide +kernel)
private theorem row320 : Paid 320 := certify 320 7952 440 (by decide +kernel) (by decide +kernel)
private theorem row321 : Paid 321 := certify 321 7918 450 (by decide +kernel) (by decide +kernel)
private theorem row322 : Paid 322 := certify 322 8179 366 (by decide +kernel) (by decide +kernel)
private theorem row323 : Paid 323 := certify 323 8142 398 (by decide +kernel) (by decide +kernel)
private theorem row324 : Paid 324 := certify 324 8105 383 (by decide +kernel) (by decide +kernel)
private theorem row325 : Paid 325 := certify 325 8070 419 (by decide +kernel) (by decide +kernel)
private theorem row326 : Paid 326 := certify 326 8103 410 (by decide +kernel) (by decide +kernel)
private theorem row327 : Paid 327 := certify 327 8147 461 (by decide +kernel) (by decide +kernel)
private theorem row328 : Paid 328 := certify 328 8115 440 (by decide +kernel) (by decide +kernel)
private theorem row329 : Paid 329 := certify 329 8077 417 (by decide +kernel) (by decide +kernel)
private theorem row330 : Paid 330 := certify 330 8253 439 (by decide +kernel) (by decide +kernel)
private theorem row331 : Paid 331 := certify 331 8214 399 (by decide +kernel) (by decide +kernel)
private theorem row332 : Paid 332 := certify 332 8175 411 (by decide +kernel) (by decide +kernel)
private theorem row333 : Paid 333 := certify 333 8335 415 (by decide +kernel) (by decide +kernel)
private theorem row334 : Paid 334 := certify 334 8369 421 (by decide +kernel) (by decide +kernel)
private theorem row335 : Paid 335 := certify 335 8335 432 (by decide +kernel) (by decide +kernel)
private theorem row336 : Paid 336 := certify 336 8532 438 (by decide +kernel) (by decide +kernel)
private theorem row337 : Paid 337 := certify 337 8494 388 (by decide +kernel) (by decide +kernel)
private theorem row338 : Paid 338 := certify 338 8455 367 (by decide +kernel) (by decide +kernel)
private theorem row339 : Paid 339 := certify 339 8567 437 (by decide +kernel) (by decide +kernel)
private theorem row340 : Paid 340 := certify 340 8500 389 (by decide +kernel) (by decide +kernel)
private theorem row341 : Paid 341 := certify 341 8463 348 (by decide +kernel) (by decide +kernel)
private theorem row342 : Paid 342 := certify 342 8574 386 (by decide +kernel) (by decide +kernel)
private theorem row343 : Paid 343 := certify 343 8532 420 (by decide +kernel) (by decide +kernel)
private theorem row344 : Paid 344 := certify 344 8639 416 (by decide +kernel) (by decide +kernel)
private theorem row345 : Paid 345 := certify 345 8611 466 (by decide +kernel) (by decide +kernel)
private theorem row346 : Paid 346 := certify 346 8724 421 (by decide +kernel) (by decide +kernel)
private theorem row347 : Paid 347 := certify 347 8686 462 (by decide +kernel) (by decide +kernel)
private theorem row348 : Paid 348 := certify 348 8868 418 (by decide +kernel) (by decide +kernel)
private theorem row349 : Paid 349 := certify 349 8829 425 (by decide +kernel) (by decide +kernel)
private theorem row350 : Paid 350 := certify 350 8800 466 (by decide +kernel) (by decide +kernel)
private theorem row351 : Paid 351 := certify 351 8765 419 (by decide +kernel) (by decide +kernel)

private theorem rows (i : Fin 64) : Paid (288+i.val) := by
  fin_cases i
  · exact row288
  · exact row289
  · exact row290
  · exact row291
  · exact row292
  · exact row293
  · exact row294
  · exact row295
  · exact row296
  · exact row297
  · exact row298
  · exact row299
  · exact row300
  · exact row301
  · exact row302
  · exact row303
  · exact row304
  · exact row305
  · exact row306
  · exact row307
  · exact row308
  · exact row309
  · exact row310
  · exact row311
  · exact row312
  · exact row313
  · exact row314
  · exact row315
  · exact row316
  · exact row317
  · exact row318
  · exact row319
  · exact row320
  · exact row321
  · exact row322
  · exact row323
  · exact row324
  · exact row325
  · exact row326
  · exact row327
  · exact row328
  · exact row329
  · exact row330
  · exact row331
  · exact row332
  · exact row333
  · exact row334
  · exact row335
  · exact row336
  · exact row337
  · exact row338
  · exact row339
  · exact row340
  · exact row341
  · exact row342
  · exact row343
  · exact row344
  · exact row345
  · exact row346
  · exact row347
  · exact row348
  · exact row349
  · exact row350
  · exact row351

theorem certificates (t : ℕ) (lo : 288 ≤ t) (hi : t < 352) : Paid t := by
  have h := rows ⟨t-288, by omega⟩
  change Paid (288+(t-288)) at h
  rwa [Nat.add_sub_of_le lo] at h

theorem earlyComparison (t : ℕ) (hi : t < 352) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) := by
  by_cases h : t < 288
  · exact PureLaterReceiptResidual.earlyComparison t h inv
  obtain ⟨lower, upper⟩ := certificates t (by omega) hi
  exact bothRanks lower upper inv

#print axioms certificates
#print axioms earlyComparison
end CollatzConjecture.PureLaterBoth288
