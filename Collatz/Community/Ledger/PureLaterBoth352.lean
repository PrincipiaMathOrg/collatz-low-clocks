import Collatz.Community.Ledger.PureLaterBoth288

namespace CollatzConjecture.PureLaterBoth352
open MixedLateSquare TriplingNineStackedThree PureLaterRankTransfer

set_option exponentiation.threshold 45000
set_option maxRecDepth 160000
set_option maxHeartbeats 22000000

def Paid (t : ℕ) : Prop :=
  PaidExit t (PureSuccessorLower5120.lowerExit t) ∧ PaidExit t (PureExitSandwich.U (grade t))

private theorem certify (t l u : ℕ)
    (lower : check t l (PureSuccessorLower5120.lowerExit t)=true)
    (upper : check t u (PureExitSandwich.U (grade t))=true) : Paid t :=
  ⟨of_check t l _ lower, of_check t u _ upper⟩

private theorem row352 : Paid 352 := certify 352 8730 407 (by decide +kernel) (by decide +kernel)
private theorem row353 : Paid 353 := certify 353 8992 406 (by decide +kernel) (by decide +kernel)
private theorem row354 : Paid 354 := certify 354 8946 463 (by decide +kernel) (by decide +kernel)
private theorem row355 : Paid 355 := certify 355 8910 429 (by decide +kernel) (by decide +kernel)
private theorem row356 : Paid 356 := certify 356 8881 407 (by decide +kernel) (by decide +kernel)
private theorem row357 : Paid 357 := certify 357 9304 424 (by decide +kernel) (by decide +kernel)
private theorem row358 : Paid 358 := certify 358 9257 409 (by decide +kernel) (by decide +kernel)
private theorem row359 : Paid 359 := certify 359 9196 419 (by decide +kernel) (by decide +kernel)
private theorem row360 : Paid 360 := certify 360 9148 443 (by decide +kernel) (by decide +kernel)
private theorem row361 : Paid 361 := certify 361 8877 475 (by decide +kernel) (by decide +kernel)
private theorem row362 : Paid 362 := certify 362 9060 470 (by decide +kernel) (by decide +kernel)
private theorem row363 : Paid 363 := certify 363 9018 460 (by decide +kernel) (by decide +kernel)
private theorem row364 : Paid 364 := certify 364 9145 417 (by decide +kernel) (by decide +kernel)
private theorem row365 : Paid 365 := certify 365 9096 457 (by decide +kernel) (by decide +kernel)
private theorem row366 : Paid 366 := certify 366 9062 413 (by decide +kernel) (by decide +kernel)
private theorem row367 : Paid 367 := certify 367 9013 417 (by decide +kernel) (by decide +kernel)
private theorem row368 : Paid 368 := certify 368 8972 464 (by decide +kernel) (by decide +kernel)
private theorem row369 : Paid 369 := certify 369 9199 416 (by decide +kernel) (by decide +kernel)
private theorem row370 : Paid 370 := certify 370 9445 475 (by decide +kernel) (by decide +kernel)
private theorem row371 : Paid 371 := certify 371 9131 425 (by decide +kernel) (by decide +kernel)
private theorem row372 : Paid 372 := certify 372 9291 458 (by decide +kernel) (by decide +kernel)
private theorem row373 : Paid 373 := certify 373 9319 432 (by decide +kernel) (by decide +kernel)
private theorem row374 : Paid 374 := certify 374 9289 441 (by decide +kernel) (by decide +kernel)
private theorem row375 : Paid 375 := certify 375 9254 443 (by decide +kernel) (by decide +kernel)
private theorem row376 : Paid 376 := certify 376 9529 403 (by decide +kernel) (by decide +kernel)
private theorem row377 : Paid 377 := certify 377 9491 430 (by decide +kernel) (by decide +kernel)
private theorem row378 : Paid 378 := certify 378 9396 425 (by decide +kernel) (by decide +kernel)
private theorem row379 : Paid 379 := certify 379 9349 419 (by decide +kernel) (by decide +kernel)
private theorem row380 : Paid 380 := certify 380 9564 404 (by decide +kernel) (by decide +kernel)
private theorem row381 : Paid 381 := certify 381 9508 420 (by decide +kernel) (by decide +kernel)
private theorem row382 : Paid 382 := certify 382 9448 404 (by decide +kernel) (by decide +kernel)
private theorem row383 : Paid 383 := certify 383 9420 499 (by decide +kernel) (by decide +kernel)
private theorem row384 : Paid 384 := certify 384 9393 490 (by decide +kernel) (by decide +kernel)
private theorem row385 : Paid 385 := certify 385 9581 448 (by decide +kernel) (by decide +kernel)
private theorem row386 : Paid 386 := certify 386 9313 434 (by decide +kernel) (by decide +kernel)
private theorem row387 : Paid 387 := certify 387 9504 420 (by decide +kernel) (by decide +kernel)
private theorem row388 : Paid 388 := certify 388 9435 384 (by decide +kernel) (by decide +kernel)
private theorem row389 : Paid 389 := certify 389 9409 457 (by decide +kernel) (by decide +kernel)
private theorem row390 : Paid 390 := certify 390 9571 423 (by decide +kernel) (by decide +kernel)
private theorem row391 : Paid 391 := certify 391 9629 437 (by decide +kernel) (by decide +kernel)
private theorem row392 : Paid 392 := certify 392 9594 450 (by decide +kernel) (by decide +kernel)
private theorem row393 : Paid 393 := certify 393 9568 492 (by decide +kernel) (by decide +kernel)
private theorem row394 : Paid 394 := certify 394 9866 441 (by decide +kernel) (by decide +kernel)
private theorem row395 : Paid 395 := certify 395 9982 436 (by decide +kernel) (by decide +kernel)
private theorem row396 : Paid 396 := certify 396 9944 447 (by decide +kernel) (by decide +kernel)
private theorem row397 : Paid 397 := certify 397 9891 460 (by decide +kernel) (by decide +kernel)
private theorem row398 : Paid 398 := certify 398 9991 429 (by decide +kernel) (by decide +kernel)
private theorem row399 : Paid 399 := certify 399 9967 486 (by decide +kernel) (by decide +kernel)
private theorem row400 : Paid 400 := certify 400 9919 447 (by decide +kernel) (by decide +kernel)
private theorem row401 : Paid 401 := certify 401 9893 464 (by decide +kernel) (by decide +kernel)
private theorem row402 : Paid 402 := certify 402 9860 427 (by decide +kernel) (by decide +kernel)
private theorem row403 : Paid 403 := certify 403 9804 421 (by decide +kernel) (by decide +kernel)
private theorem row404 : Paid 404 := certify 404 9936 426 (by decide +kernel) (by decide +kernel)
private theorem row405 : Paid 405 := certify 405 9997 486 (by decide +kernel) (by decide +kernel)
private theorem row406 : Paid 406 := certify 406 9962 479 (by decide +kernel) (by decide +kernel)
private theorem row407 : Paid 407 := certify 407 10047 447 (by decide +kernel) (by decide +kernel)
private theorem row408 : Paid 408 := certify 408 10007 438 (by decide +kernel) (by decide +kernel)
private theorem row409 : Paid 409 := certify 409 9971 466 (by decide +kernel) (by decide +kernel)
private theorem row410 : Paid 410 := certify 410 9935 444 (by decide +kernel) (by decide +kernel)
private theorem row411 : Paid 411 := certify 411 10170 451 (by decide +kernel) (by decide +kernel)
private theorem row412 : Paid 412 := certify 412 10130 448 (by decide +kernel) (by decide +kernel)
private theorem row413 : Paid 413 := certify 413 10090 415 (by decide +kernel) (by decide +kernel)
private theorem row414 : Paid 414 := certify 414 10063 459 (by decide +kernel) (by decide +kernel)
private theorem row415 : Paid 415 := certify 415 10058 482 (by decide +kernel) (by decide +kernel)
private theorem row416 : Paid 416 := certify 416 10008 474 (by decide +kernel) (by decide +kernel)
private theorem row417 : Paid 417 := certify 417 9979 522 (by decide +kernel) (by decide +kernel)
private theorem row418 : Paid 418 := certify 418 9932 472 (by decide +kernel) (by decide +kernel)
private theorem row419 : Paid 419 := certify 419 10332 434 (by decide +kernel) (by decide +kernel)
private theorem row420 : Paid 420 := certify 420 10288 451 (by decide +kernel) (by decide +kernel)
private theorem row421 : Paid 421 := certify 421 10487 491 (by decide +kernel) (by decide +kernel)
private theorem row422 : Paid 422 := certify 422 10431 436 (by decide +kernel) (by decide +kernel)
private theorem row423 : Paid 423 := certify 423 10570 436 (by decide +kernel) (by decide +kernel)
private theorem row424 : Paid 424 := certify 424 10678 469 (by decide +kernel) (by decide +kernel)
private theorem row425 : Paid 425 := certify 425 10627 429 (by decide +kernel) (by decide +kernel)
private theorem row426 : Paid 426 := certify 426 10591 431 (by decide +kernel) (by decide +kernel)
private theorem row427 : Paid 427 := certify 427 10782 405 (by decide +kernel) (by decide +kernel)
private theorem row428 : Paid 428 := certify 428 10746 391 (by decide +kernel) (by decide +kernel)
private theorem row429 : Paid 429 := certify 429 10701 471 (by decide +kernel) (by decide +kernel)
private theorem row430 : Paid 430 := certify 430 10653 436 (by decide +kernel) (by decide +kernel)
private theorem row431 : Paid 431 := certify 431 10618 458 (by decide +kernel) (by decide +kernel)
private theorem row432 : Paid 432 := certify 432 10563 407 (by decide +kernel) (by decide +kernel)
private theorem row433 : Paid 433 := certify 433 10532 417 (by decide +kernel) (by decide +kernel)
private theorem row434 : Paid 434 := certify 434 10494 430 (by decide +kernel) (by decide +kernel)
private theorem row435 : Paid 435 := certify 435 10463 511 (by decide +kernel) (by decide +kernel)
private theorem row436 : Paid 436 := certify 436 10623 477 (by decide +kernel) (by decide +kernel)
private theorem row437 : Paid 437 := certify 437 10582 437 (by decide +kernel) (by decide +kernel)
private theorem row438 : Paid 438 := certify 438 11004 475 (by decide +kernel) (by decide +kernel)
private theorem row439 : Paid 439 := certify 439 10965 457 (by decide +kernel) (by decide +kernel)
private theorem row440 : Paid 440 := certify 440 10927 421 (by decide +kernel) (by decide +kernel)
private theorem row441 : Paid 441 := certify 441 10884 467 (by decide +kernel) (by decide +kernel)
private theorem row442 : Paid 442 := certify 442 10726 451 (by decide +kernel) (by decide +kernel)
private theorem row443 : Paid 443 := certify 443 10692 537 (by decide +kernel) (by decide +kernel)
private theorem row444 : Paid 444 := certify 444 10653 492 (by decide +kernel) (by decide +kernel)
private theorem row445 : Paid 445 := certify 445 10602 455 (by decide +kernel) (by decide +kernel)
private theorem row446 : Paid 446 := certify 446 10924 506 (by decide +kernel) (by decide +kernel)
private theorem row447 : Paid 447 := certify 447 10884 471 (by decide +kernel) (by decide +kernel)
private theorem row448 : Paid 448 := certify 448 10849 458 (by decide +kernel) (by decide +kernel)
private theorem row449 : Paid 449 := certify 449 10799 463 (by decide +kernel) (by decide +kernel)
private theorem row450 : Paid 450 := certify 450 10761 475 (by decide +kernel) (by decide +kernel)
private theorem row451 : Paid 451 := certify 451 11212 440 (by decide +kernel) (by decide +kernel)
private theorem row452 : Paid 452 := certify 452 11167 410 (by decide +kernel) (by decide +kernel)
private theorem row453 : Paid 453 := certify 453 11129 499 (by decide +kernel) (by decide +kernel)
private theorem row454 : Paid 454 := certify 454 11097 469 (by decide +kernel) (by decide +kernel)
private theorem row455 : Paid 455 := certify 455 11050 430 (by decide +kernel) (by decide +kernel)
private theorem row456 : Paid 456 := certify 456 11294 473 (by decide +kernel) (by decide +kernel)
private theorem row457 : Paid 457 := certify 457 11252 432 (by decide +kernel) (by decide +kernel)
private theorem row458 : Paid 458 := certify 458 11187 506 (by decide +kernel) (by decide +kernel)
private theorem row459 : Paid 459 := certify 459 11155 483 (by decide +kernel) (by decide +kernel)
private theorem row460 : Paid 460 := certify 460 11124 435 (by decide +kernel) (by decide +kernel)
private theorem row461 : Paid 461 := certify 461 11087 400 (by decide +kernel) (by decide +kernel)
private theorem row462 : Paid 462 := certify 462 11371 492 (by decide +kernel) (by decide +kernel)
private theorem row463 : Paid 463 := certify 463 11445 471 (by decide +kernel) (by decide +kernel)
private theorem row464 : Paid 464 := certify 464 11408 437 (by decide +kernel) (by decide +kernel)
private theorem row465 : Paid 465 := certify 465 11379 441 (by decide +kernel) (by decide +kernel)
private theorem row466 : Paid 466 := certify 466 11349 493 (by decide +kernel) (by decide +kernel)
private theorem row467 : Paid 467 := certify 467 11313 501 (by decide +kernel) (by decide +kernel)
private theorem row468 : Paid 468 := certify 468 11434 510 (by decide +kernel) (by decide +kernel)
private theorem row469 : Paid 469 := certify 469 11611 482 (by decide +kernel) (by decide +kernel)
private theorem row470 : Paid 470 := certify 470 11578 447 (by decide +kernel) (by decide +kernel)
private theorem row471 : Paid 471 := certify 471 11584 448 (by decide +kernel) (by decide +kernel)
private theorem row472 : Paid 472 := certify 472 11548 484 (by decide +kernel) (by decide +kernel)
private theorem row473 : Paid 473 := certify 473 11511 444 (by decide +kernel) (by decide +kernel)
private theorem row474 : Paid 474 := certify 474 11767 496 (by decide +kernel) (by decide +kernel)
private theorem row475 : Paid 475 := certify 475 11600 458 (by decide +kernel) (by decide +kernel)
private theorem row476 : Paid 476 := certify 476 11553 490 (by decide +kernel) (by decide +kernel)
private theorem row477 : Paid 477 := certify 477 11503 469 (by decide +kernel) (by decide +kernel)
private theorem row478 : Paid 478 := certify 478 11705 477 (by decide +kernel) (by decide +kernel)
private theorem row479 : Paid 479 := certify 479 11664 484 (by decide +kernel) (by decide +kernel)

private theorem rows (i : Fin 128) : Paid (352+i.val) := by
  fin_cases i
  · exact row352
  · exact row353
  · exact row354
  · exact row355
  · exact row356
  · exact row357
  · exact row358
  · exact row359
  · exact row360
  · exact row361
  · exact row362
  · exact row363
  · exact row364
  · exact row365
  · exact row366
  · exact row367
  · exact row368
  · exact row369
  · exact row370
  · exact row371
  · exact row372
  · exact row373
  · exact row374
  · exact row375
  · exact row376
  · exact row377
  · exact row378
  · exact row379
  · exact row380
  · exact row381
  · exact row382
  · exact row383
  · exact row384
  · exact row385
  · exact row386
  · exact row387
  · exact row388
  · exact row389
  · exact row390
  · exact row391
  · exact row392
  · exact row393
  · exact row394
  · exact row395
  · exact row396
  · exact row397
  · exact row398
  · exact row399
  · exact row400
  · exact row401
  · exact row402
  · exact row403
  · exact row404
  · exact row405
  · exact row406
  · exact row407
  · exact row408
  · exact row409
  · exact row410
  · exact row411
  · exact row412
  · exact row413
  · exact row414
  · exact row415
  · exact row416
  · exact row417
  · exact row418
  · exact row419
  · exact row420
  · exact row421
  · exact row422
  · exact row423
  · exact row424
  · exact row425
  · exact row426
  · exact row427
  · exact row428
  · exact row429
  · exact row430
  · exact row431
  · exact row432
  · exact row433
  · exact row434
  · exact row435
  · exact row436
  · exact row437
  · exact row438
  · exact row439
  · exact row440
  · exact row441
  · exact row442
  · exact row443
  · exact row444
  · exact row445
  · exact row446
  · exact row447
  · exact row448
  · exact row449
  · exact row450
  · exact row451
  · exact row452
  · exact row453
  · exact row454
  · exact row455
  · exact row456
  · exact row457
  · exact row458
  · exact row459
  · exact row460
  · exact row461
  · exact row462
  · exact row463
  · exact row464
  · exact row465
  · exact row466
  · exact row467
  · exact row468
  · exact row469
  · exact row470
  · exact row471
  · exact row472
  · exact row473
  · exact row474
  · exact row475
  · exact row476
  · exact row477
  · exact row478
  · exact row479

theorem certificates (t : ℕ) (lo : 352 ≤ t) (hi : t < 480) : Paid t := by
  have h := rows ⟨t-352, by omega⟩
  change Paid (352+(t-352)) at h
  rwa [Nat.add_sub_of_le lo] at h

theorem earlyComparison (t : ℕ) (hi : t < 480) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) := by
  by_cases h : t < 352
  · exact PureLaterBoth288.earlyComparison t h inv
  obtain ⟨lower, upper⟩ := certificates t (by omega) hi
  exact bothRanks lower upper inv

#print axioms certificates
#print axioms earlyComparison
end CollatzConjecture.PureLaterBoth352
