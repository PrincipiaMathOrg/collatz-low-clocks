import Collatz.Community.Ledger.PureLaterBoth352

namespace CollatzConjecture.PureLaterBoth480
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

private theorem row480 : Paid 480 := certify 480 11636 432 (by decide +kernel) (by decide +kernel)
private theorem row481 : Paid 481 := certify 481 11853 542 (by decide +kernel) (by decide +kernel)
private theorem row482 : Paid 482 := certify 482 11821 499 (by decide +kernel) (by decide +kernel)
private theorem row483 : Paid 483 := certify 483 11777 503 (by decide +kernel) (by decide +kernel)
private theorem row484 : Paid 484 := certify 484 11737 493 (by decide +kernel) (by decide +kernel)
private theorem row485 : Paid 485 := certify 485 11697 499 (by decide +kernel) (by decide +kernel)
private theorem row486 : Paid 486 := certify 486 11669 517 (by decide +kernel) (by decide +kernel)
private theorem row487 : Paid 487 := certify 487 12083 483 (by decide +kernel) (by decide +kernel)
private theorem row488 : Paid 488 := certify 488 11603 488 (by decide +kernel) (by decide +kernel)
private theorem row489 : Paid 489 := certify 489 11989 504 (by decide +kernel) (by decide +kernel)
private theorem row490 : Paid 490 := certify 490 11955 480 (by decide +kernel) (by decide +kernel)
private theorem row491 : Paid 491 := certify 491 11922 467 (by decide +kernel) (by decide +kernel)
private theorem row492 : Paid 492 := certify 492 12248 472 (by decide +kernel) (by decide +kernel)
private theorem row493 : Paid 493 := certify 493 12091 519 (by decide +kernel) (by decide +kernel)
private theorem row494 : Paid 494 := certify 494 12047 450 (by decide +kernel) (by decide +kernel)
private theorem row495 : Paid 495 := certify 495 12264 502 (by decide +kernel) (by decide +kernel)
private theorem row496 : Paid 496 := certify 496 12226 514 (by decide +kernel) (by decide +kernel)
private theorem row497 : Paid 497 := certify 497 12198 467 (by decide +kernel) (by decide +kernel)
private theorem row498 : Paid 498 := certify 498 12459 454 (by decide +kernel) (by decide +kernel)
private theorem row499 : Paid 499 := certify 499 12427 494 (by decide +kernel) (by decide +kernel)
private theorem row500 : Paid 500 := certify 500 12369 472 (by decide +kernel) (by decide +kernel)
private theorem row501 : Paid 501 := certify 501 12332 432 (by decide +kernel) (by decide +kernel)
private theorem row502 : Paid 502 := certify 502 12374 534 (by decide +kernel) (by decide +kernel)
private theorem row503 : Paid 503 := certify 503 12326 489 (by decide +kernel) (by decide +kernel)
private theorem row504 : Paid 504 := certify 504 12557 468 (by decide +kernel) (by decide +kernel)
private theorem row505 : Paid 505 := certify 505 12510 503 (by decide +kernel) (by decide +kernel)
private theorem row506 : Paid 506 := certify 506 12475 480 (by decide +kernel) (by decide +kernel)
private theorem row507 : Paid 507 := certify 507 12428 449 (by decide +kernel) (by decide +kernel)
private theorem row508 : Paid 508 := certify 508 12390 473 (by decide +kernel) (by decide +kernel)
private theorem row509 : Paid 509 := certify 509 12347 493 (by decide +kernel) (by decide +kernel)
private theorem row510 : Paid 510 := certify 510 12696 479 (by decide +kernel) (by decide +kernel)
private theorem row511 : Paid 511 := certify 511 12444 481 (by decide +kernel) (by decide +kernel)
private theorem row512 : Paid 512 := certify 512 12405 442 (by decide +kernel) (by decide +kernel)
private theorem row513 : Paid 513 := certify 513 12580 502 (by decide +kernel) (by decide +kernel)
private theorem row514 : Paid 514 := certify 514 12537 492 (by decide +kernel) (by decide +kernel)
private theorem row515 : Paid 515 := certify 515 12501 470 (by decide +kernel) (by decide +kernel)
private theorem row516 : Paid 516 := certify 516 12441 485 (by decide +kernel) (by decide +kernel)
private theorem row517 : Paid 517 := certify 517 12414 441 (by decide +kernel) (by decide +kernel)
private theorem row518 : Paid 518 := certify 518 12371 460 (by decide +kernel) (by decide +kernel)
private theorem row519 : Paid 519 := certify 519 12453 519 (by decide +kernel) (by decide +kernel)
private theorem row520 : Paid 520 := certify 520 12693 519 (by decide +kernel) (by decide +kernel)
private theorem row521 : Paid 521 := certify 521 12654 485 (by decide +kernel) (by decide +kernel)
private theorem row522 : Paid 522 := certify 522 12609 496 (by decide +kernel) (by decide +kernel)
private theorem row523 : Paid 523 := certify 523 12567 484 (by decide +kernel) (by decide +kernel)
private theorem row524 : Paid 524 := certify 524 12546 502 (by decide +kernel) (by decide +kernel)
private theorem row525 : Paid 525 := certify 525 12506 495 (by decide +kernel) (by decide +kernel)
private theorem row526 : Paid 526 := certify 526 12900 449 (by decide +kernel) (by decide +kernel)
private theorem row527 : Paid 527 := certify 527 12863 489 (by decide +kernel) (by decide +kernel)
private theorem row528 : Paid 528 := certify 528 12835 466 (by decide +kernel) (by decide +kernel)
private theorem row529 : Paid 529 := certify 529 12797 477 (by decide +kernel) (by decide +kernel)
private theorem row530 : Paid 530 := certify 530 12756 493 (by decide +kernel) (by decide +kernel)
private theorem row531 : Paid 531 := certify 531 12710 488 (by decide +kernel) (by decide +kernel)
private theorem row532 : Paid 532 := certify 532 12923 494 (by decide +kernel) (by decide +kernel)
private theorem row533 : Paid 533 := certify 533 13214 521 (by decide +kernel) (by decide +kernel)
private theorem row534 : Paid 534 := certify 534 13180 470 (by decide +kernel) (by decide +kernel)
private theorem row535 : Paid 535 := certify 535 13153 485 (by decide +kernel) (by decide +kernel)
private theorem row536 : Paid 536 := certify 536 13108 433 (by decide +kernel) (by decide +kernel)
private theorem row537 : Paid 537 := certify 537 13136 498 (by decide +kernel) (by decide +kernel)
private theorem row538 : Paid 538 := certify 538 13091 521 (by decide +kernel) (by decide +kernel)
private theorem row539 : Paid 539 := certify 539 13052 513 (by decide +kernel) (by decide +kernel)
private theorem row540 : Paid 540 := certify 540 13311 492 (by decide +kernel) (by decide +kernel)
private theorem row541 : Paid 541 := certify 541 13269 529 (by decide +kernel) (by decide +kernel)
private theorem row542 : Paid 542 := certify 542 13212 509 (by decide +kernel) (by decide +kernel)
private theorem row543 : Paid 543 := certify 543 13396 469 (by decide +kernel) (by decide +kernel)

private theorem rows (i : Fin 64) : Paid (480 + i.val) := by
  fin_cases i
  · exact row480
  · exact row481
  · exact row482
  · exact row483
  · exact row484
  · exact row485
  · exact row486
  · exact row487
  · exact row488
  · exact row489
  · exact row490
  · exact row491
  · exact row492
  · exact row493
  · exact row494
  · exact row495
  · exact row496
  · exact row497
  · exact row498
  · exact row499
  · exact row500
  · exact row501
  · exact row502
  · exact row503
  · exact row504
  · exact row505
  · exact row506
  · exact row507
  · exact row508
  · exact row509
  · exact row510
  · exact row511
  · exact row512
  · exact row513
  · exact row514
  · exact row515
  · exact row516
  · exact row517
  · exact row518
  · exact row519
  · exact row520
  · exact row521
  · exact row522
  · exact row523
  · exact row524
  · exact row525
  · exact row526
  · exact row527
  · exact row528
  · exact row529
  · exact row530
  · exact row531
  · exact row532
  · exact row533
  · exact row534
  · exact row535
  · exact row536
  · exact row537
  · exact row538
  · exact row539
  · exact row540
  · exact row541
  · exact row542
  · exact row543

theorem certificates (t : ℕ) (lo : 480 ≤ t) (hi : t < 544) : Paid t := by
  have h := rows ⟨t-480, by omega⟩
  change Paid (480+(t-480)) at h
  rwa [Nat.add_sub_of_le lo] at h

theorem earlyComparison (t : ℕ) (hi : t < 544) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) := by
  by_cases h : t < 480
  · exact PureLaterBoth352.earlyComparison t h inv
  obtain ⟨lower, upper⟩ := certificates t (by omega) hi
  exact bothRanks lower upper inv

#print axioms certificates
#print axioms earlyComparison
end CollatzConjecture.PureLaterBoth480
