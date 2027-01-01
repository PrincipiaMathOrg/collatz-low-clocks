import Collatz.Community.Ledger.PureLaterBoth480

namespace CollatzConjecture.PureLaterBoth544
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

private theorem row544 : Paid 544 := certify 544 13357 536 (by decide +kernel) (by decide +kernel)
private theorem row545 : Paid 545 := certify 545 13309 479 (by decide +kernel) (by decide +kernel)
private theorem row546 : Paid 546 := certify 546 13276 516 (by decide +kernel) (by decide +kernel)
private theorem row547 : Paid 547 := certify 547 13232 523 (by decide +kernel) (by decide +kernel)
private theorem row548 : Paid 548 := certify 548 13184 495 (by decide +kernel) (by decide +kernel)
private theorem row549 : Paid 549 := certify 549 13145 455 (by decide +kernel) (by decide +kernel)
private theorem row550 : Paid 550 := certify 550 13114 472 (by decide +kernel) (by decide +kernel)
private theorem row551 : Paid 551 := certify 551 13519 466 (by decide +kernel) (by decide +kernel)
private theorem row552 : Paid 552 := certify 552 13470 510 (by decide +kernel) (by decide +kernel)
private theorem row553 : Paid 553 := certify 553 13424 550 (by decide +kernel) (by decide +kernel)
private theorem row554 : Paid 554 := certify 554 13482 496 (by decide +kernel) (by decide +kernel)
private theorem row555 : Paid 555 := certify 555 13496 504 (by decide +kernel) (by decide +kernel)
private theorem row556 : Paid 556 := certify 556 13461 471 (by decide +kernel) (by decide +kernel)
private theorem row557 : Paid 557 := certify 557 13412 514 (by decide +kernel) (by decide +kernel)
private theorem row558 : Paid 558 := certify 558 13547 526 (by decide +kernel) (by decide +kernel)
private theorem row559 : Paid 559 := certify 559 13506 483 (by decide +kernel) (by decide +kernel)
private theorem row560 : Paid 560 := certify 560 13449 462 (by decide +kernel) (by decide +kernel)
private theorem row561 : Paid 561 := certify 561 13393 480 (by decide +kernel) (by decide +kernel)
private theorem row562 : Paid 562 := certify 562 13366 532 (by decide +kernel) (by decide +kernel)
private theorem row563 : Paid 563 := certify 563 13324 541 (by decide +kernel) (by decide +kernel)
private theorem row564 : Paid 564 := certify 564 13282 554 (by decide +kernel) (by decide +kernel)
private theorem row565 : Paid 565 := certify 565 13789 519 (by decide +kernel) (by decide +kernel)
private theorem row566 : Paid 566 := certify 566 13764 467 (by decide +kernel) (by decide +kernel)
private theorem row567 : Paid 567 := certify 567 13722 528 (by decide +kernel) (by decide +kernel)
private theorem row568 : Paid 568 := certify 568 13904 517 (by decide +kernel) (by decide +kernel)
private theorem row569 : Paid 569 := certify 569 13617 493 (by decide +kernel) (by decide +kernel)
private theorem row570 : Paid 570 := certify 570 13929 451 (by decide +kernel) (by decide +kernel)
private theorem row571 : Paid 571 := certify 571 13884 505 (by decide +kernel) (by decide +kernel)
private theorem row572 : Paid 572 := certify 572 13856 467 (by decide +kernel) (by decide +kernel)
private theorem row573 : Paid 573 := certify 573 13813 428 (by decide +kernel) (by decide +kernel)
private theorem row574 : Paid 574 := certify 574 13782 517 (by decide +kernel) (by decide +kernel)
private theorem row575 : Paid 575 := certify 575 13750 506 (by decide +kernel) (by decide +kernel)
private theorem row576 : Paid 576 := certify 576 14030 495 (by decide +kernel) (by decide +kernel)
private theorem row577 : Paid 577 := certify 577 13996 499 (by decide +kernel) (by decide +kernel)
private theorem row578 : Paid 578 := certify 578 14346 504 (by decide +kernel) (by decide +kernel)
private theorem row579 : Paid 579 := certify 579 14302 552 (by decide +kernel) (by decide +kernel)
private theorem row580 : Paid 580 := certify 580 14260 533 (by decide +kernel) (by decide +kernel)
private theorem row581 : Paid 581 := certify 581 14389 500 (by decide +kernel) (by decide +kernel)
private theorem row582 : Paid 582 := certify 582 14373 488 (by decide +kernel) (by decide +kernel)
private theorem row583 : Paid 583 := certify 583 14340 529 (by decide +kernel) (by decide +kernel)
private theorem row584 : Paid 584 := certify 584 14304 501 (by decide +kernel) (by decide +kernel)
private theorem row585 : Paid 585 := certify 585 14262 563 (by decide +kernel) (by decide +kernel)
private theorem row586 : Paid 586 := certify 586 14427 519 (by decide +kernel) (by decide +kernel)
private theorem row587 : Paid 587 := certify 587 14396 481 (by decide +kernel) (by decide +kernel)
private theorem row588 : Paid 588 := certify 588 14352 520 (by decide +kernel) (by decide +kernel)
private theorem row589 : Paid 589 := certify 589 14210 500 (by decide +kernel) (by decide +kernel)
private theorem row590 : Paid 590 := certify 590 14175 474 (by decide +kernel) (by decide +kernel)
private theorem row591 : Paid 591 := certify 591 14241 520 (by decide +kernel) (by decide +kernel)
private theorem row592 : Paid 592 := certify 592 14205 518 (by decide +kernel) (by decide +kernel)
private theorem row593 : Paid 593 := certify 593 14669 518 (by decide +kernel) (by decide +kernel)
private theorem row594 : Paid 594 := certify 594 14631 506 (by decide +kernel) (by decide +kernel)
private theorem row595 : Paid 595 := certify 595 14598 551 (by decide +kernel) (by decide +kernel)
private theorem row596 : Paid 596 := certify 596 14536 482 (by decide +kernel) (by decide +kernel)
private theorem row597 : Paid 597 := certify 597 14509 497 (by decide +kernel) (by decide +kernel)
private theorem row598 : Paid 598 := certify 598 14496 543 (by decide +kernel) (by decide +kernel)
private theorem row599 : Paid 599 := certify 599 14458 512 (by decide +kernel) (by decide +kernel)
private theorem row600 : Paid 600 := certify 600 14792 470 (by decide +kernel) (by decide +kernel)
private theorem row601 : Paid 601 := certify 601 14754 486 (by decide +kernel) (by decide +kernel)
private theorem row602 : Paid 602 := certify 602 14689 449 (by decide +kernel) (by decide +kernel)
private theorem row603 : Paid 603 := certify 603 14658 575 (by decide +kernel) (by decide +kernel)
private theorem row604 : Paid 604 := certify 604 14613 529 (by decide +kernel) (by decide +kernel)
private theorem row605 : Paid 605 := certify 605 14792 498 (by decide +kernel) (by decide +kernel)
private theorem row606 : Paid 606 := certify 606 14766 504 (by decide +kernel) (by decide +kernel)
private theorem row607 : Paid 607 := certify 607 14740 532 (by decide +kernel) (by decide +kernel)

private theorem rows (i : Fin 64) : Paid (544 + i.val) := by
  fin_cases i
  · exact row544
  · exact row545
  · exact row546
  · exact row547
  · exact row548
  · exact row549
  · exact row550
  · exact row551
  · exact row552
  · exact row553
  · exact row554
  · exact row555
  · exact row556
  · exact row557
  · exact row558
  · exact row559
  · exact row560
  · exact row561
  · exact row562
  · exact row563
  · exact row564
  · exact row565
  · exact row566
  · exact row567
  · exact row568
  · exact row569
  · exact row570
  · exact row571
  · exact row572
  · exact row573
  · exact row574
  · exact row575
  · exact row576
  · exact row577
  · exact row578
  · exact row579
  · exact row580
  · exact row581
  · exact row582
  · exact row583
  · exact row584
  · exact row585
  · exact row586
  · exact row587
  · exact row588
  · exact row589
  · exact row590
  · exact row591
  · exact row592
  · exact row593
  · exact row594
  · exact row595
  · exact row596
  · exact row597
  · exact row598
  · exact row599
  · exact row600
  · exact row601
  · exact row602
  · exact row603
  · exact row604
  · exact row605
  · exact row606
  · exact row607

theorem certificates (t : ℕ) (lo : 544 ≤ t) (hi : t < 608) : Paid t := by
  have h := rows ⟨t-544, by omega⟩
  change Paid (544+(t-544)) at h
  rwa [Nat.add_sub_of_le lo] at h

theorem earlyComparison (t : ℕ) (hi : t < 608) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) := by
  by_cases h : t < 544
  · exact PureLaterBoth480.earlyComparison t h inv
  obtain ⟨lower, upper⟩ := certificates t (by omega) hi
  exact bothRanks lower upper inv

#print axioms certificates
#print axioms earlyComparison
end CollatzConjecture.PureLaterBoth544
