import Collatz.Community.Ledger.PureLaterBoth544

namespace CollatzConjecture.PureLaterBoth608
open MixedLateSquare TriplingNineStackedThree PureLaterRankTransfer

set_option exponentiation.threshold 50000
set_option maxRecDepth 160000
set_option maxHeartbeats 22000000

def Paid (t : ℕ) : Prop :=
  PaidExit t (PureSuccessorLower5120.lowerExit t) ∧ PaidExit t (PureExitSandwich.U (grade t))

private theorem certify (t l u : ℕ)
    (lower : check t l (PureSuccessorLower5120.lowerExit t)=true)
    (upper : check t u (PureExitSandwich.U (grade t))=true) : Paid t :=
  ⟨of_check t l _ lower, of_check t u _ upper⟩

private theorem row608 : Paid 608 := certify 608 14690 492 (by decide +kernel) (by decide +kernel)
private theorem row609 : Paid 609 := certify 609 14644 518 (by decide +kernel) (by decide +kernel)
private theorem row610 : Paid 610 := certify 610 14828 463 (by decide +kernel) (by decide +kernel)
private theorem row611 : Paid 611 := certify 611 14784 517 (by decide +kernel) (by decide +kernel)
private theorem row612 : Paid 612 := certify 612 14760 525 (by decide +kernel) (by decide +kernel)
private theorem row613 : Paid 613 := certify 613 14718 515 (by decide +kernel) (by decide +kernel)
private theorem row614 : Paid 614 := certify 614 14674 534 (by decide +kernel) (by decide +kernel)
private theorem row615 : Paid 615 := certify 615 14925 486 (by decide +kernel) (by decide +kernel)
private theorem row616 : Paid 616 := certify 616 14939 549 (by decide +kernel) (by decide +kernel)
private theorem row617 : Paid 617 := certify 617 14890 550 (by decide +kernel) (by decide +kernel)
private theorem row618 : Paid 618 := certify 618 14853 513 (by decide +kernel) (by decide +kernel)
private theorem row619 : Paid 619 := certify 619 14811 460 (by decide +kernel) (by decide +kernel)
private theorem row620 : Paid 620 := certify 620 14772 546 (by decide +kernel) (by decide +kernel)
private theorem row621 : Paid 621 := certify 621 14741 497 (by decide +kernel) (by decide +kernel)
private theorem row622 : Paid 622 := certify 622 14877 595 (by decide +kernel) (by decide +kernel)
private theorem row623 : Paid 623 := certify 623 14848 563 (by decide +kernel) (by decide +kernel)
private theorem row624 : Paid 624 := certify 624 15356 499 (by decide +kernel) (by decide +kernel)
private theorem row625 : Paid 625 := certify 625 15324 569 (by decide +kernel) (by decide +kernel)
private theorem row626 : Paid 626 := certify 626 15294 505 (by decide +kernel) (by decide +kernel)
private theorem row627 : Paid 627 := certify 627 15258 525 (by decide +kernel) (by decide +kernel)
private theorem row628 : Paid 628 := certify 628 15211 579 (by decide +kernel) (by decide +kernel)
private theorem row629 : Paid 629 := certify 629 15177 507 (by decide +kernel) (by decide +kernel)
private theorem row630 : Paid 630 := certify 630 15139 535 (by decide +kernel) (by decide +kernel)
private theorem row631 : Paid 631 := certify 631 15084 516 (by decide +kernel) (by decide +kernel)
private theorem row632 : Paid 632 := certify 632 15043 520 (by decide +kernel) (by decide +kernel)
private theorem row633 : Paid 633 := certify 633 15274 527 (by decide +kernel) (by decide +kernel)
private theorem row634 : Paid 634 := certify 634 15225 543 (by decide +kernel) (by decide +kernel)
private theorem row635 : Paid 635 := certify 635 15513 517 (by decide +kernel) (by decide +kernel)
private theorem row636 : Paid 636 := certify 636 15469 478 (by decide +kernel) (by decide +kernel)
private theorem row637 : Paid 637 := certify 637 15442 499 (by decide +kernel) (by decide +kernel)
private theorem row638 : Paid 638 := certify 638 15475 499 (by decide +kernel) (by decide +kernel)
private theorem row639 : Paid 639 := certify 639 15434 532 (by decide +kernel) (by decide +kernel)
private theorem row640 : Paid 640 := certify 640 15334 545 (by decide +kernel) (by decide +kernel)
private theorem row641 : Paid 641 := certify 641 15360 503 (by decide +kernel) (by decide +kernel)
private theorem row642 : Paid 642 := certify 642 15671 508 (by decide +kernel) (by decide +kernel)
private theorem row643 : Paid 643 := certify 643 15276 588 (by decide +kernel) (by decide +kernel)
private theorem row644 : Paid 644 := certify 644 15562 532 (by decide +kernel) (by decide +kernel)
private theorem row645 : Paid 645 := certify 645 15523 520 (by decide +kernel) (by decide +kernel)
private theorem row646 : Paid 646 := certify 646 15483 481 (by decide +kernel) (by decide +kernel)
private theorem row647 : Paid 647 := certify 647 15568 570 (by decide +kernel) (by decide +kernel)
private theorem row648 : Paid 648 := certify 648 15517 532 (by decide +kernel) (by decide +kernel)
private theorem row649 : Paid 649 := certify 649 15484 532 (by decide +kernel) (by decide +kernel)
private theorem row650 : Paid 650 := certify 650 15458 502 (by decide +kernel) (by decide +kernel)
private theorem row651 : Paid 651 := certify 651 15882 555 (by decide +kernel) (by decide +kernel)
private theorem row652 : Paid 652 := certify 652 15832 550 (by decide +kernel) (by decide +kernel)
private theorem row653 : Paid 653 := certify 653 15957 551 (by decide +kernel) (by decide +kernel)
private theorem row654 : Paid 654 := certify 654 15907 510 (by decide +kernel) (by decide +kernel)
private theorem row655 : Paid 655 := certify 655 15869 543 (by decide +kernel) (by decide +kernel)
private theorem row656 : Paid 656 := certify 656 15842 568 (by decide +kernel) (by decide +kernel)
private theorem row657 : Paid 657 := certify 657 15812 521 (by decide +kernel) (by decide +kernel)
private theorem row658 : Paid 658 := certify 658 15777 564 (by decide +kernel) (by decide +kernel)
private theorem row659 : Paid 659 := certify 659 15737 533 (by decide +kernel) (by decide +kernel)
private theorem row660 : Paid 660 := certify 660 15694 576 (by decide +kernel) (by decide +kernel)
private theorem row661 : Paid 661 := certify 661 15994 555 (by decide +kernel) (by decide +kernel)
private theorem row662 : Paid 662 := certify 662 15952 508 (by decide +kernel) (by decide +kernel)
private theorem row663 : Paid 663 := certify 663 15914 566 (by decide +kernel) (by decide +kernel)
private theorem row664 : Paid 664 := certify 664 15881 532 (by decide +kernel) (by decide +kernel)
private theorem row665 : Paid 665 := certify 665 15829 556 (by decide +kernel) (by decide +kernel)
private theorem row666 : Paid 666 := certify 666 15796 551 (by decide +kernel) (by decide +kernel)
private theorem row667 : Paid 667 := certify 667 15945 528 (by decide +kernel) (by decide +kernel)
private theorem row668 : Paid 668 := certify 668 16374 536 (by decide +kernel) (by decide +kernel)
private theorem row669 : Paid 669 := certify 669 16323 520 (by decide +kernel) (by decide +kernel)
private theorem row670 : Paid 670 := certify 670 16295 527 (by decide +kernel) (by decide +kernel)
private theorem row671 : Paid 671 := certify 671 16523 511 (by decide +kernel) (by decide +kernel)

private theorem rows (i : Fin 64) : Paid (608 + i.val) := by
  fin_cases i
  · exact row608
  · exact row609
  · exact row610
  · exact row611
  · exact row612
  · exact row613
  · exact row614
  · exact row615
  · exact row616
  · exact row617
  · exact row618
  · exact row619
  · exact row620
  · exact row621
  · exact row622
  · exact row623
  · exact row624
  · exact row625
  · exact row626
  · exact row627
  · exact row628
  · exact row629
  · exact row630
  · exact row631
  · exact row632
  · exact row633
  · exact row634
  · exact row635
  · exact row636
  · exact row637
  · exact row638
  · exact row639
  · exact row640
  · exact row641
  · exact row642
  · exact row643
  · exact row644
  · exact row645
  · exact row646
  · exact row647
  · exact row648
  · exact row649
  · exact row650
  · exact row651
  · exact row652
  · exact row653
  · exact row654
  · exact row655
  · exact row656
  · exact row657
  · exact row658
  · exact row659
  · exact row660
  · exact row661
  · exact row662
  · exact row663
  · exact row664
  · exact row665
  · exact row666
  · exact row667
  · exact row668
  · exact row669
  · exact row670
  · exact row671

theorem certificates (t : ℕ) (lo : 608 ≤ t) (hi : t < 672) : Paid t := by
  have h := rows ⟨t-608, by omega⟩
  change Paid (608+(t-608)) at h
  rwa [Nat.add_sub_of_le lo] at h

theorem earlyComparison (t : ℕ) (hi : t < 672) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) := by
  by_cases h : t < 608
  · exact PureLaterBoth544.earlyComparison t h inv
  obtain ⟨lower, upper⟩ := certificates t (by omega) hi
  exact bothRanks lower upper inv

#print axioms certificates
#print axioms earlyComparison
end CollatzConjecture.PureLaterBoth608
