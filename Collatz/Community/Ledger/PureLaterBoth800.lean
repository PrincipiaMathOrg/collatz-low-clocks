import Collatz.Community.Ledger.PureLaterBoth736

namespace CollatzConjecture.PureLaterBoth800
open MixedLateSquare TriplingNineStackedThree PureLaterRankTransfer

set_option exponentiation.threshold 60000
set_option maxRecDepth 160000
set_option maxHeartbeats 22000000

def Paid (t : ℕ) : Prop :=
  PaidExit t (PureSuccessorLower5120.lowerExit t) ∧ PaidExit t (PureExitSandwich.U (grade t))

private theorem certify (t l u : ℕ)
    (lower : check t l (PureSuccessorLower5120.lowerExit t)=true)
    (upper : check t u (PureExitSandwich.U (grade t))=true) : Paid t :=
  ⟨of_check t l _ lower, of_check t u _ upper⟩

private theorem row800 : Paid 800 := certify 800 19196 584 (by decide +kernel) (by decide +kernel)
private theorem row801 : Paid 801 := certify 801 19166 584 (by decide +kernel) (by decide +kernel)
private theorem row802 : Paid 802 := certify 802 19254 583 (by decide +kernel) (by decide +kernel)
private theorem row803 : Paid 803 := certify 803 19224 546 (by decide +kernel) (by decide +kernel)
private theorem row804 : Paid 804 := certify 804 19189 575 (by decide +kernel) (by decide +kernel)
private theorem row805 : Paid 805 := certify 805 19151 583 (by decide +kernel) (by decide +kernel)
private theorem row806 : Paid 806 := certify 806 19796 595 (by decide +kernel) (by decide +kernel)
private theorem row807 : Paid 807 := certify 807 19757 538 (by decide +kernel) (by decide +kernel)
private theorem row808 : Paid 808 := certify 808 19726 557 (by decide +kernel) (by decide +kernel)
private theorem row809 : Paid 809 := certify 809 19686 634 (by decide +kernel) (by decide +kernel)
private theorem row810 : Paid 810 := certify 810 19654 619 (by decide +kernel) (by decide +kernel)
private theorem row811 : Paid 811 := certify 811 19607 563 (by decide +kernel) (by decide +kernel)
private theorem row812 : Paid 812 := certify 812 19573 577 (by decide +kernel) (by decide +kernel)
private theorem row813 : Paid 813 := certify 813 19551 636 (by decide +kernel) (by decide +kernel)
private theorem row814 : Paid 814 := certify 814 19503 566 (by decide +kernel) (by decide +kernel)
private theorem row815 : Paid 815 := certify 815 19467 595 (by decide +kernel) (by decide +kernel)
private theorem row816 : Paid 816 := certify 816 19630 576 (by decide +kernel) (by decide +kernel)
private theorem row817 : Paid 817 := certify 817 19599 584 (by decide +kernel) (by decide +kernel)
private theorem row818 : Paid 818 := certify 818 19555 579 (by decide +kernel) (by decide +kernel)
private theorem row819 : Paid 819 := certify 819 19516 567 (by decide +kernel) (by decide +kernel)
private theorem row820 : Paid 820 := certify 820 19473 550 (by decide +kernel) (by decide +kernel)
private theorem row821 : Paid 821 := certify 821 19414 618 (by decide +kernel) (by decide +kernel)
private theorem row822 : Paid 822 := certify 822 19360 588 (by decide +kernel) (by decide +kernel)
private theorem row823 : Paid 823 := certify 823 19318 604 (by decide +kernel) (by decide +kernel)
private theorem row824 : Paid 824 := certify 824 19755 585 (by decide +kernel) (by decide +kernel)
private theorem row825 : Paid 825 := certify 825 19718 571 (by decide +kernel) (by decide +kernel)
private theorem row826 : Paid 826 := certify 826 20134 598 (by decide +kernel) (by decide +kernel)
private theorem row827 : Paid 827 := certify 827 20091 590 (by decide +kernel) (by decide +kernel)
private theorem row828 : Paid 828 := certify 828 20038 594 (by decide +kernel) (by decide +kernel)
private theorem row829 : Paid 829 := certify 829 20001 579 (by decide +kernel) (by decide +kernel)
private theorem row830 : Paid 830 := certify 830 19975 541 (by decide +kernel) (by decide +kernel)
private theorem row831 : Paid 831 := certify 831 19937 606 (by decide +kernel) (by decide +kernel)
private theorem row832 : Paid 832 := certify 832 19974 568 (by decide +kernel) (by decide +kernel)
private theorem row833 : Paid 833 := certify 833 19932 673 (by decide +kernel) (by decide +kernel)
private theorem row834 : Paid 834 := certify 834 19889 628 (by decide +kernel) (by decide +kernel)
private theorem row835 : Paid 835 := certify 835 19853 630 (by decide +kernel) (by decide +kernel)
private theorem row836 : Paid 836 := certify 836 19800 550 (by decide +kernel) (by decide +kernel)
private theorem row837 : Paid 837 := certify 837 19761 610 (by decide +kernel) (by decide +kernel)
private theorem row838 : Paid 838 := certify 838 19732 622 (by decide +kernel) (by decide +kernel)
private theorem row839 : Paid 839 := certify 839 20101 593 (by decide +kernel) (by decide +kernel)
private theorem row840 : Paid 840 := certify 840 20075 540 (by decide +kernel) (by decide +kernel)
private theorem row841 : Paid 841 := certify 841 20038 566 (by decide +kernel) (by decide +kernel)
private theorem row842 : Paid 842 := certify 842 20003 545 (by decide +kernel) (by decide +kernel)
private theorem row843 : Paid 843 := certify 843 19947 599 (by decide +kernel) (by decide +kernel)
private theorem row844 : Paid 844 := certify 844 19910 556 (by decide +kernel) (by decide +kernel)
private theorem row845 : Paid 845 := certify 845 19862 642 (by decide +kernel) (by decide +kernel)
private theorem row846 : Paid 846 := certify 846 19831 609 (by decide +kernel) (by decide +kernel)
private theorem row847 : Paid 847 := certify 847 19792 582 (by decide +kernel) (by decide +kernel)
private theorem row848 : Paid 848 := certify 848 19753 580 (by decide +kernel) (by decide +kernel)
private theorem row849 : Paid 849 := certify 849 19719 581 (by decide +kernel) (by decide +kernel)
private theorem row850 : Paid 850 := certify 850 19685 591 (by decide +kernel) (by decide +kernel)
private theorem row851 : Paid 851 := certify 851 19652 663 (by decide +kernel) (by decide +kernel)
private theorem row852 : Paid 852 := certify 852 20665 620 (by decide +kernel) (by decide +kernel)
private theorem row853 : Paid 853 := certify 853 20638 652 (by decide +kernel) (by decide +kernel)
private theorem row854 : Paid 854 := certify 854 20603 674 (by decide +kernel) (by decide +kernel)
private theorem row855 : Paid 855 := certify 855 20573 662 (by decide +kernel) (by decide +kernel)
private theorem row856 : Paid 856 := certify 856 20535 597 (by decide +kernel) (by decide +kernel)
private theorem row857 : Paid 857 := certify 857 20487 579 (by decide +kernel) (by decide +kernel)
private theorem row858 : Paid 858 := certify 858 20439 539 (by decide +kernel) (by decide +kernel)
private theorem row859 : Paid 859 := certify 859 20874 569 (by decide +kernel) (by decide +kernel)
private theorem row860 : Paid 860 := certify 860 20836 637 (by decide +kernel) (by decide +kernel)
private theorem row861 : Paid 861 := certify 861 20799 585 (by decide +kernel) (by decide +kernel)
private theorem row862 : Paid 862 := certify 862 20758 601 (by decide +kernel) (by decide +kernel)
private theorem row863 : Paid 863 := certify 863 20725 563 (by decide +kernel) (by decide +kernel)

private theorem rows (i : Fin 64) : Paid (800 + i.val) := by
  fin_cases i
  · exact row800
  · exact row801
  · exact row802
  · exact row803
  · exact row804
  · exact row805
  · exact row806
  · exact row807
  · exact row808
  · exact row809
  · exact row810
  · exact row811
  · exact row812
  · exact row813
  · exact row814
  · exact row815
  · exact row816
  · exact row817
  · exact row818
  · exact row819
  · exact row820
  · exact row821
  · exact row822
  · exact row823
  · exact row824
  · exact row825
  · exact row826
  · exact row827
  · exact row828
  · exact row829
  · exact row830
  · exact row831
  · exact row832
  · exact row833
  · exact row834
  · exact row835
  · exact row836
  · exact row837
  · exact row838
  · exact row839
  · exact row840
  · exact row841
  · exact row842
  · exact row843
  · exact row844
  · exact row845
  · exact row846
  · exact row847
  · exact row848
  · exact row849
  · exact row850
  · exact row851
  · exact row852
  · exact row853
  · exact row854
  · exact row855
  · exact row856
  · exact row857
  · exact row858
  · exact row859
  · exact row860
  · exact row861
  · exact row862
  · exact row863

theorem certificates (t : ℕ) (lo : 800 ≤ t) (hi : t < 864) : Paid t := by
  have h := rows ⟨t-800, by omega⟩
  change Paid (800+(t-800)) at h
  rwa [Nat.add_sub_of_le lo] at h

theorem earlyComparison (t : ℕ) (hi : t < 864) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) := by
  by_cases h : t < 800
  · exact PureLaterBoth736.earlyComparison t h inv
  obtain ⟨lower, upper⟩ := certificates t (by omega) hi
  exact bothRanks lower upper inv

#print axioms certificates
#print axioms earlyComparison
end CollatzConjecture.PureLaterBoth800
