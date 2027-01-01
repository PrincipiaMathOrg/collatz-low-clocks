import Collatz.Community.Ledger.PureLaterBoth800

namespace CollatzConjecture.PureLaterBoth864
open MixedLateSquare TriplingNineStackedThree PureLaterRankTransfer

set_option exponentiation.threshold 65000
set_option maxRecDepth 160000
set_option maxHeartbeats 22000000

def Paid (t : ℕ) : Prop :=
  PaidExit t (PureSuccessorLower5120.lowerExit t) ∧ PaidExit t (PureExitSandwich.U (grade t))

private theorem certify (t l u : ℕ)
    (lower : check t l (PureSuccessorLower5120.lowerExit t)=true)
    (upper : check t u (PureExitSandwich.U (grade t))=true) : Paid t :=
  ⟨of_check t l _ lower, of_check t u _ upper⟩

private theorem row864 : Paid 864 := certify 864 20989 537 (by decide +kernel) (by decide +kernel)
private theorem row865 : Paid 865 := certify 865 20949 644 (by decide +kernel) (by decide +kernel)
private theorem row866 : Paid 866 := certify 866 20913 617 (by decide +kernel) (by decide +kernel)
private theorem row867 : Paid 867 := certify 867 20872 577 (by decide +kernel) (by decide +kernel)
private theorem row868 : Paid 868 := certify 868 20846 550 (by decide +kernel) (by decide +kernel)
private theorem row869 : Paid 869 := certify 869 20812 654 (by decide +kernel) (by decide +kernel)
private theorem row870 : Paid 870 := certify 870 20775 600 (by decide +kernel) (by decide +kernel)
private theorem row871 : Paid 871 := certify 871 20729 597 (by decide +kernel) (by decide +kernel)
private theorem row872 : Paid 872 := certify 872 21078 595 (by decide +kernel) (by decide +kernel)
private theorem row873 : Paid 873 := certify 873 21052 606 (by decide +kernel) (by decide +kernel)
private theorem row874 : Paid 874 := certify 874 21003 592 (by decide +kernel) (by decide +kernel)
private theorem row875 : Paid 875 := certify 875 21244 623 (by decide +kernel) (by decide +kernel)
private theorem row876 : Paid 876 := certify 876 21198 590 (by decide +kernel) (by decide +kernel)
private theorem row877 : Paid 877 := certify 877 21156 627 (by decide +kernel) (by decide +kernel)
private theorem row878 : Paid 878 := certify 878 21111 588 (by decide +kernel) (by decide +kernel)
private theorem row879 : Paid 879 := certify 879 21084 662 (by decide +kernel) (by decide +kernel)
private theorem row880 : Paid 880 := certify 880 21053 647 (by decide +kernel) (by decide +kernel)
private theorem row881 : Paid 881 := certify 881 21132 622 (by decide +kernel) (by decide +kernel)
private theorem row882 : Paid 882 := certify 882 21084 586 (by decide +kernel) (by decide +kernel)
private theorem row883 : Paid 883 := certify 883 21338 603 (by decide +kernel) (by decide +kernel)
private theorem row884 : Paid 884 := certify 884 21303 567 (by decide +kernel) (by decide +kernel)
private theorem row885 : Paid 885 := certify 885 21269 532 (by decide +kernel) (by decide +kernel)
private theorem row886 : Paid 886 := certify 886 21221 625 (by decide +kernel) (by decide +kernel)
private theorem row887 : Paid 887 := certify 887 21182 574 (by decide +kernel) (by decide +kernel)
private theorem row888 : Paid 888 := certify 888 21144 660 (by decide +kernel) (by decide +kernel)
private theorem row889 : Paid 889 := certify 889 21109 621 (by decide +kernel) (by decide +kernel)
private theorem row890 : Paid 890 := certify 890 21071 591 (by decide +kernel) (by decide +kernel)
private theorem row891 : Paid 891 := certify 891 21031 615 (by decide +kernel) (by decide +kernel)
private theorem row892 : Paid 892 := certify 892 20992 652 (by decide +kernel) (by decide +kernel)
private theorem row893 : Paid 893 := certify 893 20951 621 (by decide +kernel) (by decide +kernel)
private theorem row894 : Paid 894 := certify 894 21569 593 (by decide +kernel) (by decide +kernel)
private theorem row895 : Paid 895 := certify 895 21525 675 (by decide +kernel) (by decide +kernel)
private theorem row896 : Paid 896 := certify 896 21492 609 (by decide +kernel) (by decide +kernel)
private theorem row897 : Paid 897 := certify 897 21450 610 (by decide +kernel) (by decide +kernel)
private theorem row898 : Paid 898 := certify 898 21394 565 (by decide +kernel) (by decide +kernel)
private theorem row899 : Paid 899 := certify 899 21367 637 (by decide +kernel) (by decide +kernel)
private theorem row900 : Paid 900 := certify 900 21651 551 (by decide +kernel) (by decide +kernel)
private theorem row901 : Paid 901 := certify 901 21598 597 (by decide +kernel) (by decide +kernel)
private theorem row902 : Paid 902 := certify 902 21562 564 (by decide +kernel) (by decide +kernel)
private theorem row903 : Paid 903 := certify 903 21818 599 (by decide +kernel) (by decide +kernel)
private theorem row904 : Paid 904 := certify 904 21783 656 (by decide +kernel) (by decide +kernel)
private theorem row905 : Paid 905 := certify 905 21733 615 (by decide +kernel) (by decide +kernel)
private theorem row906 : Paid 906 := certify 906 21703 709 (by decide +kernel) (by decide +kernel)
private theorem row907 : Paid 907 := certify 907 21668 653 (by decide +kernel) (by decide +kernel)
private theorem row908 : Paid 908 := certify 908 21625 624 (by decide +kernel) (by decide +kernel)
private theorem row909 : Paid 909 := certify 909 21583 643 (by decide +kernel) (by decide +kernel)
private theorem row910 : Paid 910 := certify 910 21545 600 (by decide +kernel) (by decide +kernel)
private theorem row911 : Paid 911 := certify 911 21514 640 (by decide +kernel) (by decide +kernel)
private theorem row912 : Paid 912 := certify 912 21970 628 (by decide +kernel) (by decide +kernel)
private theorem row913 : Paid 913 := certify 913 21940 727 (by decide +kernel) (by decide +kernel)
private theorem row914 : Paid 914 := certify 914 21900 694 (by decide +kernel) (by decide +kernel)
private theorem row915 : Paid 915 := certify 915 21864 645 (by decide +kernel) (by decide +kernel)
private theorem row916 : Paid 916 := certify 916 21829 593 (by decide +kernel) (by decide +kernel)
private theorem row917 : Paid 917 := certify 917 21796 633 (by decide +kernel) (by decide +kernel)
private theorem row918 : Paid 918 := certify 918 21748 507 (by decide +kernel) (by decide +kernel)
private theorem row919 : Paid 919 := certify 919 21707 587 (by decide +kernel) (by decide +kernel)
private theorem row920 : Paid 920 := certify 920 21669 661 (by decide +kernel) (by decide +kernel)
private theorem row921 : Paid 921 := certify 921 21625 622 (by decide +kernel) (by decide +kernel)
private theorem row922 : Paid 922 := certify 922 21583 640 (by decide +kernel) (by decide +kernel)
private theorem row923 : Paid 923 := certify 923 21539 663 (by decide +kernel) (by decide +kernel)
private theorem row924 : Paid 924 := certify 924 21489 656 (by decide +kernel) (by decide +kernel)
private theorem row925 : Paid 925 := certify 925 22060 600 (by decide +kernel) (by decide +kernel)
private theorem row926 : Paid 926 := certify 926 22018 570 (by decide +kernel) (by decide +kernel)
private theorem row927 : Paid 927 := certify 927 21982 587 (by decide +kernel) (by decide +kernel)

private theorem rows (i : Fin 64) : Paid (864 + i.val) := by
  fin_cases i
  · exact row864
  · exact row865
  · exact row866
  · exact row867
  · exact row868
  · exact row869
  · exact row870
  · exact row871
  · exact row872
  · exact row873
  · exact row874
  · exact row875
  · exact row876
  · exact row877
  · exact row878
  · exact row879
  · exact row880
  · exact row881
  · exact row882
  · exact row883
  · exact row884
  · exact row885
  · exact row886
  · exact row887
  · exact row888
  · exact row889
  · exact row890
  · exact row891
  · exact row892
  · exact row893
  · exact row894
  · exact row895
  · exact row896
  · exact row897
  · exact row898
  · exact row899
  · exact row900
  · exact row901
  · exact row902
  · exact row903
  · exact row904
  · exact row905
  · exact row906
  · exact row907
  · exact row908
  · exact row909
  · exact row910
  · exact row911
  · exact row912
  · exact row913
  · exact row914
  · exact row915
  · exact row916
  · exact row917
  · exact row918
  · exact row919
  · exact row920
  · exact row921
  · exact row922
  · exact row923
  · exact row924
  · exact row925
  · exact row926
  · exact row927

theorem certificates (t : ℕ) (lo : 864 ≤ t) (hi : t < 928) : Paid t := by
  have h := rows ⟨t-864, by omega⟩
  change Paid (864+(t-864)) at h
  rwa [Nat.add_sub_of_le lo] at h

theorem earlyComparison (t : ℕ) (hi : t < 928) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t) →
      (P (source t) ↔ P (9*source t-1))) := by
  by_cases h : t < 864
  · exact PureLaterBoth800.earlyComparison t h inv
  obtain ⟨lower, upper⟩ := certificates t (by omega) hi
  exact bothRanks lower upper inv

#print axioms certificates
#print axioms earlyComparison
end CollatzConjecture.PureLaterBoth864
