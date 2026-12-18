import Collatz.Community.Ledger.PrincipiaOneFamilyCoverB

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem branch04760 {P : Nat → Prop} (L : Laws P) : AtRow P 24735 41472 :=
  splitThree (r:=24735) (h:=41472) (l08248 L) (l08249 L) (l04881 L)


theorem branch04761 {P : Nat → Prop} (L : Laws P) : AtRow P 38559 41472 :=
  splitThree (r:=38559) (h:=41472) (l04888 L) (l04889 L) (l01483 L)


theorem branch04762 {P : Nat → Prop} (L : Laws P) : AtRow P 10911 13824 :=
  splitThree (r:=10911) (h:=13824) (branch04759 L) (branch04760 L) (branch04761 L)


theorem branch04763 {P : Nat → Prop} (L : Laws P) : AtRow P 3999 6912 :=
  splitTwo (r:=3999) (h:=6912) (branch04758 L) (branch04762 L)


theorem branch04764 {P : Nat → Prop} (L : Laws P) : AtRow P 543 3456 :=
  splitTwo (r:=543) (h:=3456) (branch04754 L) (branch04763 L)


theorem branch04765 {P : Nat → Prop} (L : Laws P) : AtRow P 46623 248832 :=
  splitThree (r:=46623) (h:=248832) (l10579 L) (l10580 L) (l10581 L)


theorem branch04766 {P : Nat → Prop} (L : Laws P) : AtRow P 171039 248832 :=
  splitThree (r:=171039) (h:=248832) (l10582 L) (l10583 L) (l10584 L)


theorem branch04767 {P : Nat → Prop} (L : Laws P) : AtRow P 46623 124416 :=
  splitTwo (r:=46623) (h:=124416) (branch04765 L) (branch04766 L)


theorem branch04768 {P : Nat → Prop} (L : Laws P) : AtRow P 5151 41472 :=
  splitThree (r:=5151) (h:=41472) (l08288 L) (branch04767 L) (l01490 L)


theorem branch04769 {P : Nat → Prop} (L : Laws P) : AtRow P 233247 248832 :=
  splitThree (r:=233247) (h:=248832) (l10585 L) (l10586 L) (l10587 L)


theorem branch04770 {P : Nat → Prop} (L : Laws P) : AtRow P 108831 124416 :=
  splitTwo (r:=108831) (h:=124416) (l09753 L) (branch04769 L)


theorem branch04771 {P : Nat → Prop} (L : Laws P) : AtRow P 25887 41472 :=
  splitThree (r:=25887) (h:=41472) (l01491 L) (l04928 L) (branch04770 L)


theorem branch04772 {P : Nat → Prop} (L : Laws P) : AtRow P 5151 20736 :=
  splitTwo (r:=5151) (h:=20736) (branch04768 L) (branch04771 L)


theorem branch04773 {P : Nat → Prop} (L : Laws P) : AtRow P 15519 41472 :=
  splitThree (r:=15519) (h:=41472) (l08289 L) (l01492 L) (l08290 L)


theorem branch04774 {P : Nat → Prop} (L : Laws P) : AtRow P 36255 41472 :=
  splitThree (r:=36255) (h:=41472) (l04929 L) (l04930 L) (l01493 L)


theorem branch04775 {P : Nat → Prop} (L : Laws P) : AtRow P 15519 20736 :=
  splitTwo (r:=15519) (h:=20736) (branch04773 L) (branch04774 L)


theorem branch04776 {P : Nat → Prop} (L : Laws P) : AtRow P 5151 10368 :=
  splitTwo (r:=5151) (h:=10368) (branch04772 L) (branch04775 L)


theorem branch04777 {P : Nat → Prop} (L : Laws P) : AtRow P 8607 41472 :=
  splitThree (r:=8607) (h:=41472) (l04931 L) (l04932 L) (l04933 L)


theorem branch04778 {P : Nat → Prop} (L : Laws P) : AtRow P 29343 41472 :=
  splitThree (r:=29343) (h:=41472) (l04934 L) (l04935 L) (l04936 L)


theorem branch04779 {P : Nat → Prop} (L : Laws P) : AtRow P 8607 20736 :=
  splitTwo (r:=8607) (h:=20736) (branch04777 L) (branch04778 L)


theorem branch04780 {P : Nat → Prop} (L : Laws P) : AtRow P 18975 41472 :=
  splitThree (r:=18975) (h:=41472) (l04937 L) (l04938 L) (l04939 L)


theorem branch04781 {P : Nat → Prop} (L : Laws P) : AtRow P 39711 41472 :=
  splitThree (r:=39711) (h:=41472) (l04940 L) (l04941 L) (l04942 L)


theorem branch04782 {P : Nat → Prop} (L : Laws P) : AtRow P 18975 20736 :=
  splitTwo (r:=18975) (h:=20736) (branch04780 L) (branch04781 L)


theorem branch04783 {P : Nat → Prop} (L : Laws P) : AtRow P 8607 10368 :=
  splitTwo (r:=8607) (h:=10368) (branch04779 L) (branch04782 L)


theorem branch04784 {P : Nat → Prop} (L : Laws P) : AtRow P 1695 3456 :=
  splitThree (r:=1695) (h:=3456) (l00270 L) (branch04776 L) (branch04783 L)


theorem branch04785 {P : Nat → Prop} (L : Laws P) : AtRow P 85791 124416 :=
  splitTwo (r:=85791) (h:=124416) (l09742 L) (l09743 L)


theorem branch04786 {P : Nat → Prop} (L : Laws P) : AtRow P 2847 41472 :=
  splitThree (r:=2847) (h:=41472) (l08229 L) (l04861 L) (branch04785 L)


theorem branch04787 {P : Nat → Prop} (L : Laws P) : AtRow P 44806431 53747712 :=
  splitTwo (r:=44806431) (h:=53747712) (l12139 L) (l12140 L)


theorem branch04788 {P : Nat → Prop} (L : Laws P) : AtRow P 17932575 26873856 :=
  splitTwo (r:=17932575) (h:=26873856) (l12090 L) (branch04787 L)


theorem branch04789 {P : Nat → Prop} (L : Laws P) : AtRow P 16671 8957952 :=
  splitThree (r:=16671) (h:=8957952) (l12022 L) (l12023 L) (branch04788 L)


theorem branch04790 {P : Nat → Prop} (L : Laws P) : AtRow P 16671 4478976 :=
  splitTwo (r:=16671) (h:=4478976) (branch04789 L) (l11924 L)


theorem branch04791 {P : Nat → Prop} (L : Laws P) : AtRow P 16671 1492992 :=
  splitThree (r:=16671) (h:=1492992) (branch04790 L) (l11722 L) (l11723 L)


theorem branch04792 {P : Nat → Prop} (L : Laws P) : AtRow P 28881183 53747712 :=
  splitTwo (r:=28881183) (h:=53747712) (l12147 L) (l12148 L)


theorem branch04793 {P : Nat → Prop} (L : Laws P) : AtRow P 2007327 26873856 :=
  splitTwo (r:=2007327) (h:=26873856) (l12094 L) (branch04792 L)


theorem branch04794 {P : Nat → Prop} (L : Laws P) : AtRow P 46797087 53747712 :=
  splitTwo (r:=46797087) (h:=53747712) (l12149 L) (l12150 L)


theorem branch04795 {P : Nat → Prop} (L : Laws P) : AtRow P 19923231 26873856 :=
  splitTwo (r:=19923231) (h:=26873856) (l12095 L) (branch04794 L)


theorem branch04796 {P : Nat → Prop} (L : Laws P) : AtRow P 2007327 8957952 :=
  splitThree (r:=2007327) (h:=8957952) (branch04793 L) (l12027 L) (branch04795 L)


theorem branch04797 {P : Nat → Prop} (L : Laws P) : AtRow P 2007327 4478976 :=
  splitTwo (r:=2007327) (h:=4478976) (branch04796 L) (l11933 L)


theorem branch04798 {P : Nat → Prop} (L : Laws P) : AtRow P 514335 1492992 :=
  splitThree (r:=514335) (h:=1492992) (l11866 L) (branch04797 L) (l11727 L)


theorem branch04799 {P : Nat → Prop} (L : Laws P) : AtRow P 1011999 53747712 :=
  splitTwo (r:=1011999) (h:=53747712) (l12141 L) (l12142 L)


theorem branch04800 {P : Nat → Prop} (L : Laws P) : AtRow P 1011999 26873856 :=
  splitTwo (r:=1011999) (h:=26873856) (branch04799 L) (l12091 L)


theorem branch04801 {P : Nat → Prop} (L : Laws P) : AtRow P 36843807 53747712 :=
  splitTwo (r:=36843807) (h:=53747712) (l12143 L) (l12144 L)


theorem branch04802 {P : Nat → Prop} (L : Laws P) : AtRow P 9969951 26873856 :=
  splitTwo (r:=9969951) (h:=26873856) (l12092 L) (branch04801 L)


theorem branch04803 {P : Nat → Prop} (L : Laws P) : AtRow P 1011999 8957952 :=
  splitThree (r:=1011999) (h:=8957952) (branch04800 L) (branch04802 L) (l12024 L)


theorem branch04804 {P : Nat → Prop} (L : Laws P) : AtRow P 1011999 4478976 :=
  splitTwo (r:=1011999) (h:=4478976) (branch04803 L) (l11931 L)


theorem branch04805 {P : Nat → Prop} (L : Laws P) : AtRow P 30871839 53747712 :=
  splitTwo (r:=30871839) (h:=53747712) (l12145 L) (l12146 L)


theorem branch04806 {P : Nat → Prop} (L : Laws P) : AtRow P 3997983 26873856 :=
  splitTwo (r:=3997983) (h:=26873856) (l12093 L) (branch04805 L)


theorem branch04807 {P : Nat → Prop} (L : Laws P) : AtRow P 3997983 8957952 :=
  splitThree (r:=3997983) (h:=8957952) (branch04806 L) (l12025 L) (l12026 L)


theorem branch04808 {P : Nat → Prop} (L : Laws P) : AtRow P 3997983 4478976 :=
  splitTwo (r:=3997983) (h:=4478976) (branch04807 L) (l11932 L)


theorem branch04809 {P : Nat → Prop} (L : Laws P) : AtRow P 1011999 1492992 :=
  splitThree (r:=1011999) (h:=1492992) (branch04804 L) (l11726 L) (branch04808 L)


theorem branch04810 {P : Nat → Prop} (L : Laws P) : AtRow P 16671 497664 :=
  splitThree (r:=16671) (h:=497664) (branch04791 L) (branch04798 L) (branch04809 L)


theorem branch04811 {P : Nat → Prop} (L : Laws P) : AtRow P 1758495 4478976 :=
  splitTwo (r:=1758495) (h:=4478976) (l11927 L) (l11928 L)


theorem branch04812 {P : Nat → Prop} (L : Laws P) : AtRow P 3251487 4478976 :=
  splitTwo (r:=3251487) (h:=4478976) (l11929 L) (l11930 L)


theorem branch04813 {P : Nat → Prop} (L : Laws P) : AtRow P 265503 1492992 :=
  splitThree (r:=265503) (h:=1492992) (l11865 L) (branch04811 L) (branch04812 L)


theorem branch04814 {P : Nat → Prop} (L : Laws P) : AtRow P 2256159 4478976 :=
  splitTwo (r:=2256159) (h:=4478976) (l11925 L) (l11926 L)


theorem branch04815 {P : Nat → Prop} (L : Laws P) : AtRow P 763167 1492992 :=
  splitThree (r:=763167) (h:=1492992) (l11724 L) (branch04814 L) (l11725 L)


theorem branch04816 {P : Nat → Prop} (L : Laws P) : AtRow P 4246815 4478976 :=
  splitTwo (r:=4246815) (h:=4478976) (l11934 L) (l11935 L)


theorem branch04817 {P : Nat → Prop} (L : Laws P) : AtRow P 1260831 1492992 :=
  splitThree (r:=1260831) (h:=1492992) (l11728 L) (l11867 L) (branch04816 L)


theorem branch04818 {P : Nat → Prop} (L : Laws P) : AtRow P 265503 497664 :=
  splitThree (r:=265503) (h:=497664) (branch04813 L) (branch04815 L) (branch04817 L)


theorem branch04819 {P : Nat → Prop} (L : Laws P) : AtRow P 16671 248832 :=
  splitTwo (r:=16671) (h:=248832) (branch04810 L) (branch04818 L)


theorem branch04820 {P : Nat → Prop} (L : Laws P) : AtRow P 141087 497664 :=
  splitThree (r:=141087) (h:=497664) (l11363 L) (l11367 L) (l11366 L)


theorem branch04821 {P : Nat → Prop} (L : Laws P) : AtRow P 389919 497664 :=
  splitThree (r:=389919) (h:=497664) (l11365 L) (l11364 L) (l11368 L)


theorem branch04822 {P : Nat → Prop} (L : Laws P) : AtRow P 141087 248832 :=
  splitTwo (r:=141087) (h:=248832) (branch04820 L) (branch04821 L)


theorem branch04823 {P : Nat → Prop} (L : Laws P) : AtRow P 16671 124416 :=
  splitTwo (r:=16671) (h:=124416) (branch04819 L) (branch04822 L)


theorem branch04824 {P : Nat → Prop} (L : Laws P) : AtRow P 58143 248832 :=
  splitThree (r:=58143) (h:=248832) (l10530 L) (l10531 L) (l10532 L)


theorem branch04825 {P : Nat → Prop} (L : Laws P) : AtRow P 182559 248832 :=
  splitThree (r:=182559) (h:=248832) (l10533 L) (l10534 L) (l10535 L)


theorem branch04826 {P : Nat → Prop} (L : Laws P) : AtRow P 58143 124416 :=
  splitTwo (r:=58143) (h:=124416) (branch04824 L) (branch04825 L)


theorem branch04827 {P : Nat → Prop} (L : Laws P) : AtRow P 16671 41472 :=
  splitThree (r:=16671) (h:=41472) (branch04823 L) (branch04826 L) (l04868 L)


theorem branch04828 {P : Nat → Prop} (L : Laws P) : AtRow P 30495 248832 :=
  splitThree (r:=30495) (h:=248832) (l10552 L) (l10553 L) (l10554 L)


theorem branch04829 {P : Nat → Prop} (L : Laws P) : AtRow P 154911 248832 :=
  splitThree (r:=154911) (h:=248832) (l10555 L) (l10556 L) (l10557 L)


theorem branch04830 {P : Nat → Prop} (L : Laws P) : AtRow P 30495 124416 :=
  splitTwo (r:=30495) (h:=124416) (branch04828 L) (branch04829 L)


theorem branch04831 {P : Nat → Prop} (L : Laws P) : AtRow P 113439 248832 :=
  splitThree (r:=113439) (h:=248832) (l10558 L) (l10559 L) (l10560 L)


theorem branch04832 {P : Nat → Prop} (L : Laws P) : AtRow P 237855 248832 :=
  splitThree (r:=237855) (h:=248832) (l10561 L) (l11002 L) (l10562 L)


theorem branch04833 {P : Nat → Prop} (L : Laws P) : AtRow P 113439 124416 :=
  splitTwo (r:=113439) (h:=124416) (branch04831 L) (branch04832 L)


theorem branch04834 {P : Nat → Prop} (L : Laws P) : AtRow P 30495 41472 :=
  splitThree (r:=30495) (h:=41472) (branch04830 L) (l04870 L) (branch04833 L)


theorem branch04835 {P : Nat → Prop} (L : Laws P) : AtRow P 2847 13824 :=
  splitThree (r:=2847) (h:=13824) (branch04786 L) (branch04827 L) (branch04834 L)


theorem branch04836 {P : Nat → Prop} (L : Laws P) : AtRow P 300063 746496 :=
  splitTwo (r:=300063) (h:=746496) (l11369 L) (l11370 L)


theorem branch04837 {P : Nat → Prop} (L : Laws P) : AtRow P 51231 248832 :=
  splitThree (r:=51231) (h:=248832) (l10542 L) (branch04836 L) (l10543 L)


theorem branch04838 {P : Nat → Prop} (L : Laws P) : AtRow P 673311 746496 :=
  splitTwo (r:=673311) (h:=746496) (l11371 L) (l11372 L)


theorem branch04839 {P : Nat → Prop} (L : Laws P) : AtRow P 175647 248832 :=
  splitThree (r:=175647) (h:=248832) (l10544 L) (l10545 L) (branch04838 L)


theorem branch04840 {P : Nat → Prop} (L : Laws P) : AtRow P 51231 124416 :=
  splitTwo (r:=51231) (h:=124416) (branch04837 L) (branch04839 L)


theorem branch04841 {P : Nat → Prop} (L : Laws P) : AtRow P 92703 248832 :=
  splitThree (r:=92703) (h:=248832) (l10546 L) (l10547 L) (l10548 L)


theorem branch04842 {P : Nat → Prop} (L : Laws P) : AtRow P 217119 248832 :=
  splitThree (r:=217119) (h:=248832) (l10549 L) (l10550 L) (l10551 L)


theorem branch04843 {P : Nat → Prop} (L : Laws P) : AtRow P 92703 124416 :=
  splitTwo (r:=92703) (h:=124416) (branch04841 L) (branch04842 L)


theorem branch04844 {P : Nat → Prop} (L : Laws P) : AtRow P 9759 41472 :=
  splitThree (r:=9759) (h:=41472) (l04869 L) (branch04840 L) (branch04843 L)


theorem branch04845 {P : Nat → Prop} (L : Laws P) : AtRow P 23583 41472 :=
  splitThree (r:=23583) (h:=41472) (l08230 L) (l08231 L) (l08232 L)


theorem branch04846 {P : Nat → Prop} (L : Laws P) : AtRow P 78879 124416 :=
  splitTwo (r:=78879) (h:=124416) (l09744 L) (l09745 L)


theorem branch04847 {P : Nat → Prop} (L : Laws P) : AtRow P 120351 248832 :=
  splitThree (r:=120351) (h:=248832) (l10536 L) (l10537 L) (l10538 L)


theorem branch04848 {P : Nat → Prop} (L : Laws P) : AtRow P 244767 248832 :=
  splitThree (r:=244767) (h:=248832) (l10539 L) (l10540 L) (l10541 L)


theorem branch04849 {P : Nat → Prop} (L : Laws P) : AtRow P 120351 124416 :=
  splitTwo (r:=120351) (h:=124416) (branch04847 L) (branch04848 L)


theorem branch04850 {P : Nat → Prop} (L : Laws P) : AtRow P 37407 41472 :=
  splitThree (r:=37407) (h:=41472) (l08239 L) (branch04846 L) (branch04849 L)


theorem branch04851 {P : Nat → Prop} (L : Laws P) : AtRow P 9759 13824 :=
  splitThree (r:=9759) (h:=13824) (branch04844 L) (branch04845 L) (branch04850 L)


theorem branch04852 {P : Nat → Prop} (L : Laws P) : AtRow P 2847 6912 :=
  splitTwo (r:=2847) (h:=6912) (branch04835 L) (branch04851 L)


theorem branch04853 {P : Nat → Prop} (L : Laws P) : AtRow P 6303 41472 :=
  splitThree (r:=6303) (h:=41472) (l08236 L) (l08237 L) (l08238 L)


theorem branch04854 {P : Nat → Prop} (L : Laws P) : AtRow P 20127 41472 :=
  splitThree (r:=20127) (h:=41472) (l08240 L) (l08241 L) (l04871 L)


theorem branch04855 {P : Nat → Prop} (L : Laws P) : AtRow P 33951 41472 :=
  splitThree (r:=33951) (h:=41472) (l08233 L) (l08234 L) (l08235 L)


theorem branch04856 {P : Nat → Prop} (L : Laws P) : AtRow P 6303 13824 :=
  splitThree (r:=6303) (h:=13824) (branch04853 L) (branch04854 L) (branch04855 L)


theorem branch04857 {P : Nat → Prop} (L : Laws P) : AtRow P 13215 41472 :=
  splitThree (r:=13215) (h:=41472) (l04862 L) (l04863 L) (l04864 L)


theorem branch04858 {P : Nat → Prop} (L : Laws P) : AtRow P 27039 41472 :=
  splitThree (r:=27039) (h:=41472) (l04865 L) (l04866 L) (l04867 L)


theorem branch04859 {P : Nat → Prop} (L : Laws P) : AtRow P 40863 41472 :=
  splitThree (r:=40863) (h:=41472) (l04872 L) (l04873 L) (l04874 L)


theorem branch04860 {P : Nat → Prop} (L : Laws P) : AtRow P 13215 13824 :=
  splitThree (r:=13215) (h:=13824) (branch04857 L) (branch04858 L) (branch04859 L)


theorem branch04861 {P : Nat → Prop} (L : Laws P) : AtRow P 6303 6912 :=
  splitTwo (r:=6303) (h:=6912) (branch04856 L) (branch04860 L)


theorem branch04862 {P : Nat → Prop} (L : Laws P) : AtRow P 2847 3456 :=
  splitTwo (r:=2847) (h:=3456) (branch04852 L) (branch04861 L)


theorem branch04863 {P : Nat → Prop} (L : Laws P) : AtRow P 543 1152 :=
  splitThree (r:=543) (h:=1152) (branch04764 L) (branch04784 L) (branch04862 L)


theorem branch04864 {P : Nat → Prop} (L : Laws P) : AtRow P 927 41472 :=
  splitThree (r:=927) (h:=41472) (l04960 L) (l04961 L) (l04962 L)


theorem branch04865 {P : Nat → Prop} (L : Laws P) : AtRow P 14751 41472 :=
  splitThree (r:=14751) (h:=41472) (l04968 L) (l04969 L) (l04970 L)


theorem branch04866 {P : Nat → Prop} (L : Laws P) : AtRow P 28575 41472 :=
  splitThree (r:=28575) (h:=41472) (l04974 L) (l04975 L) (l04976 L)


theorem branch04867 {P : Nat → Prop} (L : Laws P) : AtRow P 927 13824 :=
  splitThree (r:=927) (h:=13824) (branch04864 L) (branch04865 L) (branch04866 L)


theorem branch04868 {P : Nat → Prop} (L : Laws P) : AtRow P 5535 41472 :=
  splitThree (r:=5535) (h:=41472) (l04981 L) (l04982 L) (l04983 L)


theorem branch04869 {P : Nat → Prop} (L : Laws P) : AtRow P 19359 41472 :=
  splitThree (r:=19359) (h:=41472) (l04996 L) (l01494 L) (l04997 L)


theorem branch04870 {P : Nat → Prop} (L : Laws P) : AtRow P 33183 41472 :=
  splitThree (r:=33183) (h:=41472) (l04978 L) (l04979 L) (l04980 L)


theorem branch04871 {P : Nat → Prop} (L : Laws P) : AtRow P 5535 13824 :=
  splitThree (r:=5535) (h:=13824) (branch04868 L) (branch04869 L) (branch04870 L)


theorem branch04872 {P : Nat → Prop} (L : Laws P) : AtRow P 10143 41472 :=
  splitThree (r:=10143) (h:=41472) (l05032 L) (l05033 L) (l05034 L)


theorem branch04873 {P : Nat → Prop} (L : Laws P) : AtRow P 23967 41472 :=
  splitThree (r:=23967) (h:=41472) (l05023 L) (l05024 L) (l05025 L)


theorem branch04874 {P : Nat → Prop} (L : Laws P) : AtRow P 37791 41472 :=
  splitThree (r:=37791) (h:=41472) (l05029 L) (l05030 L) (l05031 L)


theorem branch04875 {P : Nat → Prop} (L : Laws P) : AtRow P 10143 13824 :=
  splitThree (r:=10143) (h:=13824) (branch04872 L) (branch04873 L) (branch04874 L)


theorem branch04876 {P : Nat → Prop} (L : Laws P) : AtRow P 927 4608 :=
  splitThree (r:=927) (h:=4608) (branch04867 L) (branch04871 L) (branch04875 L)


theorem branch04877 {P : Nat → Prop} (L : Laws P) : AtRow P 3231 41472 :=
  splitThree (r:=3231) (h:=41472) (l08415 L) (l05022 L) (l08416 L)


theorem branch04878 {P : Nat → Prop} (L : Laws P) : AtRow P 17055 41472 :=
  splitThree (r:=17055) (h:=41472) (l08425 L) (l05028 L) (l08426 L)


theorem branch04879 {P : Nat → Prop} (L : Laws P) : AtRow P 72351 124416 :=
  splitTwo (r:=72351) (h:=124416) (l09761 L) (l09762 L)


theorem branch04880 {P : Nat → Prop} (L : Laws P) : AtRow P 30879 41472 :=
  splitThree (r:=30879) (h:=41472) (l05035 L) (branch04879 L) (l08427 L)


theorem branch04881 {P : Nat → Prop} (L : Laws P) : AtRow P 3231 13824 :=
  splitThree (r:=3231) (h:=13824) (branch04877 L) (branch04878 L) (branch04880 L)


theorem branch04882 {P : Nat → Prop} (L : Laws P) : AtRow P 7839 41472 :=
  splitThree (r:=7839) (h:=41472) (l08330 L) (l08331 L) (l04973 L)


theorem branch04883 {P : Nat → Prop} (L : Laws P) : AtRow P 21663 41472 :=
  splitThree (r:=21663) (h:=41472) (l08319 L) (l04963 L) (l08320 L)


theorem branch04884 {P : Nat → Prop} (L : Laws P) : AtRow P 35487 41472 :=
  splitThree (r:=35487) (h:=41472) (l04971 L) (l04972 L) (l08329 L)


theorem branch04885 {P : Nat → Prop} (L : Laws P) : AtRow P 7839 13824 :=
  splitThree (r:=7839) (h:=13824) (branch04882 L) (branch04883 L) (branch04884 L)


theorem branch04886 {P : Nat → Prop} (L : Laws P) : AtRow P 12447 41472 :=
  splitThree (r:=12447) (h:=41472) (l08343 L) (l08344 L) (l04977 L)


theorem branch04887 {P : Nat → Prop} (L : Laws P) : AtRow P 26271 41472 :=
  splitThree (r:=26271) (h:=41472) (l04984 L) (l04985 L) (l04986 L)


theorem branch04888 {P : Nat → Prop} (L : Laws P) : AtRow P 40095 41472 :=
  splitThree (r:=40095) (h:=41472) (l08348 L) (l04998 L) (l01495 L)


theorem branch04889 {P : Nat → Prop} (L : Laws P) : AtRow P 12447 13824 :=
  splitThree (r:=12447) (h:=13824) (branch04886 L) (branch04887 L) (branch04888 L)


theorem branch04890 {P : Nat → Prop} (L : Laws P) : AtRow P 3231 4608 :=
  splitThree (r:=3231) (h:=4608) (branch04881 L) (branch04885 L) (branch04889 L)


theorem branch04891 {P : Nat → Prop} (L : Laws P) : AtRow P 927 2304 :=
  splitTwo (r:=927) (h:=2304) (branch04876 L) (branch04890 L)


theorem branch04892 {P : Nat → Prop} (L : Laws P) : AtRow P 2079 41472 :=
  splitThree (r:=2079) (h:=41472) (l08337 L) (l08338 L) (l08339 L)


theorem branch04893 {P : Nat → Prop} (L : Laws P) : AtRow P 15903 41472 :=
  splitThree (r:=15903) (h:=41472) (l04987 L) (l04988 L) (l04989 L)


theorem branch04894 {P : Nat → Prop} (L : Laws P) : AtRow P 29727 41472 :=
  splitThree (r:=29727) (h:=41472) (l04994 L) (l08347 L) (l04995 L)


theorem branch04895 {P : Nat → Prop} (L : Laws P) : AtRow P 2079 13824 :=
  splitThree (r:=2079) (h:=13824) (branch04892 L) (branch04893 L) (branch04894 L)


theorem branch04896 {P : Nat → Prop} (L : Laws P) : AtRow P 6687 41472 :=
  splitThree (r:=6687) (h:=41472) (l08421 L) (l08422 L) (l05026 L)


theorem branch04897 {P : Nat → Prop} (L : Laws P) : AtRow P 393759 746496 :=
  splitTwo (r:=393759) (h:=746496) (l11385 L) (l11386 L)


theorem branch04898 {P : Nat → Prop} (L : Laws P) : AtRow P 144927 248832 :=
  splitThree (r:=144927) (h:=248832) (l10591 L) (branch04897 L) (l11006 L)


theorem branch04899 {P : Nat → Prop} (L : Laws P) : AtRow P 20511 124416 :=
  splitTwo (r:=20511) (h:=124416) (l09763 L) (branch04898 L)


theorem branch04900 {P : Nat → Prop} (L : Laws P) : AtRow P 227871 248832 :=
  splitThree (r:=227871) (h:=248832) (l10592 L) (l10593 L) (l10594 L)


theorem branch04901 {P : Nat → Prop} (L : Laws P) : AtRow P 103455 124416 :=
  splitTwo (r:=103455) (h:=124416) (l09764 L) (branch04900 L)


theorem branch04902 {P : Nat → Prop} (L : Laws P) : AtRow P 20511 41472 :=
  splitThree (r:=20511) (h:=41472) (branch04899 L) (l05036 L) (branch04901 L)


theorem branch04903 {P : Nat → Prop} (L : Laws P) : AtRow P 34335 41472 :=
  splitThree (r:=34335) (h:=41472) (l08418 L) (l08419 L) (l08420 L)


theorem branch04904 {P : Nat → Prop} (L : Laws P) : AtRow P 6687 13824 :=
  splitThree (r:=6687) (h:=13824) (branch04896 L) (branch04902 L) (branch04903 L)


theorem branch04905 {P : Nat → Prop} (L : Laws P) : AtRow P 11295 41472 :=
  splitThree (r:=11295) (h:=41472) (l08321 L) (l08322 L) (l04964 L)


theorem branch04906 {P : Nat → Prop} (L : Laws P) : AtRow P 25119 41472 :=
  splitThree (r:=25119) (h:=41472) (l08327 L) (l04967 L) (l08328 L)


theorem branch04907 {P : Nat → Prop} (L : Laws P) : AtRow P 38943 41472 :=
  splitThree (r:=38943) (h:=41472) (l08334 L) (l08335 L) (l08336 L)


theorem branch04908 {P : Nat → Prop} (L : Laws P) : AtRow P 11295 13824 :=
  splitThree (r:=11295) (h:=13824) (branch04905 L) (branch04906 L) (branch04907 L)


theorem branch04909 {P : Nat → Prop} (L : Laws P) : AtRow P 2079 4608 :=
  splitThree (r:=2079) (h:=4608) (branch04895 L) (branch04904 L) (branch04908 L)


theorem branch04910 {P : Nat → Prop} (L : Laws P) : AtRow P 4383 41472 :=
  splitThree (r:=4383) (h:=41472) (l04966 L) (l08325 L) (l08326 L)


theorem branch04911 {P : Nat → Prop} (L : Laws P) : AtRow P 101151 124416 :=
  splitTwo (r:=101151) (h:=124416) (l09754 L) (l09755 L)


theorem branch04912 {P : Nat → Prop} (L : Laws P) : AtRow P 18207 41472 :=
  splitThree (r:=18207) (h:=41472) (l08332 L) (l08333 L) (branch04911 L)


theorem branch04913 {P : Nat → Prop} (L : Laws P) : AtRow P 32031 41472 :=
  splitThree (r:=32031) (h:=41472) (l04965 L) (l08323 L) (l08324 L)


theorem branch04914 {P : Nat → Prop} (L : Laws P) : AtRow P 4383 13824 :=
  splitThree (r:=4383) (h:=13824) (branch04910 L) (branch04912 L) (branch04913 L)


theorem branch04915 {P : Nat → Prop} (L : Laws P) : AtRow P 8991 41472 :=
  splitThree (r:=8991) (h:=41472) (l08345 L) (l04993 L) (l08346 L)


theorem branch04916 {P : Nat → Prop} (L : Laws P) : AtRow P 22815 41472 :=
  splitThree (r:=22815) (h:=41472) (l08340 L) (l08341 L) (l08342 L)


theorem branch04917 {P : Nat → Prop} (L : Laws P) : AtRow P 36639 41472 :=
  splitThree (r:=36639) (h:=41472) (l04990 L) (l04991 L) (l04992 L)


theorem branch04918 {P : Nat → Prop} (L : Laws P) : AtRow P 8991 13824 :=
  splitThree (r:=8991) (h:=13824) (branch04915 L) (branch04916 L) (branch04917 L)


theorem branch04919 {P : Nat → Prop} (L : Laws P) : AtRow P 55071 124416 :=
  splitTwo (r:=55071) (h:=124416) (l09757 L) (l09758 L)


theorem branch04920 {P : Nat → Prop} (L : Laws P) : AtRow P 96543 124416 :=
  splitTwo (r:=96543) (h:=124416) (l09759 L) (l09760 L)


theorem branch04921 {P : Nat → Prop} (L : Laws P) : AtRow P 13599 41472 :=
  splitThree (r:=13599) (h:=41472) (l08417 L) (branch04919 L) (branch04920 L)


theorem branch04922 {P : Nat → Prop} (L : Laws P) : AtRow P 27423 41472 :=
  splitThree (r:=27423) (h:=41472) (l05027 L) (l08423 L) (l08424 L)


theorem branch04923 {P : Nat → Prop} (L : Laws P) : AtRow P 41247 124416 :=
  splitTwo (r:=41247) (h:=124416) (l09765 L) (l09766 L)


theorem branch04924 {P : Nat → Prop} (L : Laws P) : AtRow P 82719 124416 :=
  splitTwo (r:=82719) (h:=124416) (l09767 L) (l09768 L)


theorem branch04925 {P : Nat → Prop} (L : Laws P) : AtRow P 41247 41472 :=
  splitThree (r:=41247) (h:=41472) (branch04923 L) (branch04924 L) (l05037 L)


theorem branch04926 {P : Nat → Prop} (L : Laws P) : AtRow P 13599 13824 :=
  splitThree (r:=13599) (h:=13824) (branch04921 L) (branch04922 L) (branch04925 L)


theorem branch04927 {P : Nat → Prop} (L : Laws P) : AtRow P 4383 4608 :=
  splitThree (r:=4383) (h:=4608) (branch04914 L) (branch04918 L) (branch04926 L)


theorem branch04928 {P : Nat → Prop} (L : Laws P) : AtRow P 2079 2304 :=
  splitTwo (r:=2079) (h:=2304) (branch04909 L) (branch04927 L)


theorem branch04929 {P : Nat → Prop} (L : Laws P) : AtRow P 927 1152 :=
  splitTwo (r:=927) (h:=1152) (branch04891 L) (branch04928 L)


theorem branch04930 {P : Nat → Prop} (L : Laws P) : AtRow P 159 384 :=
  splitThree (r:=159) (h:=384) (branch04726 L) (branch04863 L) (branch04929 L)


theorem branch04931 {P : Nat → Prop} (L : Laws P) : AtRow P 351 1152 :=
  splitThree (r:=351) (h:=1152) (l00174 L) (l00175 L) (l00173 L)


theorem branch04932 {P : Nat → Prop} (L : Laws P) : AtRow P 735 1152 :=
  splitThree (r:=735) (h:=1152) (l00162 L) (l00160 L) (l00161 L)


theorem branch04933 {P : Nat → Prop} (L : Laws P) : AtRow P 1119 1152 :=
  splitThree (r:=1119) (h:=1152) (l00170 L) (l00171 L) (l00172 L)


theorem branch04934 {P : Nat → Prop} (L : Laws P) : AtRow P 351 384 :=
  splitThree (r:=351) (h:=384) (branch04931 L) (branch04932 L) (branch04933 L)


theorem branch04935 {P : Nat → Prop} (L : Laws P) : AtRow P 159 192 :=
  splitTwo (r:=159) (h:=192) (branch04930 L) (branch04934 L)


theorem branch04936 {P : Nat → Prop} (L : Laws P) : AtRow P 63 96 :=
  splitTwo (r:=63) (h:=96) (branch04655 L) (branch04935 L)


theorem branch04937 {P : Nat → Prop} (L : Laws P) : AtRow P 15 48 :=
  splitTwo (r:=15) (h:=48) (branch04383 L) (branch04936 L)


theorem branch04938 {P : Nat → Prop} (L : Laws P) : AtRow P 39 41472 :=
  splitThree (r:=39) (h:=41472) (l04598 L) (l04599 L) (l04600 L)


theorem branch04939 {P : Nat → Prop} (L : Laws P) : AtRow P 13863 41472 :=
  splitThree (r:=13863) (h:=41472) (l08077 L) (l01451 L) (l08078 L)


theorem branch04940 {P : Nat → Prop} (L : Laws P) : AtRow P 27687 41472 :=
  splitThree (r:=27687) (h:=41472) (l08085 L) (l08086 L) (l08087 L)


theorem branch04941 {P : Nat → Prop} (L : Laws P) : AtRow P 39 13824 :=
  splitThree (r:=39) (h:=13824) (branch04938 L) (branch04939 L) (branch04940 L)


theorem branch04942 {P : Nat → Prop} (L : Laws P) : AtRow P 6951 41472 :=
  splitThree (r:=6951) (h:=41472) (l08082 L) (l08083 L) (l08084 L)


theorem branch04943 {P : Nat → Prop} (L : Laws P) : AtRow P 20775 41472 :=
  splitThree (r:=20775) (h:=41472) (l04601 L) (l04602 L) (l04603 L)


theorem branch04944 {P : Nat → Prop} (L : Laws P) : AtRow P 34599 41472 :=
  splitThree (r:=34599) (h:=41472) (l08079 L) (l08080 L) (l08081 L)


theorem branch04945 {P : Nat → Prop} (L : Laws P) : AtRow P 6951 13824 :=
  splitThree (r:=6951) (h:=13824) (branch04942 L) (branch04943 L) (branch04944 L)


theorem branch04946 {P : Nat → Prop} (L : Laws P) : AtRow P 39 6912 :=
  splitTwo (r:=39) (h:=6912) (branch04941 L) (branch04945 L)


theorem branch04947 {P : Nat → Prop} (L : Laws P) : AtRow P 3495 41472 :=
  splitThree (r:=3495) (h:=41472) (l04607 L) (l04608 L) (l04609 L)


theorem branch04948 {P : Nat → Prop} (L : Laws P) : AtRow P 17319 41472 :=
  splitThree (r:=17319) (h:=41472) (l04610 L) (l04611 L) (l04612 L)


theorem branch04949 {P : Nat → Prop} (L : Laws P) : AtRow P 31143 41472 :=
  splitThree (r:=31143) (h:=41472) (l04604 L) (l04605 L) (l04606 L)


theorem branch04950 {P : Nat → Prop} (L : Laws P) : AtRow P 3495 13824 :=
  splitThree (r:=3495) (h:=13824) (branch04947 L) (branch04948 L) (branch04949 L)


theorem branch04951 {P : Nat → Prop} (L : Laws P) : AtRow P 10407 41472 :=
  splitThree (r:=10407) (h:=41472) (l08072 L) (l08073 L) (l01450 L)


theorem branch04952 {P : Nat → Prop} (L : Laws P) : AtRow P 24231 41472 :=
  splitThree (r:=24231) (h:=41472) (l08074 L) (l08075 L) (l08076 L)


theorem branch04953 {P : Nat → Prop} (L : Laws P) : AtRow P 38055 41472 :=
  splitThree (r:=38055) (h:=41472) (l08088 L) (l08089 L) (l04613 L)


theorem branch04954 {P : Nat → Prop} (L : Laws P) : AtRow P 10407 13824 :=
  splitThree (r:=10407) (h:=13824) (branch04951 L) (branch04952 L) (branch04953 L)


theorem branch04955 {P : Nat → Prop} (L : Laws P) : AtRow P 3495 6912 :=
  splitTwo (r:=3495) (h:=6912) (branch04950 L) (branch04954 L)


theorem branch04956 {P : Nat → Prop} (L : Laws P) : AtRow P 39 3456 :=
  splitTwo (r:=39) (h:=3456) (branch04946 L) (branch04955 L)


theorem branch04957 {P : Nat → Prop} (L : Laws P) : AtRow P 1191 41472 :=
  splitThree (r:=1191) (h:=41472) (l08120 L) (l08121 L) (l08122 L)


theorem branch04958 {P : Nat → Prop} (L : Laws P) : AtRow P 15015 41472 :=
  splitThree (r:=15015) (h:=41472) (l08128 L) (l08129 L) (l04665 L)


theorem branch04959 {P : Nat → Prop} (L : Laws P) : AtRow P 28839 41472 :=
  splitThree (r:=28839) (h:=41472) (l04672 L) (l04673 L) (l04674 L)


theorem branch04960 {P : Nat → Prop} (L : Laws P) : AtRow P 1191 13824 :=
  splitThree (r:=1191) (h:=13824) (branch04957 L) (branch04958 L) (branch04959 L)


theorem branch04961 {P : Nat → Prop} (L : Laws P) : AtRow P 8103 41472 :=
  splitThree (r:=8103) (h:=41472) (l04669 L) (l04670 L) (l04671 L)


theorem branch04962 {P : Nat → Prop} (L : Laws P) : AtRow P 21927 41472 :=
  splitThree (r:=21927) (h:=41472) (l04658 L) (l04659 L) (l04660 L)


theorem branch04963 {P : Nat → Prop} (L : Laws P) : AtRow P 35751 41472 :=
  splitThree (r:=35751) (h:=41472) (l04666 L) (l04667 L) (l04668 L)


theorem branch04964 {P : Nat → Prop} (L : Laws P) : AtRow P 8103 13824 :=
  splitThree (r:=8103) (h:=13824) (branch04961 L) (branch04962 L) (branch04963 L)


theorem branch04965 {P : Nat → Prop} (L : Laws P) : AtRow P 1191 6912 :=
  splitTwo (r:=1191) (h:=6912) (branch04960 L) (branch04964 L)


theorem branch04966 {P : Nat → Prop} (L : Laws P) : AtRow P 4647 41472 :=
  splitThree (r:=4647) (h:=41472) (l04663 L) (l08125 L) (l08126 L)


theorem branch04967 {P : Nat → Prop} (L : Laws P) : AtRow P 18471 41472 :=
  splitThree (r:=18471) (h:=41472) (l04675 L) (l04676 L) (l04677 L)


theorem branch04968 {P : Nat → Prop} (L : Laws P) : AtRow P 73767 124416 :=
  splitTwo (r:=73767) (h:=124416) (l09694 L) (l09695 L)


theorem branch04969 {P : Nat → Prop} (L : Laws P) : AtRow P 32295 41472 :=
  splitThree (r:=32295) (h:=41472) (l08124 L) (branch04968 L) (l04662 L)


theorem branch04970 {P : Nat → Prop} (L : Laws P) : AtRow P 4647 13824 :=
  splitThree (r:=4647) (h:=13824) (branch04966 L) (branch04967 L) (branch04969 L)


theorem branch04971 {P : Nat → Prop} (L : Laws P) : AtRow P 11559 248832 :=
  splitThree (r:=11559) (h:=248832) (l10479 L) (l10988 L) (l10480 L)


theorem branch04972 {P : Nat → Prop} (L : Laws P) : AtRow P 11559 124416 :=
  splitTwo (r:=11559) (h:=124416) (branch04971 L) (l09693 L)


theorem branch04973 {P : Nat → Prop} (L : Laws P) : AtRow P 11559 41472 :=
  splitThree (r:=11559) (h:=41472) (branch04972 L) (l04661 L) (l08123 L)


theorem branch04974 {P : Nat → Prop} (L : Laws P) : AtRow P 149799 248832 :=
  splitThree (r:=149799) (h:=248832) (l10989 L) (l10481 L) (l10990 L)


theorem branch04975 {P : Nat → Prop} (L : Laws P) : AtRow P 25383 124416 :=
  splitTwo (r:=25383) (h:=124416) (l09696 L) (branch04974 L)


theorem branch04976 {P : Nat → Prop} (L : Laws P) : AtRow P 25383 41472 :=
  splitThree (r:=25383) (h:=41472) (branch04975 L) (l04664 L) (l08127 L)


theorem branch04977 {P : Nat → Prop} (L : Laws P) : AtRow P 39207 41472 :=
  splitThree (r:=39207) (h:=41472) (l04678 L) (l04679 L) (l04680 L)


theorem branch04978 {P : Nat → Prop} (L : Laws P) : AtRow P 11559 13824 :=
  splitThree (r:=11559) (h:=13824) (branch04973 L) (branch04976 L) (branch04977 L)


theorem branch04979 {P : Nat → Prop} (L : Laws P) : AtRow P 4647 6912 :=
  splitTwo (r:=4647) (h:=6912) (branch04970 L) (branch04978 L)


theorem branch04980 {P : Nat → Prop} (L : Laws P) : AtRow P 1191 3456 :=
  splitTwo (r:=1191) (h:=3456) (branch04965 L) (branch04979 L)


theorem branch04981 {P : Nat → Prop} (L : Laws P) : AtRow P 5799 41472 :=
  splitThree (r:=5799) (h:=41472) (l04715 L) (l01462 L) (l04716 L)


theorem branch04982 {P : Nat → Prop} (L : Laws P) : AtRow P 26535 41472 :=
  splitThree (r:=26535) (h:=41472) (l04717 L) (l04718 L) (l01463 L)


theorem branch04983 {P : Nat → Prop} (L : Laws P) : AtRow P 5799 20736 :=
  splitTwo (r:=5799) (h:=20736) (branch04981 L) (branch04982 L)


theorem branch04984 {P : Nat → Prop} (L : Laws P) : AtRow P 57639 248832 :=
  splitThree (r:=57639) (h:=248832) (l10491 L) (l10492 L) (l10493 L)


theorem branch04985 {P : Nat → Prop} (L : Laws P) : AtRow P 57639 124416 :=
  splitTwo (r:=57639) (h:=124416) (branch04984 L) (l09702 L)


theorem branch04986 {P : Nat → Prop} (L : Laws P) : AtRow P 223527 248832 :=
  splitThree (r:=223527) (h:=248832) (l10494 L) (l10495 L) (l10496 L)


theorem branch04987 {P : Nat → Prop} (L : Laws P) : AtRow P 99111 124416 :=
  splitTwo (r:=99111) (h:=124416) (l09703 L) (branch04986 L)


theorem branch04988 {P : Nat → Prop} (L : Laws P) : AtRow P 16167 41472 :=
  splitThree (r:=16167) (h:=41472) (l01464 L) (branch04985 L) (branch04987 L)


theorem branch04989 {P : Nat → Prop} (L : Laws P) : AtRow P 36903 41472 :=
  splitThree (r:=36903) (h:=41472) (l01465 L) (l01466 L) (l04719 L)


theorem branch04990 {P : Nat → Prop} (L : Laws P) : AtRow P 16167 20736 :=
  splitTwo (r:=16167) (h:=20736) (branch04988 L) (branch04989 L)


theorem branch04991 {P : Nat → Prop} (L : Laws P) : AtRow P 5799 10368 :=
  splitTwo (r:=5799) (h:=10368) (branch04983 L) (branch04990 L)


theorem branch04992 {P : Nat → Prop} (L : Laws P) : AtRow P 9255 41472 :=
  splitThree (r:=9255) (h:=41472) (l04720 L) (l04721 L) (l04722 L)


theorem branch04993 {P : Nat → Prop} (L : Laws P) : AtRow P 29991 41472 :=
  splitThree (r:=29991) (h:=41472) (l04723 L) (l04724 L) (l04725 L)


theorem branch04994 {P : Nat → Prop} (L : Laws P) : AtRow P 9255 20736 :=
  splitTwo (r:=9255) (h:=20736) (branch04992 L) (branch04993 L)


theorem branch04995 {P : Nat → Prop} (L : Laws P) : AtRow P 19623 41472 :=
  splitThree (r:=19623) (h:=41472) (l04726 L) (l04727 L) (l01467 L)


theorem branch04996 {P : Nat → Prop} (L : Laws P) : AtRow P 40359 41472 :=
  splitThree (r:=40359) (h:=41472) (l04728 L) (l04729 L) (l04730 L)


theorem branch04997 {P : Nat → Prop} (L : Laws P) : AtRow P 19623 20736 :=
  splitTwo (r:=19623) (h:=20736) (branch04995 L) (branch04996 L)


theorem branch04998 {P : Nat → Prop} (L : Laws P) : AtRow P 9255 10368 :=
  splitTwo (r:=9255) (h:=10368) (branch04994 L) (branch04997 L)


theorem branch04999 {P : Nat → Prop} (L : Laws P) : AtRow P 2343 3456 :=
  splitThree (r:=2343) (h:=3456) (l00266 L) (branch04991 L) (branch04998 L)


theorem branch05000 {P : Nat → Prop} (L : Laws P) : AtRow P 39 1152 :=
  splitThree (r:=39) (h:=1152) (branch04956 L) (branch04980 L) (branch04999 L)


theorem branch05001 {P : Nat → Prop} (L : Laws P) : AtRow P 423 41472 :=
  splitThree (r:=423) (h:=41472) (l05201 L) (l05202 L) (l05203 L)


theorem branch05002 {P : Nat → Prop} (L : Laws P) : AtRow P 14247 41472 :=
  splitThree (r:=14247) (h:=41472) (l05208 L) (l05209 L) (l05210 L)


theorem branch05003 {P : Nat → Prop} (L : Laws P) : AtRow P 28071 41472 :=
  splitThree (r:=28071) (h:=41472) (l05211 L) (l05212 L) (l05213 L)


theorem branch05004 {P : Nat → Prop} (L : Laws P) : AtRow P 423 13824 :=
  splitThree (r:=423) (h:=13824) (branch05001 L) (branch05002 L) (branch05003 L)


theorem branch05005 {P : Nat → Prop} (L : Laws P) : AtRow P 5031 41472 :=
  splitThree (r:=5031) (h:=41472) (l05264 L) (l05265 L) (l05266 L)


theorem branch05006 {P : Nat → Prop} (L : Laws P) : AtRow P 18855 41472 :=
  splitThree (r:=18855) (h:=41472) (l05271 L) (l05272 L) (l05273 L)


theorem branch05007 {P : Nat → Prop} (L : Laws P) : AtRow P 32679 41472 :=
  splitThree (r:=32679) (h:=41472) (l05261 L) (l05262 L) (l05263 L)


theorem branch05008 {P : Nat → Prop} (L : Laws P) : AtRow P 5031 13824 :=
  splitThree (r:=5031) (h:=13824) (branch05005 L) (branch05006 L) (branch05007 L)


theorem branch05009 {P : Nat → Prop} (L : Laws P) : AtRow P 9639 41472 :=
  splitThree (r:=9639) (h:=41472) (l05196 L) (l01500 L) (l05197 L)


theorem branch05010 {P : Nat → Prop} (L : Laws P) : AtRow P 23463 41472 :=
  splitThree (r:=23463) (h:=41472) (l05184 L) (l05185 L) (l05186 L)


theorem branch05011 {P : Nat → Prop} (L : Laws P) : AtRow P 37287 41472 :=
  splitThree (r:=37287) (h:=41472) (l05193 L) (l05194 L) (l05195 L)


theorem branch05012 {P : Nat → Prop} (L : Laws P) : AtRow P 9639 13824 :=
  splitThree (r:=9639) (h:=13824) (branch05009 L) (branch05010 L) (branch05011 L)


theorem branch05013 {P : Nat → Prop} (L : Laws P) : AtRow P 423 4608 :=
  splitThree (r:=423) (h:=4608) (branch05004 L) (branch05008 L) (branch05012 L)


theorem branch05014 {P : Nat → Prop} (L : Laws P) : AtRow P 2727 13824 :=
  splitThree (r:=2727) (h:=13824) (l01128 L) (l01129 L) (l01130 L)


theorem branch05015 {P : Nat → Prop} (L : Laws P) : AtRow P 7335 41472 :=
  splitThree (r:=7335) (h:=41472) (l08558 L) (l08559 L) (l08560 L)


theorem branch05016 {P : Nat → Prop} (L : Laws P) : AtRow P 21159 41472 :=
  splitThree (r:=21159) (h:=41472) (l05204 L) (l08544 L) (l08545 L)


theorem branch05017 {P : Nat → Prop} (L : Laws P) : AtRow P 34983 41472 :=
  splitThree (r:=34983) (h:=41472) (l08555 L) (l08556 L) (l08557 L)


theorem branch05018 {P : Nat → Prop} (L : Laws P) : AtRow P 7335 13824 :=
  splitThree (r:=7335) (h:=13824) (branch05015 L) (branch05016 L) (branch05017 L)


theorem branch05019 {P : Nat → Prop} (L : Laws P) : AtRow P 11943 41472 :=
  splitThree (r:=11943) (h:=41472) (l08613 L) (l08614 L) (l05260 L)


theorem branch05020 {P : Nat → Prop} (L : Laws P) : AtRow P 25767 41472 :=
  splitThree (r:=25767) (h:=41472) (l05267 L) (l08615 L) (l08616 L)


theorem branch05021 {P : Nat → Prop} (L : Laws P) : AtRow P 39591 41472 :=
  splitThree (r:=39591) (h:=41472) (l05274 L) (l08626 L) (l08627 L)


theorem branch05022 {P : Nat → Prop} (L : Laws P) : AtRow P 11943 13824 :=
  splitThree (r:=11943) (h:=13824) (branch05019 L) (branch05020 L) (branch05021 L)


theorem branch05023 {P : Nat → Prop} (L : Laws P) : AtRow P 2727 4608 :=
  splitThree (r:=2727) (h:=4608) (branch05014 L) (branch05018 L) (branch05022 L)


theorem branch05024 {P : Nat → Prop} (L : Laws P) : AtRow P 423 2304 :=
  splitTwo (r:=423) (h:=2304) (branch05013 L) (branch05023 L)


theorem branch05025 {P : Nat → Prop} (L : Laws P) : AtRow P 1575 41472 :=
  splitThree (r:=1575) (h:=41472) (l05257 L) (l05258 L) (l05259 L)


theorem branch05026 {P : Nat → Prop} (L : Laws P) : AtRow P 15399 41472 :=
  splitThree (r:=15399) (h:=41472) (l08617 L) (l05268 L) (l05269 L)


theorem branch05027 {P : Nat → Prop} (L : Laws P) : AtRow P 29223 41472 :=
  splitThree (r:=29223) (h:=41472) (l08623 L) (l08624 L) (l08625 L)


theorem branch05028 {P : Nat → Prop} (L : Laws P) : AtRow P 1575 13824 :=
  splitThree (r:=1575) (h:=13824) (branch05025 L) (branch05026 L) (branch05027 L)


theorem branch05029 {P : Nat → Prop} (L : Laws P) : AtRow P 6183 41472 :=
  splitThree (r:=6183) (h:=41472) (l05187 L) (l05188 L) (l05189 L)


theorem branch05030 {P : Nat → Prop} (L : Laws P) : AtRow P 20007 41472 :=
  splitThree (r:=20007) (h:=41472) (l01501 L) (l05198 L) (l05199 L)


theorem branch05031 {P : Nat → Prop} (L : Laws P) : AtRow P 33831 41472 :=
  splitThree (r:=33831) (h:=41472) (l08540 L) (l08541 L) (l08542 L)


theorem branch05032 {P : Nat → Prop} (L : Laws P) : AtRow P 6183 13824 :=
  splitThree (r:=6183) (h:=13824) (branch05029 L) (branch05030 L) (branch05031 L)


theorem branch05033 {P : Nat → Prop} (L : Laws P) : AtRow P 10791 41472 :=
  splitThree (r:=10791) (h:=41472) (l08546 L) (l05205 L) (l08547 L)


theorem branch05034 {P : Nat → Prop} (L : Laws P) : AtRow P 24615 41472 :=
  splitThree (r:=24615) (h:=41472) (l08553 L) (l08554 L) (l05207 L)


theorem branch05035 {P : Nat → Prop} (L : Laws P) : AtRow P 38439 41472 :=
  splitThree (r:=38439) (h:=41472) (l08564 L) (l08565 L) (l08566 L)


theorem branch05036 {P : Nat → Prop} (L : Laws P) : AtRow P 10791 13824 :=
  splitThree (r:=10791) (h:=13824) (branch05033 L) (branch05034 L) (branch05035 L)


theorem branch05037 {P : Nat → Prop} (L : Laws P) : AtRow P 1575 4608 :=
  splitThree (r:=1575) (h:=4608) (branch05028 L) (branch05032 L) (branch05036 L)


theorem branch05038 {P : Nat → Prop} (L : Laws P) : AtRow P 3879 41472 :=
  splitThree (r:=3879) (h:=41472) (l08550 L) (l08551 L) (l08552 L)


theorem branch05039 {P : Nat → Prop} (L : Laws P) : AtRow P 17703 41472 :=
  splitThree (r:=17703) (h:=41472) (l08561 L) (l08562 L) (l08563 L)


theorem branch05040 {P : Nat → Prop} (L : Laws P) : AtRow P 31527 41472 :=
  splitThree (r:=31527) (h:=41472) (l08548 L) (l08549 L) (l05206 L)


theorem branch05041 {P : Nat → Prop} (L : Laws P) : AtRow P 3879 13824 :=
  splitThree (r:=3879) (h:=13824) (branch05038 L) (branch05039 L) (branch05040 L)


theorem branch05042 {P : Nat → Prop} (L : Laws P) : AtRow P 8487 41472 :=
  splitThree (r:=8487) (h:=41472) (l08620 L) (l08621 L) (l08622 L)


theorem branch05043 {P : Nat → Prop} (L : Laws P) : AtRow P 22311 41472 :=
  splitThree (r:=22311) (h:=41472) (l08610 L) (l08611 L) (l08612 L)


theorem branch05044 {P : Nat → Prop} (L : Laws P) : AtRow P 36135 41472 :=
  splitThree (r:=36135) (h:=41472) (l08618 L) (l08619 L) (l05270 L)


theorem branch05045 {P : Nat → Prop} (L : Laws P) : AtRow P 8487 13824 :=
  splitThree (r:=8487) (h:=13824) (branch05042 L) (branch05043 L) (branch05044 L)


theorem branch05046 {P : Nat → Prop} (L : Laws P) : AtRow P 54567 124416 :=
  splitTwo (r:=54567) (h:=124416) (l09769 L) (l09770 L)


theorem branch05047 {P : Nat → Prop} (L : Laws P) : AtRow P 13095 41472 :=
  splitThree (r:=13095) (h:=41472) (l08538 L) (branch05046 L) (l08539 L)


theorem branch05048 {P : Nat → Prop} (L : Laws P) : AtRow P 26919 41472 :=
  splitThree (r:=26919) (h:=41472) (l05190 L) (l05191 L) (l05192 L)


theorem branch05049 {P : Nat → Prop} (L : Laws P) : AtRow P 40743 41472 :=
  splitThree (r:=40743) (h:=41472) (l05200 L) (l01502 L) (l08543 L)


theorem branch05050 {P : Nat → Prop} (L : Laws P) : AtRow P 13095 13824 :=
  splitThree (r:=13095) (h:=13824) (branch05047 L) (branch05048 L) (branch05049 L)


theorem branch05051 {P : Nat → Prop} (L : Laws P) : AtRow P 3879 4608 :=
  splitThree (r:=3879) (h:=4608) (branch05041 L) (branch05045 L) (branch05050 L)


theorem branch05052 {P : Nat → Prop} (L : Laws P) : AtRow P 1575 2304 :=
  splitTwo (r:=1575) (h:=2304) (branch05037 L) (branch05051 L)


theorem branch05053 {P : Nat → Prop} (L : Laws P) : AtRow P 423 1152 :=
  splitTwo (r:=423) (h:=1152) (branch05024 L) (branch05052 L)


theorem branch05054 {P : Nat → Prop} (L : Laws P) : AtRow P 807 41472 :=
  splitThree (r:=807) (h:=41472) (l04552 L) (l08036 L) (l08037 L)


theorem branch05055 {P : Nat → Prop} (L : Laws P) : AtRow P 14631 41472 :=
  splitThree (r:=14631) (h:=41472) (l08044 L) (l08045 L) (l04562 L)


theorem branch05056 {P : Nat → Prop} (L : Laws P) : AtRow P 28455 82944 :=
  splitThree (r:=28455) (h:=82944) (l09661 L) (l09663 L) (l09662 L)


theorem branch05057 {P : Nat → Prop} (L : Laws P) : AtRow P 69927 248832 :=
  splitThree (r:=69927) (h:=248832) (l10441 L) (l10442 L) (l10443 L)


theorem branch05058 {P : Nat → Prop} (L : Laws P) : AtRow P 152871 248832 :=
  splitThree (r:=152871) (h:=248832) (l10438 L) (l10439 L) (l10440 L)


theorem branch05059 {P : Nat → Prop} (L : Laws P) : AtRow P 235815 248832 :=
  splitThree (r:=235815) (h:=248832) (l10444 L) (l10445 L) (l10446 L)


theorem branch05060 {P : Nat → Prop} (L : Laws P) : AtRow P 69927 82944 :=
  splitThree (r:=69927) (h:=82944) (branch05057 L) (branch05058 L) (branch05059 L)


theorem branch05061 {P : Nat → Prop} (L : Laws P) : AtRow P 28455 41472 :=
  splitTwo (r:=28455) (h:=41472) (branch05056 L) (branch05060 L)


theorem branch05062 {P : Nat → Prop} (L : Laws P) : AtRow P 807 13824 :=
  splitThree (r:=807) (h:=13824) (branch05054 L) (branch05055 L) (branch05061 L)


theorem branch05063 {P : Nat → Prop} (L : Laws P) : AtRow P 7719 248832 :=
  splitThree (r:=7719) (h:=248832) (l10431 L) (l10432 L) (l10975 L)


theorem branch05064 {P : Nat → Prop} (L : Laws P) : AtRow P 132135 248832 :=
  splitThree (r:=132135) (h:=248832) (l10976 L) (l10433 L) (l10434 L)


theorem branch05065 {P : Nat → Prop} (L : Laws P) : AtRow P 7719 124416 :=
  splitTwo (r:=7719) (h:=124416) (branch05063 L) (branch05064 L)


theorem branch05066 {P : Nat → Prop} (L : Laws P) : AtRow P 49191 248832 :=
  splitThree (r:=49191) (h:=248832) (l10435 L) (l10436 L) (l10437 L)


theorem branch05067 {P : Nat → Prop} (L : Laws P) : AtRow P 49191 124416 :=
  splitTwo (r:=49191) (h:=124416) (branch05066 L) (l09660 L)


theorem branch05068 {P : Nat → Prop} (L : Laws P) : AtRow P 7719 41472 :=
  splitThree (r:=7719) (h:=41472) (branch05065 L) (branch05067 L) (l08048 L)


theorem branch05069 {P : Nat → Prop} (L : Laws P) : AtRow P 21543 41472 :=
  splitThree (r:=21543) (h:=41472) (l08038 L) (l04553 L) (l08039 L)


theorem branch05070 {P : Nat → Prop} (L : Laws P) : AtRow P 35367 41472 :=
  splitThree (r:=35367) (h:=41472) (l04563 L) (l08046 L) (l08047 L)


theorem branch05071 {P : Nat → Prop} (L : Laws P) : AtRow P 7719 13824 :=
  splitThree (r:=7719) (h:=13824) (branch05068 L) (branch05069 L) (branch05070 L)


theorem branch05072 {P : Nat → Prop} (L : Laws P) : AtRow P 807 6912 :=
  splitTwo (r:=807) (h:=6912) (branch05062 L) (branch05071 L)


theorem branch05073 {P : Nat → Prop} (L : Laws P) : AtRow P 4263 41472 :=
  splitThree (r:=4263) (h:=41472) (l04558 L) (l08042 L) (l08043 L)


theorem branch05074 {P : Nat → Prop} (L : Laws P) : AtRow P 18087 248832 :=
  splitThree (r:=18087) (h:=248832) (l10447 L) (l10977 L) (l10448 L)


theorem branch05075 {P : Nat → Prop} (L : Laws P) : AtRow P 101031 248832 :=
  splitThree (r:=101031) (h:=248832) (l10452 L) (l10978 L) (l10453 L)


theorem branch05076 {P : Nat → Prop} (L : Laws P) : AtRow P 183975 248832 :=
  splitThree (r:=183975) (h:=248832) (l10449 L) (l10450 L) (l10451 L)


theorem branch05077 {P : Nat → Prop} (L : Laws P) : AtRow P 18087 82944 :=
  splitThree (r:=18087) (h:=82944) (branch05074 L) (branch05075 L) (branch05076 L)


theorem branch05078 {P : Nat → Prop} (L : Laws P) : AtRow P 59559 82944 :=
  splitThree (r:=59559) (h:=82944) (l09665 L) (l09664 L) (l09666 L)


theorem branch05079 {P : Nat → Prop} (L : Laws P) : AtRow P 18087 41472 :=
  splitTwo (r:=18087) (h:=41472) (branch05077 L) (branch05078 L)


theorem branch05080 {P : Nat → Prop} (L : Laws P) : AtRow P 31911 41472 :=
  splitThree (r:=31911) (h:=41472) (l04557 L) (l08040 L) (l08041 L)


theorem branch05081 {P : Nat → Prop} (L : Laws P) : AtRow P 4263 13824 :=
  splitThree (r:=4263) (h:=13824) (branch05073 L) (branch05079 L) (branch05080 L)


theorem branch05082 {P : Nat → Prop} (L : Laws P) : AtRow P 11175 41472 :=
  splitThree (r:=11175) (h:=41472) (l04554 L) (l04555 L) (l04556 L)


theorem branch05083 {P : Nat → Prop} (L : Laws P) : AtRow P 24999 41472 :=
  splitThree (r:=24999) (h:=41472) (l04559 L) (l04560 L) (l04561 L)


theorem branch05084 {P : Nat → Prop} (L : Laws P) : AtRow P 38823 41472 :=
  splitThree (r:=38823) (h:=41472) (l04564 L) (l04565 L) (l04566 L)


theorem branch05085 {P : Nat → Prop} (L : Laws P) : AtRow P 11175 13824 :=
  splitThree (r:=11175) (h:=13824) (branch05082 L) (branch05083 L) (branch05084 L)


theorem branch05086 {P : Nat → Prop} (L : Laws P) : AtRow P 4263 6912 :=
  splitTwo (r:=4263) (h:=6912) (branch05081 L) (branch05085 L)


theorem branch05087 {P : Nat → Prop} (L : Laws P) : AtRow P 807 3456 :=
  splitTwo (r:=807) (h:=3456) (branch05072 L) (branch05086 L)


theorem branch05088 {P : Nat → Prop} (L : Laws P) : AtRow P 1959 41472 :=
  splitThree (r:=1959) (h:=41472) (l04484 L) (l04485 L) (l04486 L)


theorem branch05089 {P : Nat → Prop} (L : Laws P) : AtRow P 15783 41472 :=
  splitThree (r:=15783) (h:=41472) (l04489 L) (l04490 L) (l04491 L)


theorem branch05090 {P : Nat → Prop} (L : Laws P) : AtRow P 29607 41472 :=
  splitThree (r:=29607) (h:=41472) (l04495 L) (l04496 L) (l04497 L)


theorem branch05091 {P : Nat → Prop} (L : Laws P) : AtRow P 1959 13824 :=
  splitThree (r:=1959) (h:=13824) (branch05088 L) (branch05089 L) (branch05090 L)


theorem branch05092 {P : Nat → Prop} (L : Laws P) : AtRow P 8871 41472 :=
  splitThree (r:=8871) (h:=41472) (l04493 L) (l08015 L) (l04494 L)


theorem branch05093 {P : Nat → Prop} (L : Laws P) : AtRow P 22695 41472 :=
  splitThree (r:=22695) (h:=41472) (l08002 L) (l08003 L) (l08004 L)


theorem branch05094 {P : Nat → Prop} (L : Laws P) : AtRow P 77991 124416 :=
  splitTwo (r:=77991) (h:=124416) (l09649 L) (l09650 L)


theorem branch05095 {P : Nat → Prop} (L : Laws P) : AtRow P 36519 41472 :=
  splitThree (r:=36519) (h:=41472) (l08014 L) (branch05094 L) (l04492 L)


theorem branch05096 {P : Nat → Prop} (L : Laws P) : AtRow P 8871 13824 :=
  splitThree (r:=8871) (h:=13824) (branch05092 L) (branch05093 L) (branch05095 L)


theorem branch05097 {P : Nat → Prop} (L : Laws P) : AtRow P 1959 6912 :=
  splitTwo (r:=1959) (h:=6912) (branch05091 L) (branch05096 L)


theorem branch05098 {P : Nat → Prop} (L : Laws P) : AtRow P 5415 41472 :=
  splitThree (r:=5415) (h:=41472) (l04487 L) (l08010 L) (l08011 L)


theorem branch05099 {P : Nat → Prop} (L : Laws P) : AtRow P 19239 41472 :=
  splitThree (r:=19239) (h:=41472) (l08016 L) (l04498 L) (l04499 L)


theorem branch05100 {P : Nat → Prop} (L : Laws P) : AtRow P 33063 41472 :=
  splitThree (r:=33063) (h:=41472) (l08007 L) (l08008 L) (l08009 L)


theorem branch05101 {P : Nat → Prop} (L : Laws P) : AtRow P 5415 13824 :=
  splitThree (r:=5415) (h:=13824) (branch05098 L) (branch05099 L) (branch05100 L)


theorem branch05102 {P : Nat → Prop} (L : Laws P) : AtRow P 53799 248832 :=
  splitThree (r:=53799) (h:=248832) (l10414 L) (l10972 L) (l10415 L)


theorem branch05103 {P : Nat → Prop} (L : Laws P) : AtRow P 178215 248832 :=
  splitThree (r:=178215) (h:=248832) (l10416 L) (l10417 L) (l10973 L)


theorem branch05104 {P : Nat → Prop} (L : Laws P) : AtRow P 53799 124416 :=
  splitTwo (r:=53799) (h:=124416) (branch05102 L) (branch05103 L)


theorem branch05105 {P : Nat → Prop} (L : Laws P) : AtRow P 12327 41472 :=
  splitThree (r:=12327) (h:=41472) (l08005 L) (branch05104 L) (l08006 L)


theorem branch05106 {P : Nat → Prop} (L : Laws P) : AtRow P 26151 41472 :=
  splitThree (r:=26151) (h:=41472) (l08012 L) (l04488 L) (l08013 L)


theorem branch05107 {P : Nat → Prop} (L : Laws P) : AtRow P 39975 41472 :=
  splitThree (r:=39975) (h:=41472) (l04500 L) (l08017 L) (l04501 L)


theorem branch05108 {P : Nat → Prop} (L : Laws P) : AtRow P 12327 13824 :=
  splitThree (r:=12327) (h:=13824) (branch05105 L) (branch05106 L) (branch05107 L)


theorem branch05109 {P : Nat → Prop} (L : Laws P) : AtRow P 5415 6912 :=
  splitTwo (r:=5415) (h:=6912) (branch05101 L) (branch05108 L)


theorem branch05110 {P : Nat → Prop} (L : Laws P) : AtRow P 1959 3456 :=
  splitTwo (r:=1959) (h:=3456) (branch05097 L) (branch05109 L)


theorem branch05111 {P : Nat → Prop} (L : Laws P) : AtRow P 3111 41472 :=
  splitThree (r:=3111) (h:=41472) (l04536 L) (l08030 L) (l08031 L)


theorem branch05112 {P : Nat → Prop} (L : Laws P) : AtRow P 1185063 1492992 :=
  splitThree (r:=1185063) (h:=1492992) (l11697 L) (l11698 L) (l11699 L)


theorem branch05113 {P : Nat → Prop} (L : Laws P) : AtRow P 438567 746496 :=
  splitTwo (r:=438567) (h:=746496) (l11309 L) (branch05112 L)


theorem branch05114 {P : Nat → Prop} (L : Laws P) : AtRow P 687399 746496 :=
  splitTwo (r:=687399) (h:=746496) (l11310 L) (l11311 L)


theorem branch05115 {P : Nat → Prop} (L : Laws P) : AtRow P 189735 248832 :=
  splitThree (r:=189735) (h:=248832) (l10427 L) (branch05113 L) (branch05114 L)


theorem branch05116 {P : Nat → Prop} (L : Laws P) : AtRow P 65319 124416 :=
  splitTwo (r:=65319) (h:=124416) (l09658 L) (branch05115 L)


theorem branch05117 {P : Nat → Prop} (L : Laws P) : AtRow P 106791 248832 :=
  splitThree (r:=106791) (h:=248832) (l10428 L) (l10429 L) (l10430 L)


theorem branch05118 {P : Nat → Prop} (L : Laws P) : AtRow P 106791 124416 :=
  splitTwo (r:=106791) (h:=124416) (branch05117 L) (l09659 L)


theorem branch05119 {P : Nat → Prop} (L : Laws P) : AtRow P 23847 41472 :=
  splitThree (r:=23847) (h:=41472) (l08032 L) (branch05116 L) (branch05118 L)


theorem branch05120 {P : Nat → Prop} (L : Laws P) : AtRow P 3111 20736 :=
  splitTwo (r:=3111) (h:=20736) (branch05111 L) (branch05119 L)


theorem branch05121 {P : Nat → Prop} (L : Laws P) : AtRow P 13479 41472 :=
  splitThree (r:=13479) (h:=41472) (l08033 L) (l08034 L) (l08035 L)


theorem branch05122 {P : Nat → Prop} (L : Laws P) : AtRow P 34215 41472 :=
  splitThree (r:=34215) (h:=41472) (l04537 L) (l04538 L) (l04539 L)


theorem branch05123 {P : Nat → Prop} (L : Laws P) : AtRow P 13479 20736 :=
  splitTwo (r:=13479) (h:=20736) (branch05121 L) (branch05122 L)


theorem branch05124 {P : Nat → Prop} (L : Laws P) : AtRow P 3111 10368 :=
  splitTwo (r:=3111) (h:=10368) (branch05120 L) (branch05123 L)


theorem branch05125 {P : Nat → Prop} (L : Laws P) : AtRow P 6567 41472 :=
  splitThree (r:=6567) (h:=41472) (l04540 L) (l04541 L) (l04542 L)


theorem branch05126 {P : Nat → Prop} (L : Laws P) : AtRow P 27303 41472 :=
  splitThree (r:=27303) (h:=41472) (l04543 L) (l04544 L) (l04545 L)


theorem branch05127 {P : Nat → Prop} (L : Laws P) : AtRow P 6567 20736 :=
  splitTwo (r:=6567) (h:=20736) (branch05125 L) (branch05126 L)


theorem branch05128 {P : Nat → Prop} (L : Laws P) : AtRow P 16935 41472 :=
  splitThree (r:=16935) (h:=41472) (l04546 L) (l04547 L) (l04548 L)


theorem branch05129 {P : Nat → Prop} (L : Laws P) : AtRow P 37671 41472 :=
  splitThree (r:=37671) (h:=41472) (l04549 L) (l04550 L) (l04551 L)


theorem branch05130 {P : Nat → Prop} (L : Laws P) : AtRow P 16935 20736 :=
  splitTwo (r:=16935) (h:=20736) (branch05128 L) (branch05129 L)


theorem branch05131 {P : Nat → Prop} (L : Laws P) : AtRow P 6567 10368 :=
  splitTwo (r:=6567) (h:=10368) (branch05127 L) (branch05130 L)


theorem branch05132 {P : Nat → Prop} (L : Laws P) : AtRow P 3111 3456 :=
  splitThree (r:=3111) (h:=3456) (branch05124 L) (branch05131 L) (l00264 L)


theorem branch05133 {P : Nat → Prop} (L : Laws P) : AtRow P 807 1152 :=
  splitThree (r:=807) (h:=1152) (branch05087 L) (branch05110 L) (branch05132 L)


theorem branch05134 {P : Nat → Prop} (L : Laws P) : AtRow P 39 384 :=
  splitThree (r:=39) (h:=384) (branch05000 L) (branch05053 L) (branch05133 L)


theorem branch05135 {P : Nat → Prop} (L : Laws P) : AtRow P 231 124416 :=
  splitTwo (r:=231) (h:=124416) (l09640 L) (l09641 L)


theorem branch05136 {P : Nat → Prop} (L : Laws P) : AtRow P 231 41472 :=
  splitThree (r:=231) (h:=41472) (branch05135 L) (l04455 L) (l04456 L)


theorem branch05137 {P : Nat → Prop} (L : Laws P) : AtRow P 14055 82944 :=
  splitThree (r:=14055) (h:=82944) (l09642 L) (l09644 L) (l09643 L)


theorem branch05138 {P : Nat → Prop} (L : Laws P) : AtRow P 55527 248832 :=
  splitThree (r:=55527) (h:=248832) (l10407 L) (l10408 L) (l10409 L)


theorem branch05139 {P : Nat → Prop} (L : Laws P) : AtRow P 138471 746496 :=
  splitTwo (r:=138471) (h:=746496) (l11293 L) (l11294 L)


theorem branch05140 {P : Nat → Prop} (L : Laws P) : AtRow P 138471 248832 :=
  splitThree (r:=138471) (h:=248832) (branch05139 L) (l10405 L) (l10406 L)


theorem branch05141 {P : Nat → Prop} (L : Laws P) : AtRow P 719079 746496 :=
  splitTwo (r:=719079) (h:=746496) (l11295 L) (l11296 L)


theorem branch05142 {P : Nat → Prop} (L : Laws P) : AtRow P 221415 248832 :=
  splitThree (r:=221415) (h:=248832) (l10969 L) (l10410 L) (branch05141 L)


theorem branch05143 {P : Nat → Prop} (L : Laws P) : AtRow P 55527 82944 :=
  splitThree (r:=55527) (h:=82944) (branch05138 L) (branch05140 L) (branch05142 L)


theorem branch05144 {P : Nat → Prop} (L : Laws P) : AtRow P 14055 41472 :=
  splitTwo (r:=14055) (h:=41472) (branch05137 L) (branch05143 L)


theorem branch05145 {P : Nat → Prop} (L : Laws P) : AtRow P 525543 746496 :=
  splitTwo (r:=525543) (h:=746496) (l11297 L) (l11298 L)


theorem branch05146 {P : Nat → Prop} (L : Laws P) : AtRow P 27879 248832 :=
  splitThree (r:=27879) (h:=248832) (l10411 L) (l10970 L) (branch05145 L)


theorem branch05147 {P : Nat → Prop} (L : Laws P) : AtRow P 193767 248832 :=
  splitThree (r:=193767) (h:=248832) (l10412 L) (l10971 L) (l10413 L)


theorem branch05148 {P : Nat → Prop} (L : Laws P) : AtRow P 27879 82944 :=
  splitThree (r:=27879) (h:=82944) (branch05146 L) (l09647 L) (branch05147 L)


theorem branch05149 {P : Nat → Prop} (L : Laws P) : AtRow P 69351 82944 :=
  splitThree (r:=69351) (h:=82944) (l09646 L) (l09645 L) (l09648 L)


theorem branch05150 {P : Nat → Prop} (L : Laws P) : AtRow P 27879 41472 :=
  splitTwo (r:=27879) (h:=41472) (branch05148 L) (branch05149 L)


theorem branch05151 {P : Nat → Prop} (L : Laws P) : AtRow P 231 13824 :=
  splitThree (r:=231) (h:=13824) (branch05136 L) (branch05144 L) (branch05150 L)


theorem branch05152 {P : Nat → Prop} (L : Laws P) : AtRow P 7143 41472 :=
  splitThree (r:=7143) (h:=41472) (l04475 L) (l04476 L) (l04477 L)


theorem branch05153 {P : Nat → Prop} (L : Laws P) : AtRow P 20967 41472 :=
  splitThree (r:=20967) (h:=41472) (l04457 L) (l04458 L) (l04459 L)


theorem branch05154 {P : Nat → Prop} (L : Laws P) : AtRow P 34791 41472 :=
  splitThree (r:=34791) (h:=41472) (l04472 L) (l04473 L) (l04474 L)


theorem branch05155 {P : Nat → Prop} (L : Laws P) : AtRow P 7143 13824 :=
  splitThree (r:=7143) (h:=13824) (branch05152 L) (branch05153 L) (branch05154 L)


theorem branch05156 {P : Nat → Prop} (L : Laws P) : AtRow P 231 6912 :=
  splitTwo (r:=231) (h:=6912) (branch05151 L) (branch05155 L)


theorem branch05157 {P : Nat → Prop} (L : Laws P) : AtRow P 3687 41472 :=
  splitThree (r:=3687) (h:=41472) (l04466 L) (l04467 L) (l04468 L)


theorem branch05158 {P : Nat → Prop} (L : Laws P) : AtRow P 17511 41472 :=
  splitThree (r:=17511) (h:=41472) (l04478 L) (l04479 L) (l04480 L)


theorem branch05159 {P : Nat → Prop} (L : Laws P) : AtRow P 31335 41472 :=
  splitThree (r:=31335) (h:=41472) (l04463 L) (l04464 L) (l04465 L)


theorem branch05160 {P : Nat → Prop} (L : Laws P) : AtRow P 3687 13824 :=
  splitThree (r:=3687) (h:=13824) (branch05157 L) (branch05158 L) (branch05159 L)


theorem branch05161 {P : Nat → Prop} (L : Laws P) : AtRow P 10599 41472 :=
  splitThree (r:=10599) (h:=41472) (l04460 L) (l04461 L) (l04462 L)


theorem branch05162 {P : Nat → Prop} (L : Laws P) : AtRow P 24423 41472 :=
  splitThree (r:=24423) (h:=41472) (l04469 L) (l04470 L) (l04471 L)


theorem branch05163 {P : Nat → Prop} (L : Laws P) : AtRow P 38247 41472 :=
  splitThree (r:=38247) (h:=41472) (l04481 L) (l04482 L) (l04483 L)


theorem branch05164 {P : Nat → Prop} (L : Laws P) : AtRow P 10599 13824 :=
  splitThree (r:=10599) (h:=13824) (branch05161 L) (branch05162 L) (branch05163 L)


theorem branch05165 {P : Nat → Prop} (L : Laws P) : AtRow P 3687 6912 :=
  splitTwo (r:=3687) (h:=6912) (branch05160 L) (branch05164 L)


theorem branch05166 {P : Nat → Prop} (L : Laws P) : AtRow P 231 3456 :=
  splitTwo (r:=231) (h:=3456) (branch05156 L) (branch05165 L)


theorem branch05167 {P : Nat → Prop} (L : Laws P) : AtRow P 1383 41472 :=
  splitThree (r:=1383) (h:=41472) (l04521 L) (l04522 L) (l04523 L)


theorem branch05168 {P : Nat → Prop} (L : Laws P) : AtRow P 22119 41472 :=
  splitThree (r:=22119) (h:=41472) (l04524 L) (l04525 L) (l04526 L)


theorem branch05169 {P : Nat → Prop} (L : Laws P) : AtRow P 1383 20736 :=
  splitTwo (r:=1383) (h:=20736) (branch05167 L) (branch05168 L)


theorem branch05170 {P : Nat → Prop} (L : Laws P) : AtRow P 32487 41472 :=
  splitThree (r:=32487) (h:=41472) (l04527 L) (l04528 L) (l04529 L)


theorem branch05171 {P : Nat → Prop} (L : Laws P) : AtRow P 11751 20736 :=
  splitTwo (r:=11751) (h:=20736) (l01093 L) (branch05170 L)


theorem branch05172 {P : Nat → Prop} (L : Laws P) : AtRow P 1383 10368 :=
  splitTwo (r:=1383) (h:=10368) (branch05169 L) (branch05171 L)


theorem branch05173 {P : Nat → Prop} (L : Laws P) : AtRow P 8295 41472 :=
  splitThree (r:=8295) (h:=41472) (l04530 L) (l04531 L) (l04532 L)


theorem branch05174 {P : Nat → Prop} (L : Laws P) : AtRow P 29031 41472 :=
  splitThree (r:=29031) (h:=41472) (l04533 L) (l04534 L) (l04535 L)


theorem branch05175 {P : Nat → Prop} (L : Laws P) : AtRow P 8295 20736 :=
  splitTwo (r:=8295) (h:=20736) (branch05173 L) (branch05174 L)


theorem branch05176 {P : Nat → Prop} (L : Laws P) : AtRow P 18663 497664 :=
  splitThree (r:=18663) (h:=497664) (l11299 L) (l11303 L) (l11302 L)


theorem branch05177 {P : Nat → Prop} (L : Laws P) : AtRow P 267495 497664 :=
  splitThree (r:=267495) (h:=497664) (l11301 L) (l11300 L) (l11304 L)


theorem branch05178 {P : Nat → Prop} (L : Laws P) : AtRow P 18663 248832 :=
  splitTwo (r:=18663) (h:=248832) (branch05176 L) (branch05177 L)


theorem branch05179 {P : Nat → Prop} (L : Laws P) : AtRow P 18663 124416 :=
  splitTwo (r:=18663) (h:=124416) (branch05178 L) (l09656 L)


theorem branch05180 {P : Nat → Prop} (L : Laws P) : AtRow P 184551 746496 :=
  splitTwo (r:=184551) (h:=746496) (l11305 L) (l11306 L)


theorem branch05181 {P : Nat → Prop} (L : Laws P) : AtRow P 433383 746496 :=
  splitTwo (r:=433383) (h:=746496) (l11307 L) (l11308 L)


theorem branch05182 {P : Nat → Prop} (L : Laws P) : AtRow P 184551 248832 :=
  splitThree (r:=184551) (h:=248832) (branch05180 L) (branch05181 L) (l10426 L)


theorem branch05183 {P : Nat → Prop} (L : Laws P) : AtRow P 60135 124416 :=
  splitTwo (r:=60135) (h:=124416) (l09657 L) (branch05182 L)


theorem branch05184 {P : Nat → Prop} (L : Laws P) : AtRow P 18663 41472 :=
  splitThree (r:=18663) (h:=41472) (branch05179 L) (branch05183 L) (l08029 L)


theorem branch05185 {P : Nat → Prop} (L : Laws P) : AtRow P 18663 20736 :=
  splitTwo (r:=18663) (h:=20736) (branch05184 L) (l01094 L)


theorem branch05186 {P : Nat → Prop} (L : Laws P) : AtRow P 8295 10368 :=
  splitTwo (r:=8295) (h:=10368) (branch05175 L) (branch05185 L)


theorem branch05187 {P : Nat → Prop} (L : Laws P) : AtRow P 1383 3456 :=
  splitThree (r:=1383) (h:=3456) (branch05172 L) (l00263 L) (branch05186 L)


theorem branch05188 {P : Nat → Prop} (L : Laws P) : AtRow P 2535 41472 :=
  splitThree (r:=2535) (h:=41472) (l08049 L) (l08050 L) (l08051 L)


theorem branch05189 {P : Nat → Prop} (L : Laws P) : AtRow P 16359 41472 :=
  splitThree (r:=16359) (h:=41472) (l04579 L) (l08052 L) (l08053 L)


theorem branch05190 {P : Nat → Prop} (L : Laws P) : AtRow P 30183 41472 :=
  splitThree (r:=30183) (h:=41472) (l08057 L) (l08058 L) (l04581 L)


theorem branch05191 {P : Nat → Prop} (L : Laws P) : AtRow P 2535 13824 :=
  splitThree (r:=2535) (h:=13824) (branch05188 L) (branch05189 L) (branch05190 L)


theorem branch05192 {P : Nat → Prop} (L : Laws P) : AtRow P 9447 248832 :=
  splitThree (r:=9447) (h:=248832) (l10460 L) (l10461 L) (l10462 L)


theorem branch05193 {P : Nat → Prop} (L : Laws P) : AtRow P 9447 124416 :=
  splitTwo (r:=9447) (h:=124416) (branch05192 L) (l09670 L)


theorem branch05194 {P : Nat → Prop} (L : Laws P) : AtRow P 92391 248832 :=
  splitThree (r:=92391) (h:=248832) (l10979 L) (l10980 L) (l10981 L)


theorem branch05195 {P : Nat → Prop} (L : Laws P) : AtRow P 92391 124416 :=
  splitTwo (r:=92391) (h:=124416) (branch05194 L) (l09671 L)


theorem branch05196 {P : Nat → Prop} (L : Laws P) : AtRow P 9447 41472 :=
  splitThree (r:=9447) (h:=41472) (branch05193 L) (l04580 L) (branch05195 L)


theorem branch05197 {P : Nat → Prop} (L : Laws P) : AtRow P 23271 82944 :=
  splitThree (r:=23271) (h:=82944) (l09667 L) (l09669 L) (l09668 L)


theorem branch05198 {P : Nat → Prop} (L : Laws P) : AtRow P 811239 1492992 :=
  splitThree (r:=811239) (h:=1492992) (l11700 L) (l11701 L) (l11702 L)


theorem branch05199 {P : Nat → Prop} (L : Laws P) : AtRow P 64743 746496 :=
  splitTwo (r:=64743) (h:=746496) (l11314 L) (branch05198 L)


theorem branch05200 {P : Nat → Prop} (L : Laws P) : AtRow P 64743 248832 :=
  splitThree (r:=64743) (h:=248832) (branch05199 L) (l10456 L) (l10457 L)


theorem branch05201 {P : Nat → Prop} (L : Laws P) : AtRow P 396519 746496 :=
  splitTwo (r:=396519) (h:=746496) (l11312 L) (l11313 L)


theorem branch05202 {P : Nat → Prop} (L : Laws P) : AtRow P 147687 248832 :=
  splitThree (r:=147687) (h:=248832) (l10454 L) (branch05201 L) (l10455 L)


theorem branch05203 {P : Nat → Prop} (L : Laws P) : AtRow P 230631 746496 :=
  splitTwo (r:=230631) (h:=746496) (l11315 L) (l11316 L)


theorem branch05204 {P : Nat → Prop} (L : Laws P) : AtRow P 230631 248832 :=
  splitThree (r:=230631) (h:=248832) (branch05203 L) (l10458 L) (l10459 L)


theorem branch05205 {P : Nat → Prop} (L : Laws P) : AtRow P 64743 82944 :=
  splitThree (r:=64743) (h:=82944) (branch05200 L) (branch05202 L) (branch05204 L)


theorem branch05206 {P : Nat → Prop} (L : Laws P) : AtRow P 23271 41472 :=
  splitTwo (r:=23271) (h:=41472) (branch05197 L) (branch05205 L)


theorem branch05207 {P : Nat → Prop} (L : Laws P) : AtRow P 37095 41472 :=
  splitThree (r:=37095) (h:=41472) (l08054 L) (l08055 L) (l08056 L)


theorem branch05208 {P : Nat → Prop} (L : Laws P) : AtRow P 9447 13824 :=
  splitThree (r:=9447) (h:=13824) (branch05196 L) (branch05206 L) (branch05207 L)


theorem branch05209 {P : Nat → Prop} (L : Laws P) : AtRow P 2535 6912 :=
  splitTwo (r:=2535) (h:=6912) (branch05191 L) (branch05208 L)


theorem branch05210 {P : Nat → Prop} (L : Laws P) : AtRow P 5991 41472 :=
  splitThree (r:=5991) (h:=41472) (l04573 L) (l04574 L) (l04575 L)


theorem branch05211 {P : Nat → Prop} (L : Laws P) : AtRow P 19815 41472 :=
  splitThree (r:=19815) (h:=41472) (l04582 L) (l04583 L) (l04584 L)


theorem branch05212 {P : Nat → Prop} (L : Laws P) : AtRow P 33639 41472 :=
  splitThree (r:=33639) (h:=41472) (l04570 L) (l04571 L) (l04572 L)


theorem branch05213 {P : Nat → Prop} (L : Laws P) : AtRow P 5991 13824 :=
  splitThree (r:=5991) (h:=13824) (branch05210 L) (branch05211 L) (branch05212 L)


theorem branch05214 {P : Nat → Prop} (L : Laws P) : AtRow P 12903 41472 :=
  splitThree (r:=12903) (h:=41472) (l04567 L) (l04568 L) (l04569 L)


theorem branch05215 {P : Nat → Prop} (L : Laws P) : AtRow P 26727 41472 :=
  splitThree (r:=26727) (h:=41472) (l04576 L) (l04577 L) (l04578 L)


theorem branch05216 {P : Nat → Prop} (L : Laws P) : AtRow P 40551 41472 :=
  splitThree (r:=40551) (h:=41472) (l04585 L) (l04586 L) (l04587 L)


theorem branch05217 {P : Nat → Prop} (L : Laws P) : AtRow P 12903 13824 :=
  splitThree (r:=12903) (h:=13824) (branch05214 L) (branch05215 L) (branch05216 L)


theorem branch05218 {P : Nat → Prop} (L : Laws P) : AtRow P 5991 6912 :=
  splitTwo (r:=5991) (h:=6912) (branch05213 L) (branch05217 L)


theorem branch05219 {P : Nat → Prop} (L : Laws P) : AtRow P 2535 3456 :=
  splitTwo (r:=2535) (h:=3456) (branch05209 L) (branch05218 L)


theorem branch05220 {P : Nat → Prop} (L : Laws P) : AtRow P 231 1152 :=
  splitThree (r:=231) (h:=1152) (branch05166 L) (branch05187 L) (branch05219 L)


theorem branch05221 {P : Nat → Prop} (L : Laws P) : AtRow P 615 41472 :=
  splitThree (r:=615) (h:=41472) (l01456 L) (l04701 L) (l04702 L)


theorem branch05222 {P : Nat → Prop} (L : Laws P) : AtRow P 21351 41472 :=
  splitThree (r:=21351) (h:=41472) (l04703 L) (l01457 L) (l04704 L)


theorem branch05223 {P : Nat → Prop} (L : Laws P) : AtRow P 615 20736 :=
  splitTwo (r:=615) (h:=20736) (branch05221 L) (branch05222 L)


theorem branch05224 {P : Nat → Prop} (L : Laws P) : AtRow P 135399 746496 :=
  splitTwo (r:=135399) (h:=746496) (l11346 L) (l11347 L)


theorem branch05225 {P : Nat → Prop} (L : Laws P) : AtRow P 135399 248832 :=
  splitThree (r:=135399) (h:=248832) (branch05224 L) (l10486 L) (l10487 L)


theorem branch05226 {P : Nat → Prop} (L : Laws P) : AtRow P 10983 124416 :=
  splitTwo (r:=10983) (h:=124416) (l09700 L) (branch05225 L)


theorem branch05227 {P : Nat → Prop} (L : Laws P) : AtRow P 52455 248832 :=
  splitThree (r:=52455) (h:=248832) (l10488 L) (l10489 L) (l10490 L)


theorem branch05228 {P : Nat → Prop} (L : Laws P) : AtRow P 52455 124416 :=
  splitTwo (r:=52455) (h:=124416) (branch05227 L) (l09701 L)


theorem branch05229 {P : Nat → Prop} (L : Laws P) : AtRow P 10983 41472 :=
  splitThree (r:=10983) (h:=41472) (branch05226 L) (branch05228 L) (l01458 L)


theorem branch05230 {P : Nat → Prop} (L : Laws P) : AtRow P 31719 41472 :=
  splitThree (r:=31719) (h:=41472) (l01459 L) (l08142 L) (l08143 L)


theorem branch05231 {P : Nat → Prop} (L : Laws P) : AtRow P 10983 20736 :=
  splitTwo (r:=10983) (h:=20736) (branch05229 L) (branch05230 L)


theorem branch05232 {P : Nat → Prop} (L : Laws P) : AtRow P 615 10368 :=
  splitTwo (r:=615) (h:=10368) (branch05223 L) (branch05231 L)


theorem branch05233 {P : Nat → Prop} (L : Laws P) : AtRow P 4071 41472 :=
  splitThree (r:=4071) (h:=41472) (l04705 L) (l04706 L) (l01460 L)


theorem branch05234 {P : Nat → Prop} (L : Laws P) : AtRow P 24807 41472 :=
  splitThree (r:=24807) (h:=41472) (l01461 L) (l04707 L) (l04708 L)


theorem branch05235 {P : Nat → Prop} (L : Laws P) : AtRow P 4071 20736 :=
  splitTwo (r:=4071) (h:=20736) (branch05233 L) (branch05234 L)


theorem branch05236 {P : Nat → Prop} (L : Laws P) : AtRow P 14439 41472 :=
  splitThree (r:=14439) (h:=41472) (l04709 L) (l04710 L) (l04711 L)


theorem branch05237 {P : Nat → Prop} (L : Laws P) : AtRow P 35175 41472 :=
  splitThree (r:=35175) (h:=41472) (l04712 L) (l04713 L) (l04714 L)


theorem branch05238 {P : Nat → Prop} (L : Laws P) : AtRow P 14439 20736 :=
  splitTwo (r:=14439) (h:=20736) (branch05236 L) (branch05237 L)


theorem branch05239 {P : Nat → Prop} (L : Laws P) : AtRow P 4071 10368 :=
  splitTwo (r:=4071) (h:=10368) (branch05235 L) (branch05238 L)


theorem branch05240 {P : Nat → Prop} (L : Laws P) : AtRow P 615 3456 :=
  splitThree (r:=615) (h:=3456) (branch05232 L) (branch05239 L) (l00265 L)


theorem branch05241 {P : Nat → Prop} (L : Laws P) : AtRow P 1767 41472 :=
  splitThree (r:=1767) (h:=41472) (l08090 L) (l04614 L) (l08091 L)


theorem branch05242 {P : Nat → Prop} (L : Laws P) : AtRow P 430311 746496 :=
  splitTwo (r:=430311) (h:=746496) (l11323 L) (l11324 L)


theorem branch05243 {P : Nat → Prop} (L : Laws P) : AtRow P 181479 248832 :=
  splitThree (r:=181479) (h:=248832) (l10468 L) (branch05242 L) (l10469 L)


theorem branch05244 {P : Nat → Prop} (L : Laws P) : AtRow P 57063 124416 :=
  splitTwo (r:=57063) (h:=124416) (l09675 L) (branch05243 L)


theorem branch05245 {P : Nat → Prop} (L : Laws P) : AtRow P 347367 746496 :=
  splitTwo (r:=347367) (h:=746496) (l11325 L) (l11326 L)


theorem branch05246 {P : Nat → Prop} (L : Laws P) : AtRow P 596199 746496 :=
  splitTwo (r:=596199) (h:=746496) (l11327 L) (l11328 L)


theorem branch05247 {P : Nat → Prop} (L : Laws P) : AtRow P 98535 248832 :=
  splitThree (r:=98535) (h:=248832) (l10470 L) (branch05245 L) (branch05246 L)


theorem branch05248 {P : Nat → Prop} (L : Laws P) : AtRow P 98535 124416 :=
  splitTwo (r:=98535) (h:=124416) (branch05247 L) (l09676 L)


theorem branch05249 {P : Nat → Prop} (L : Laws P) : AtRow P 15591 41472 :=
  splitThree (r:=15591) (h:=41472) (l01452 L) (branch05244 L) (branch05248 L)


theorem branch05250 {P : Nat → Prop} (L : Laws P) : AtRow P 3637479 8957952 :=
  splitThree (r:=3637479) (h:=8957952) (l12016 L) (l12017 L) (l12018 L)


theorem branch05251 {P : Nat → Prop} (L : Laws P) : AtRow P 8116455 8957952 :=
  splitThree (r:=8116455) (h:=8957952) (l12019 L) (l12020 L) (l12021 L)


theorem branch05252 {P : Nat → Prop} (L : Laws P) : AtRow P 3637479 4478976 :=
  splitTwo (r:=3637479) (h:=4478976) (branch05250 L) (branch05251 L)


theorem branch05253 {P : Nat → Prop} (L : Laws P) : AtRow P 651495 1492992 :=
  splitThree (r:=651495) (h:=1492992) (l11703 L) (l11704 L) (branch05252 L)


theorem branch05254 {P : Nat → Prop} (L : Laws P) : AtRow P 651495 746496 :=
  splitTwo (r:=651495) (h:=746496) (branch05253 L) (l11331 L)


theorem branch05255 {P : Nat → Prop} (L : Laws P) : AtRow P 153831 248832 :=
  splitThree (r:=153831) (h:=248832) (l10472 L) (l10473 L) (branch05254 L)


theorem branch05256 {P : Nat → Prop} (L : Laws P) : AtRow P 29415 124416 :=
  splitTwo (r:=29415) (h:=124416) (l09680 L) (branch05255 L)


theorem branch05257 {P : Nat → Prop} (L : Laws P) : AtRow P 70887 124416 :=
  splitTwo (r:=70887) (h:=124416) (l09681 L) (l09682 L)


theorem branch05258 {P : Nat → Prop} (L : Laws P) : AtRow P 29415 41472 :=
  splitThree (r:=29415) (h:=41472) (branch05256 L) (branch05257 L) (l08096 L)


theorem branch05259 {P : Nat → Prop} (L : Laws P) : AtRow P 1767 13824 :=
  splitThree (r:=1767) (h:=13824) (branch05241 L) (branch05249 L) (branch05258 L)


theorem branch05260 {P : Nat → Prop} (L : Laws P) : AtRow P 8679 124416 :=
  splitTwo (r:=8679) (h:=124416) (l09678 L) (l09679 L)


theorem branch05261 {P : Nat → Prop} (L : Laws P) : AtRow P 8679 41472 :=
  splitThree (r:=8679) (h:=41472) (branch05260 L) (l04628 L) (l08095 L)


theorem branch05262 {P : Nat → Prop} (L : Laws P) : AtRow P 22503 41472 :=
  splitThree (r:=22503) (h:=41472) (l08092 L) (l08093 L) (l04615 L)


theorem branch05263 {P : Nat → Prop} (L : Laws P) : AtRow P 119271 746496 :=
  splitTwo (r:=119271) (h:=746496) (l11329 L) (l11330 L)


theorem branch05264 {P : Nat → Prop} (L : Laws P) : AtRow P 119271 248832 :=
  splitThree (r:=119271) (h:=248832) (branch05263 L) (l10471 L) (l10983 L)


theorem branch05265 {P : Nat → Prop} (L : Laws P) : AtRow P 119271 124416 :=
  splitTwo (r:=119271) (h:=124416) (branch05264 L) (l09677 L)


theorem branch05266 {P : Nat → Prop} (L : Laws P) : AtRow P 36327 41472 :=
  splitThree (r:=36327) (h:=41472) (l08094 L) (l01453 L) (branch05265 L)


theorem branch05267 {P : Nat → Prop} (L : Laws P) : AtRow P 8679 13824 :=
  splitThree (r:=8679) (h:=13824) (branch05261 L) (branch05262 L) (branch05266 L)


theorem branch05268 {P : Nat → Prop} (L : Laws P) : AtRow P 1767 6912 :=
  splitTwo (r:=1767) (h:=6912) (branch05259 L) (branch05267 L)


theorem branch05269 {P : Nat → Prop} (L : Laws P) : AtRow P 5223 41472 :=
  splitThree (r:=5223) (h:=41472) (l04622 L) (l04623 L) (l04624 L)


theorem branch05270 {P : Nat → Prop} (L : Laws P) : AtRow P 19047 41472 :=
  splitThree (r:=19047) (h:=41472) (l04629 L) (l04630 L) (l04631 L)


theorem branch05271 {P : Nat → Prop} (L : Laws P) : AtRow P 32871 41472 :=
  splitThree (r:=32871) (h:=41472) (l04619 L) (l04620 L) (l04621 L)


theorem branch05272 {P : Nat → Prop} (L : Laws P) : AtRow P 5223 13824 :=
  splitThree (r:=5223) (h:=13824) (branch05269 L) (branch05270 L) (branch05271 L)


theorem branch05273 {P : Nat → Prop} (L : Laws P) : AtRow P 12135 41472 :=
  splitThree (r:=12135) (h:=41472) (l04616 L) (l04617 L) (l04618 L)


theorem branch05274 {P : Nat → Prop} (L : Laws P) : AtRow P 25959 41472 :=
  splitThree (r:=25959) (h:=41472) (l04625 L) (l04626 L) (l04627 L)


theorem branch05275 {P : Nat → Prop} (L : Laws P) : AtRow P 39783 41472 :=
  splitThree (r:=39783) (h:=41472) (l04632 L) (l04633 L) (l04634 L)


theorem branch05276 {P : Nat → Prop} (L : Laws P) : AtRow P 12135 13824 :=
  splitThree (r:=12135) (h:=13824) (branch05273 L) (branch05274 L) (branch05275 L)


theorem branch05277 {P : Nat → Prop} (L : Laws P) : AtRow P 5223 6912 :=
  splitTwo (r:=5223) (h:=6912) (branch05272 L) (branch05276 L)


theorem branch05278 {P : Nat → Prop} (L : Laws P) : AtRow P 1767 3456 :=
  splitTwo (r:=1767) (h:=3456) (branch05268 L) (branch05277 L)


theorem branch05279 {P : Nat → Prop} (L : Laws P) : AtRow P 2919 41472 :=
  splitThree (r:=2919) (h:=41472) (l04681 L) (l04682 L) (l04683 L)


theorem branch05280 {P : Nat → Prop} (L : Laws P) : AtRow P 16743 41472 :=
  splitThree (r:=16743) (h:=41472) (l04689 L) (l04690 L) (l04691 L)


theorem branch05281 {P : Nat → Prop} (L : Laws P) : AtRow P 30567 41472 :=
  splitThree (r:=30567) (h:=41472) (l04698 L) (l04699 L) (l04700 L)


theorem branch05282 {P : Nat → Prop} (L : Laws P) : AtRow P 2919 13824 :=
  splitThree (r:=2919) (h:=13824) (branch05279 L) (branch05280 L) (branch05281 L)


theorem branch05283 {P : Nat → Prop} (L : Laws P) : AtRow P 9831 41472 :=
  splitThree (r:=9831) (h:=41472) (l04695 L) (l04696 L) (l04697 L)


theorem branch05284 {P : Nat → Prop} (L : Laws P) : AtRow P 23655 41472 :=
  splitThree (r:=23655) (h:=41472) (l04684 L) (l04685 L) (l04686 L)


theorem branch05285 {P : Nat → Prop} (L : Laws P) : AtRow P 37479 41472 :=
  splitThree (r:=37479) (h:=41472) (l04692 L) (l04693 L) (l04694 L)


theorem branch05286 {P : Nat → Prop} (L : Laws P) : AtRow P 9831 13824 :=
  splitThree (r:=9831) (h:=13824) (branch05283 L) (branch05284 L) (branch05285 L)


theorem branch05287 {P : Nat → Prop} (L : Laws P) : AtRow P 2919 6912 :=
  splitTwo (r:=2919) (h:=6912) (branch05282 L) (branch05286 L)


theorem branch05288 {P : Nat → Prop} (L : Laws P) : AtRow P 6375 41472 :=
  splitThree (r:=6375) (h:=41472) (l08131 L) (l08132 L) (l08133 L)


theorem branch05289 {P : Nat → Prop} (L : Laws P) : AtRow P 476391 746496 :=
  splitTwo (r:=476391) (h:=746496) (l11342 L) (l11343 L)


theorem branch05290 {P : Nat → Prop} (L : Laws P) : AtRow P 725223 746496 :=
  splitTwo (r:=725223) (h:=746496) (l11344 L) (l11345 L)


theorem branch05291 {P : Nat → Prop} (L : Laws P) : AtRow P 227559 248832 :=
  splitThree (r:=227559) (h:=248832) (l10991 L) (branch05289 L) (branch05290 L)


theorem branch05292 {P : Nat → Prop} (L : Laws P) : AtRow P 103143 124416 :=
  splitTwo (r:=103143) (h:=124416) (l09699 L) (branch05291 L)


theorem branch05293 {P : Nat → Prop} (L : Laws P) : AtRow P 20199 41472 :=
  splitThree (r:=20199) (h:=41472) (l08137 L) (l08138 L) (branch05292 L)


theorem branch05294 {P : Nat → Prop} (L : Laws P) : AtRow P 282855 746496 :=
  splitTwo (r:=282855) (h:=746496) (l11338 L) (l11339 L)


theorem branch05295 {P : Nat → Prop} (L : Laws P) : AtRow P 531687 746496 :=
  splitTwo (r:=531687) (h:=746496) (l11340 L) (l11341 L)


theorem branch05296 {P : Nat → Prop} (L : Laws P) : AtRow P 34023 248832 :=
  splitThree (r:=34023) (h:=248832) (l10482 L) (branch05294 L) (branch05295 L)


theorem branch05297 {P : Nat → Prop} (L : Laws P) : AtRow P 34023 124416 :=
  splitTwo (r:=34023) (h:=124416) (branch05296 L) (l09697 L)


theorem branch05298 {P : Nat → Prop} (L : Laws P) : AtRow P 116967 248832 :=
  splitThree (r:=116967) (h:=248832) (l10483 L) (l10484 L) (l10485 L)


theorem branch05299 {P : Nat → Prop} (L : Laws P) : AtRow P 116967 124416 :=
  splitTwo (r:=116967) (h:=124416) (branch05298 L) (l09698 L)


theorem branch05300 {P : Nat → Prop} (L : Laws P) : AtRow P 34023 41472 :=
  splitThree (r:=34023) (h:=41472) (branch05297 L) (l08130 L) (branch05299 L)


theorem branch05301 {P : Nat → Prop} (L : Laws P) : AtRow P 6375 13824 :=
  splitThree (r:=6375) (h:=13824) (branch05288 L) (branch05293 L) (branch05300 L)


theorem branch05302 {P : Nat → Prop} (L : Laws P) : AtRow P 13287 41472 :=
  splitThree (r:=13287) (h:=41472) (l04687 L) (l04688 L) (l01455 L)


theorem branch05303 {P : Nat → Prop} (L : Laws P) : AtRow P 27111 41472 :=
  splitThree (r:=27111) (h:=41472) (l08134 L) (l08135 L) (l08136 L)


theorem branch05304 {P : Nat → Prop} (L : Laws P) : AtRow P 40935 41472 :=
  splitThree (r:=40935) (h:=41472) (l08139 L) (l08140 L) (l08141 L)


theorem branch05305 {P : Nat → Prop} (L : Laws P) : AtRow P 13287 13824 :=
  splitThree (r:=13287) (h:=13824) (branch05302 L) (branch05303 L) (branch05304 L)


theorem branch05306 {P : Nat → Prop} (L : Laws P) : AtRow P 6375 6912 :=
  splitTwo (r:=6375) (h:=6912) (branch05301 L) (branch05305 L)


theorem branch05307 {P : Nat → Prop} (L : Laws P) : AtRow P 2919 3456 :=
  splitTwo (r:=2919) (h:=3456) (branch05287 L) (branch05306 L)


theorem branch05308 {P : Nat → Prop} (L : Laws P) : AtRow P 615 1152 :=
  splitThree (r:=615) (h:=1152) (branch05240 L) (branch05278 L) (branch05307 L)


theorem branch05309 {P : Nat → Prop} (L : Laws P) : AtRow P 999 6912 :=
  splitThree (r:=999) (h:=6912) (l00634 L) (l00636 L) (l00635 L)


theorem branch05310 {P : Nat → Prop} (L : Laws P) : AtRow P 3303 41472 :=
  splitThree (r:=3303) (h:=41472) (l05275 L) (l05276 L) (l05277 L)


theorem branch05311 {P : Nat → Prop} (L : Laws P) : AtRow P 17127 41472 :=
  splitThree (r:=17127) (h:=41472) (l08630 L) (l08631 L) (l08632 L)


theorem branch05312 {P : Nat → Prop} (L : Laws P) : AtRow P 30951 746496 :=
  splitTwo (r:=30951) (h:=746496) (l11390 L) (l11391 L)


theorem branch05313 {P : Nat → Prop} (L : Laws P) : AtRow P 1026279 1492992 :=
  splitThree (r:=1026279) (h:=1492992) (l11871 L) (l11740 L) (l11741 L)


theorem branch05314 {P : Nat → Prop} (L : Laws P) : AtRow P 279783 746496 :=
  splitTwo (r:=279783) (h:=746496) (l11392 L) (branch05313 L)


theorem branch05315 {P : Nat → Prop} (L : Laws P) : AtRow P 30951 248832 :=
  splitThree (r:=30951) (h:=248832) (branch05312 L) (branch05314 L) (l11012 L)


theorem branch05316 {P : Nat → Prop} (L : Laws P) : AtRow P 30951 124416 :=
  splitTwo (r:=30951) (h:=124416) (branch05315 L) (l09775 L)


theorem branch05317 {P : Nat → Prop} (L : Laws P) : AtRow P 30951 41472 :=
  splitThree (r:=30951) (h:=41472) (branch05316 L) (l05294 L) (l05295 L)


theorem branch05318 {P : Nat → Prop} (L : Laws P) : AtRow P 3303 13824 :=
  splitThree (r:=3303) (h:=13824) (branch05310 L) (branch05311 L) (branch05317 L)


theorem branch05319 {P : Nat → Prop} (L : Laws P) : AtRow P 217575 248832 :=
  splitThree (r:=217575) (h:=248832) (l10598 L) (l11011 L) (l10599 L)


theorem branch05320 {P : Nat → Prop} (L : Laws P) : AtRow P 93159 124416 :=
  splitTwo (r:=93159) (h:=124416) (l09774 L) (branch05319 L)


theorem branch05321 {P : Nat → Prop} (L : Laws P) : AtRow P 10215 41472 :=
  splitThree (r:=10215) (h:=41472) (l05292 L) (l05293 L) (branch05320 L)


theorem branch05322 {P : Nat → Prop} (L : Laws P) : AtRow P 24039 41472 :=
  splitThree (r:=24039) (h:=41472) (l05278 L) (l08628 L) (l08629 L)


theorem branch05323 {P : Nat → Prop} (L : Laws P) : AtRow P 37863 41472 :=
  splitThree (r:=37863) (h:=41472) (l05291 L) (l08633 L) (l08634 L)


theorem branch05324 {P : Nat → Prop} (L : Laws P) : AtRow P 10215 13824 :=
  splitThree (r:=10215) (h:=13824) (branch05321 L) (branch05322 L) (branch05323 L)


theorem branch05325 {P : Nat → Prop} (L : Laws P) : AtRow P 3303 6912 :=
  splitTwo (r:=3303) (h:=6912) (branch05318 L) (branch05324 L)


theorem branch05326 {P : Nat → Prop} (L : Laws P) : AtRow P 5607 41472 :=
  splitThree (r:=5607) (h:=41472) (l05220 L) (l08573 L) (l08574 L)


theorem branch05327 {P : Nat → Prop} (L : Laws P) : AtRow P 19431 41472 :=
  splitThree (r:=19431) (h:=41472) (l08576 L) (l08577 L) (l08578 L)


theorem branch05328 {P : Nat → Prop} (L : Laws P) : AtRow P 33255 41472 :=
  splitThree (r:=33255) (h:=41472) (l08570 L) (l08571 L) (l08572 L)


theorem branch05329 {P : Nat → Prop} (L : Laws P) : AtRow P 5607 13824 :=
  splitThree (r:=5607) (h:=13824) (branch05326 L) (branch05327 L) (branch05328 L)


theorem branch05330 {P : Nat → Prop} (L : Laws P) : AtRow P 12519 41472 :=
  splitThree (r:=12519) (h:=41472) (l08567 L) (l08568 L) (l08569 L)


theorem branch05331 {P : Nat → Prop} (L : Laws P) : AtRow P 26343 124416 :=
  splitTwo (r:=26343) (h:=124416) (l09771 L) (l09772 L)


theorem branch05332 {P : Nat → Prop} (L : Laws P) : AtRow P 26343 41472 :=
  splitThree (r:=26343) (h:=41472) (branch05331 L) (l05221 L) (l08575 L)


theorem branch05333 {P : Nat → Prop} (L : Laws P) : AtRow P 786663 1492992 :=
  splitThree (r:=786663) (h:=1492992) (l11737 L) (l11738 L) (l11739 L)


theorem branch05334 {P : Nat → Prop} (L : Laws P) : AtRow P 40167 746496 :=
  splitTwo (r:=40167) (h:=746496) (l11387 L) (branch05333 L)


theorem branch05335 {P : Nat → Prop} (L : Laws P) : AtRow P 288999 746496 :=
  splitTwo (r:=288999) (h:=746496) (l11388 L) (l11389 L)


theorem branch05336 {P : Nat → Prop} (L : Laws P) : AtRow P 40167 248832 :=
  splitThree (r:=40167) (h:=248832) (branch05334 L) (branch05335 L) (l10597 L)


theorem branch05337 {P : Nat → Prop} (L : Laws P) : AtRow P 40167 124416 :=
  splitTwo (r:=40167) (h:=124416) (branch05336 L) (l09773 L)


theorem branch05338 {P : Nat → Prop} (L : Laws P) : AtRow P 40167 41472 :=
  splitThree (r:=40167) (h:=41472) (branch05337 L) (l08579 L) (l08580 L)


theorem branch05339 {P : Nat → Prop} (L : Laws P) : AtRow P 12519 13824 :=
  splitThree (r:=12519) (h:=13824) (branch05330 L) (branch05332 L) (branch05338 L)


theorem branch05340 {P : Nat → Prop} (L : Laws P) : AtRow P 5607 6912 :=
  splitTwo (r:=5607) (h:=6912) (branch05329 L) (branch05339 L)


theorem branch05341 {P : Nat → Prop} (L : Laws P) : AtRow P 999 2304 :=
  splitThree (r:=999) (h:=2304) (branch05309 L) (branch05325 L) (branch05340 L)


theorem branch05342 {P : Nat → Prop} (L : Laws P) : AtRow P 2151 41472 :=
  splitThree (r:=2151) (h:=41472) (l05214 L) (l05215 L) (l05216 L)


theorem branch05343 {P : Nat → Prop} (L : Laws P) : AtRow P 15975 41472 :=
  splitThree (r:=15975) (h:=41472) (l05222 L) (l05223 L) (l05224 L)


theorem branch05344 {P : Nat → Prop} (L : Laws P) : AtRow P 29799 41472 :=
  splitThree (r:=29799) (h:=41472) (l05231 L) (l05232 L) (l05233 L)


theorem branch05345 {P : Nat → Prop} (L : Laws P) : AtRow P 2151 13824 :=
  splitThree (r:=2151) (h:=13824) (branch05342 L) (branch05343 L) (branch05344 L)


theorem branch05346 {P : Nat → Prop} (L : Laws P) : AtRow P 6759 41472 :=
  splitThree (r:=6759) (h:=41472) (l05285 L) (l05286 L) (l05287 L)


theorem branch05347 {P : Nat → Prop} (L : Laws P) : AtRow P 20583 41472 :=
  splitThree (r:=20583) (h:=41472) (l05296 L) (l05297 L) (l05298 L)


theorem branch05348 {P : Nat → Prop} (L : Laws P) : AtRow P 34407 41472 :=
  splitThree (r:=34407) (h:=41472) (l05282 L) (l05283 L) (l05284 L)


theorem branch05349 {P : Nat → Prop} (L : Laws P) : AtRow P 6759 13824 :=
  splitThree (r:=6759) (h:=13824) (branch05346 L) (branch05347 L) (branch05348 L)


theorem branch05350 {P : Nat → Prop} (L : Laws P) : AtRow P 11367 41472 :=
  splitThree (r:=11367) (h:=41472) (l05168 L) (l05169 L) (l05170 L)


theorem branch05351 {P : Nat → Prop} (L : Laws P) : AtRow P 25191 41472 :=
  splitThree (r:=25191) (h:=41472) (l05176 L) (l01499 L) (l05177 L)


theorem branch05352 {P : Nat → Prop} (L : Laws P) : AtRow P 39015 41472 :=
  splitThree (r:=39015) (h:=41472) (l05181 L) (l05182 L) (l05183 L)


theorem branch05353 {P : Nat → Prop} (L : Laws P) : AtRow P 11367 13824 :=
  splitThree (r:=11367) (h:=13824) (branch05350 L) (branch05351 L) (branch05352 L)


theorem branch05354 {P : Nat → Prop} (L : Laws P) : AtRow P 2151 4608 :=
  splitThree (r:=2151) (h:=4608) (branch05345 L) (branch05349 L) (branch05353 L)


theorem branch05355 {P : Nat → Prop} (L : Laws P) : AtRow P 4455 41472 :=
  splitThree (r:=4455) (h:=41472) (l01498 L) (l05174 L) (l05175 L)


theorem branch05356 {P : Nat → Prop} (L : Laws P) : AtRow P 18279 41472 :=
  splitThree (r:=18279) (h:=41472) (l05178 L) (l05179 L) (l05180 L)


theorem branch05357 {P : Nat → Prop} (L : Laws P) : AtRow P 32103 41472 :=
  splitThree (r:=32103) (h:=41472) (l05171 L) (l05172 L) (l05173 L)


theorem branch05358 {P : Nat → Prop} (L : Laws P) : AtRow P 4455 13824 :=
  splitThree (r:=4455) (h:=13824) (branch05355 L) (branch05356 L) (branch05357 L)


theorem branch05359 {P : Nat → Prop} (L : Laws P) : AtRow P 9063 41472 :=
  splitThree (r:=9063) (h:=41472) (l05228 L) (l05229 L) (l05230 L)


theorem branch05360 {P : Nat → Prop} (L : Laws P) : AtRow P 22887 41472 :=
  splitThree (r:=22887) (h:=41472) (l05217 L) (l05218 L) (l05219 L)


theorem branch05361 {P : Nat → Prop} (L : Laws P) : AtRow P 36711 41472 :=
  splitThree (r:=36711) (h:=41472) (l05225 L) (l05226 L) (l05227 L)


theorem branch05362 {P : Nat → Prop} (L : Laws P) : AtRow P 9063 13824 :=
  splitThree (r:=9063) (h:=13824) (branch05359 L) (branch05360 L) (branch05361 L)


theorem branch05363 {P : Nat → Prop} (L : Laws P) : AtRow P 13671 41472 :=
  splitThree (r:=13671) (h:=41472) (l05279 L) (l05280 L) (l05281 L)


theorem branch05364 {P : Nat → Prop} (L : Laws P) : AtRow P 27495 41472 :=
  splitThree (r:=27495) (h:=41472) (l05288 L) (l05289 L) (l05290 L)


theorem branch05365 {P : Nat → Prop} (L : Laws P) : AtRow P 41319 41472 :=
  splitThree (r:=41319) (h:=41472) (l05299 L) (l05300 L) (l05301 L)


theorem branch05366 {P : Nat → Prop} (L : Laws P) : AtRow P 13671 13824 :=
  splitThree (r:=13671) (h:=13824) (branch05363 L) (branch05364 L) (branch05365 L)


theorem branch05367 {P : Nat → Prop} (L : Laws P) : AtRow P 4455 4608 :=
  splitThree (r:=4455) (h:=4608) (branch05358 L) (branch05362 L) (branch05366 L)


theorem branch05368 {P : Nat → Prop} (L : Laws P) : AtRow P 2151 2304 :=
  splitTwo (r:=2151) (h:=2304) (branch05354 L) (branch05367 L)


theorem branch05369 {P : Nat → Prop} (L : Laws P) : AtRow P 999 1152 :=
  splitTwo (r:=999) (h:=1152) (branch05341 L) (branch05368 L)


theorem branch05370 {P : Nat → Prop} (L : Laws P) : AtRow P 231 384 :=
  splitThree (r:=231) (h:=384) (branch05220 L) (branch05308 L) (branch05369 L)


theorem branch05371 {P : Nat → Prop} (L : Laws P) : AtRow P 39 192 :=
  splitTwo (r:=39) (h:=192) (branch05134 L) (branch05370 L)


theorem branch05372 {P : Nat → Prop} (L : Laws P) : AtRow P 135 13824 :=
  splitThree (r:=135) (h:=13824) (l01125 L) (l01126 L) (l01127 L)


theorem branch05373 {P : Nat → Prop} (L : Laws P) : AtRow P 4743 13824 :=
  splitThree (r:=4743) (h:=13824) (l01132 L) (l01133 L) (l01131 L)


theorem branch05374 {P : Nat → Prop} (L : Laws P) : AtRow P 9351 13824 :=
  splitThree (r:=9351) (h:=13824) (l01136 L) (l01134 L) (l01135 L)


theorem branch05375 {P : Nat → Prop} (L : Laws P) : AtRow P 135 4608 :=
  splitThree (r:=135) (h:=4608) (branch05372 L) (branch05373 L) (branch05374 L)


theorem branch05376 {P : Nat → Prop} (L : Laws P) : AtRow P 2439 41472 :=
  splitThree (r:=2439) (h:=41472) (l05245 L) (l05246 L) (l05247 L)


theorem branch05377 {P : Nat → Prop} (L : Laws P) : AtRow P 16263 41472 :=
  splitThree (r:=16263) (h:=41472) (l01504 L) (l05252 L) (l05253 L)


theorem branch05378 {P : Nat → Prop} (L : Laws P) : AtRow P 30087 41472 :=
  splitThree (r:=30087) (h:=41472) (l05254 L) (l05255 L) (l05256 L)


theorem branch05379 {P : Nat → Prop} (L : Laws P) : AtRow P 2439 13824 :=
  splitThree (r:=2439) (h:=13824) (branch05376 L) (branch05377 L) (branch05378 L)


theorem branch05380 {P : Nat → Prop} (L : Laws P) : AtRow P 7047 41472 :=
  splitThree (r:=7047) (h:=41472) (l05164 L) (l05165 L) (l05166 L)


theorem branch05381 {P : Nat → Prop} (L : Laws P) : AtRow P 20871 41472 :=
  splitThree (r:=20871) (h:=41472) (l05158 L) (l05159 L) (l05160 L)


theorem branch05382 {P : Nat → Prop} (L : Laws P) : AtRow P 34695 41472 :=
  splitThree (r:=34695) (h:=41472) (l05161 L) (l05162 L) (l05163 L)


theorem branch05383 {P : Nat → Prop} (L : Laws P) : AtRow P 7047 13824 :=
  splitThree (r:=7047) (h:=13824) (branch05380 L) (branch05381 L) (branch05382 L)


theorem branch05384 {P : Nat → Prop} (L : Laws P) : AtRow P 11655 41472 :=
  splitThree (r:=11655) (h:=41472) (l05234 L) (l05235 L) (l05236 L)


theorem branch05385 {P : Nat → Prop} (L : Laws P) : AtRow P 25479 41472 :=
  splitThree (r:=25479) (h:=41472) (l05237 L) (l05238 L) (l05239 L)


theorem branch05386 {P : Nat → Prop} (L : Laws P) : AtRow P 39303 41472 :=
  splitThree (r:=39303) (h:=41472) (l05243 L) (l05244 L) (l01503 L)


theorem branch05387 {P : Nat → Prop} (L : Laws P) : AtRow P 11655 13824 :=
  splitThree (r:=11655) (h:=13824) (branch05384 L) (branch05385 L) (branch05386 L)


theorem branch05388 {P : Nat → Prop} (L : Laws P) : AtRow P 2439 4608 :=
  splitThree (r:=2439) (h:=4608) (branch05379 L) (branch05383 L) (branch05387 L)


theorem branch05389 {P : Nat → Prop} (L : Laws P) : AtRow P 135 2304 :=
  splitTwo (r:=135) (h:=2304) (branch05375 L) (branch05388 L)


theorem branch05390 {P : Nat → Prop} (L : Laws P) : AtRow P 1287 41472 :=
  splitThree (r:=1287) (h:=41472) (l08581 L) (l08582 L) (l08583 L)


theorem branch05391 {P : Nat → Prop} (L : Laws P) : AtRow P 15111 41472 :=
  splitThree (r:=15111) (h:=41472) (l05240 L) (l08587 L) (l08588 L)


theorem branch05392 {P : Nat → Prop} (L : Laws P) : AtRow P 28935 41472 :=
  splitThree (r:=28935) (h:=41472) (l05242 L) (l08594 L) (l08595 L)


theorem branch05393 {P : Nat → Prop} (L : Laws P) : AtRow P 1287 13824 :=
  splitThree (r:=1287) (h:=13824) (branch05390 L) (branch05391 L) (branch05392 L)


theorem branch05394 {P : Nat → Prop} (L : Laws P) : AtRow P 5895 41472 :=
  splitThree (r:=5895) (h:=41472) (l08600 L) (l08601 L) (l05250 L)


theorem branch05395 {P : Nat → Prop} (L : Laws P) : AtRow P 19719 41472 :=
  splitThree (r:=19719) (h:=41472) (l08604 L) (l08605 L) (l08606 L)


theorem branch05396 {P : Nat → Prop} (L : Laws P) : AtRow P 33543 41472 :=
  splitThree (r:=33543) (h:=41472) (l05249 L) (l08598 L) (l08599 L)


theorem branch05397 {P : Nat → Prop} (L : Laws P) : AtRow P 5895 13824 :=
  splitThree (r:=5895) (h:=13824) (branch05394 L) (branch05395 L) (branch05396 L)


theorem branch05398 {P : Nat → Prop} (L : Laws P) : AtRow P 10503 41472 :=
  splitThree (r:=10503) (h:=41472) (l08522 L) (l08523 L) (l08524 L)


theorem branch05399 {P : Nat → Prop} (L : Laws P) : AtRow P 24327 41472 :=
  splitThree (r:=24327) (h:=41472) (l08531 L) (l08532 L) (l08533 L)


theorem branch05400 {P : Nat → Prop} (L : Laws P) : AtRow P 38151 41472 :=
  splitThree (r:=38151) (h:=41472) (l05167 L) (l08537 L) (l01497 L)


theorem branch05401 {P : Nat → Prop} (L : Laws P) : AtRow P 10503 13824 :=
  splitThree (r:=10503) (h:=13824) (branch05398 L) (branch05399 L) (branch05400 L)


theorem branch05402 {P : Nat → Prop} (L : Laws P) : AtRow P 1287 4608 :=
  splitThree (r:=1287) (h:=4608) (branch05393 L) (branch05397 L) (branch05401 L)


theorem branch05403 {P : Nat → Prop} (L : Laws P) : AtRow P 3591 41472 :=
  splitThree (r:=3591) (h:=41472) (l08528 L) (l08529 L) (l08530 L)


theorem branch05404 {P : Nat → Prop} (L : Laws P) : AtRow P 17415 41472 :=
  splitThree (r:=17415) (h:=41472) (l08534 L) (l08535 L) (l08536 L)


theorem branch05405 {P : Nat → Prop} (L : Laws P) : AtRow P 31239 41472 :=
  splitThree (r:=31239) (h:=41472) (l08525 L) (l08526 L) (l08527 L)


theorem branch05406 {P : Nat → Prop} (L : Laws P) : AtRow P 3591 13824 :=
  splitThree (r:=3591) (h:=13824) (branch05403 L) (branch05404 L) (branch05405 L)


theorem branch05407 {P : Nat → Prop} (L : Laws P) : AtRow P 8199 41472 :=
  splitThree (r:=8199) (h:=41472) (l08592 L) (l08593 L) (l05241 L)


theorem branch05408 {P : Nat → Prop} (L : Laws P) : AtRow P 22023 41472 :=
  splitThree (r:=22023) (h:=41472) (l08584 L) (l08585 L) (l08586 L)


theorem branch05409 {P : Nat → Prop} (L : Laws P) : AtRow P 35847 41472 :=
  splitThree (r:=35847) (h:=41472) (l08589 L) (l08590 L) (l08591 L)


theorem branch05410 {P : Nat → Prop} (L : Laws P) : AtRow P 8199 13824 :=
  splitThree (r:=8199) (h:=13824) (branch05407 L) (branch05408 L) (branch05409 L)


theorem branch05411 {P : Nat → Prop} (L : Laws P) : AtRow P 12807 41472 :=
  splitThree (r:=12807) (h:=41472) (l08596 L) (l08597 L) (l05248 L)


theorem branch05412 {P : Nat → Prop} (L : Laws P) : AtRow P 26631 41472 :=
  splitThree (r:=26631) (h:=41472) (l05251 L) (l08602 L) (l08603 L)


theorem branch05413 {P : Nat → Prop} (L : Laws P) : AtRow P 40455 41472 :=
  splitThree (r:=40455) (h:=41472) (l08607 L) (l08608 L) (l08609 L)


theorem branch05414 {P : Nat → Prop} (L : Laws P) : AtRow P 12807 13824 :=
  splitThree (r:=12807) (h:=13824) (branch05411 L) (branch05412 L) (branch05413 L)


theorem branch05415 {P : Nat → Prop} (L : Laws P) : AtRow P 3591 4608 :=
  splitThree (r:=3591) (h:=4608) (branch05406 L) (branch05410 L) (branch05414 L)


theorem branch05416 {P : Nat → Prop} (L : Laws P) : AtRow P 1287 2304 :=
  splitTwo (r:=1287) (h:=2304) (branch05402 L) (branch05415 L)


theorem branch05417 {P : Nat → Prop} (L : Laws P) : AtRow P 135 1152 :=
  splitTwo (r:=135) (h:=1152) (branch05389 L) (branch05416 L)


theorem branch05418 {P : Nat → Prop} (L : Laws P) : AtRow P 519 41472 :=
  splitThree (r:=519) (h:=41472) (l04511 L) (l04512 L) (l04513 L)


theorem branch05419 {P : Nat → Prop} (L : Laws P) : AtRow P 519 20736 :=
  splitTwo (r:=519) (h:=20736) (branch05418 L) (l01089 L)


theorem branch05420 {P : Nat → Prop} (L : Laws P) : AtRow P 31623 41472 :=
  splitThree (r:=31623) (h:=41472) (l04514 L) (l04515 L) (l04516 L)


theorem branch05421 {P : Nat → Prop} (L : Laws P) : AtRow P 10887 20736 :=
  splitTwo (r:=10887) (h:=20736) (l01090 L) (branch05420 L)


theorem branch05422 {P : Nat → Prop} (L : Laws P) : AtRow P 519 10368 :=
  splitTwo (r:=519) (h:=10368) (branch05419 L) (branch05421 L)


theorem branch05423 {P : Nat → Prop} (L : Laws P) : AtRow P 3975 41472 :=
  splitThree (r:=3975) (h:=41472) (l01447 L) (l04517 L) (l04518 L)


theorem branch05424 {P : Nat → Prop} (L : Laws P) : AtRow P 3975 20736 :=
  splitTwo (r:=3975) (h:=20736) (branch05423 L) (l01091 L)


theorem branch05425 {P : Nat → Prop} (L : Laws P) : AtRow P 14343 41472 :=
  splitThree (r:=14343) (h:=41472) (l04519 L) (l04520 L) (l01448 L)


theorem branch05426 {P : Nat → Prop} (L : Laws P) : AtRow P 14343 20736 :=
  splitTwo (r:=14343) (h:=20736) (branch05425 L) (l01092 L)


theorem branch05427 {P : Nat → Prop} (L : Laws P) : AtRow P 3975 10368 :=
  splitTwo (r:=3975) (h:=10368) (branch05424 L) (branch05426 L)


theorem branch05428 {P : Nat → Prop} (L : Laws P) : AtRow P 519 3456 :=
  splitThree (r:=519) (h:=3456) (branch05422 L) (branch05427 L) (l00262 L)


theorem branch05429 {P : Nat → Prop} (L : Laws P) : AtRow P 1671 13824 :=
  splitThree (r:=1671) (h:=13824) (l01095 L) (l01096 L) (l01097 L)


theorem branch05430 {P : Nat → Prop} (L : Laws P) : AtRow P 8583 746496 :=
  splitTwo (r:=8583) (h:=746496) (l11319 L) (l11320 L)


theorem branch05431 {P : Nat → Prop} (L : Laws P) : AtRow P 8583 248832 :=
  splitThree (r:=8583) (h:=248832) (branch05430 L) (l10464 L) (l10465 L)


theorem branch05432 {P : Nat → Prop} (L : Laws P) : AtRow P 8583 124416 :=
  splitTwo (r:=8583) (h:=124416) (branch05431 L) (l09673 L)


theorem branch05433 {P : Nat → Prop} (L : Laws P) : AtRow P 340359 746496 :=
  splitTwo (r:=340359) (h:=746496) (l11321 L) (l11322 L)


theorem branch05434 {P : Nat → Prop} (L : Laws P) : AtRow P 91527 248832 :=
  splitThree (r:=91527) (h:=248832) (l10466 L) (branch05433 L) (l10467 L)


theorem branch05435 {P : Nat → Prop} (L : Laws P) : AtRow P 91527 124416 :=
  splitTwo (r:=91527) (h:=124416) (branch05434 L) (l09674 L)


theorem branch05436 {P : Nat → Prop} (L : Laws P) : AtRow P 8583 41472 :=
  splitThree (r:=8583) (h:=41472) (branch05432 L) (l08066 L) (branch05435 L)


theorem branch05437 {P : Nat → Prop} (L : Laws P) : AtRow P 395655 746496 :=
  splitTwo (r:=395655) (h:=746496) (l11317 L) (l11318 L)


theorem branch05438 {P : Nat → Prop} (L : Laws P) : AtRow P 146823 248832 :=
  splitThree (r:=146823) (h:=248832) (l10463 L) (branch05437 L) (l10982 L)


theorem branch05439 {P : Nat → Prop} (L : Laws P) : AtRow P 22407 124416 :=
  splitTwo (r:=22407) (h:=124416) (l09672 L) (branch05438 L)


theorem branch05440 {P : Nat → Prop} (L : Laws P) : AtRow P 22407 41472 :=
  splitThree (r:=22407) (h:=41472) (branch05439 L) (l04588 L) (l01449 L)


theorem branch05441 {P : Nat → Prop} (L : Laws P) : AtRow P 36231 41472 :=
  splitThree (r:=36231) (h:=41472) (l08063 L) (l08064 L) (l08065 L)


theorem branch05442 {P : Nat → Prop} (L : Laws P) : AtRow P 8583 13824 :=
  splitThree (r:=8583) (h:=13824) (branch05436 L) (branch05440 L) (branch05441 L)


theorem branch05443 {P : Nat → Prop} (L : Laws P) : AtRow P 1671 6912 :=
  splitTwo (r:=1671) (h:=6912) (branch05429 L) (branch05442 L)


theorem branch05444 {P : Nat → Prop} (L : Laws P) : AtRow P 5127 41472 :=
  splitThree (r:=5127) (h:=41472) (l04591 L) (l04592 L) (l04593 L)


theorem branch05445 {P : Nat → Prop} (L : Laws P) : AtRow P 18951 41472 :=
  splitThree (r:=18951) (h:=41472) (l08067 L) (l08068 L) (l04597 L)


theorem branch05446 {P : Nat → Prop} (L : Laws P) : AtRow P 32775 41472 :=
  splitThree (r:=32775) (h:=41472) (l08061 L) (l04590 L) (l08062 L)


theorem branch05447 {P : Nat → Prop} (L : Laws P) : AtRow P 5127 13824 :=
  splitThree (r:=5127) (h:=13824) (branch05444 L) (branch05445 L) (branch05446 L)


theorem branch05448 {P : Nat → Prop} (L : Laws P) : AtRow P 12039 41472 :=
  splitThree (r:=12039) (h:=41472) (l04589 L) (l08059 L) (l08060 L)


theorem branch05449 {P : Nat → Prop} (L : Laws P) : AtRow P 25863 41472 :=
  splitThree (r:=25863) (h:=41472) (l04594 L) (l04595 L) (l04596 L)


theorem branch05450 {P : Nat → Prop} (L : Laws P) : AtRow P 39687 41472 :=
  splitThree (r:=39687) (h:=41472) (l08069 L) (l08070 L) (l08071 L)


theorem branch05451 {P : Nat → Prop} (L : Laws P) : AtRow P 12039 13824 :=
  splitThree (r:=12039) (h:=13824) (branch05448 L) (branch05449 L) (branch05450 L)


theorem branch05452 {P : Nat → Prop} (L : Laws P) : AtRow P 5127 6912 :=
  splitTwo (r:=5127) (h:=6912) (branch05447 L) (branch05451 L)


theorem branch05453 {P : Nat → Prop} (L : Laws P) : AtRow P 1671 3456 :=
  splitTwo (r:=1671) (h:=3456) (branch05443 L) (branch05452 L)


theorem branch05454 {P : Nat → Prop} (L : Laws P) : AtRow P 2823 41472 :=
  splitThree (r:=2823) (h:=41472) (l08018 L) (l08019 L) (l08020 L)


theorem branch05455 {P : Nat → Prop} (L : Laws P) : AtRow P 16647 248832 :=
  splitThree (r:=16647) (h:=248832) (l10418 L) (l10419 L) (l10420 L)


theorem branch05456 {P : Nat → Prop} (L : Laws P) : AtRow P 16647 124416 :=
  splitTwo (r:=16647) (h:=124416) (branch05455 L) (l09651 L)


theorem branch05457 {P : Nat → Prop} (L : Laws P) : AtRow P 182535 248832 :=
  splitThree (r:=182535) (h:=248832) (l10421 L) (l10422 L) (l10423 L)


theorem branch05458 {P : Nat → Prop} (L : Laws P) : AtRow P 58119 124416 :=
  splitTwo (r:=58119) (h:=124416) (l09652 L) (branch05457 L)


theorem branch05459 {P : Nat → Prop} (L : Laws P) : AtRow P 16647 41472 :=
  splitThree (r:=16647) (h:=41472) (branch05456 L) (branch05458 L) (l04505 L)


theorem branch05460 {P : Nat → Prop} (L : Laws P) : AtRow P 30471 124416 :=
  splitTwo (r:=30471) (h:=124416) (l09653 L) (l09654 L)


theorem branch05461 {P : Nat → Prop} (L : Laws P) : AtRow P 237831 248832 :=
  splitThree (r:=237831) (h:=248832) (l10424 L) (l10425 L) (l10974 L)


theorem branch05462 {P : Nat → Prop} (L : Laws P) : AtRow P 113415 124416 :=
  splitTwo (r:=113415) (h:=124416) (l09655 L) (branch05461 L)


theorem branch05463 {P : Nat → Prop} (L : Laws P) : AtRow P 30471 41472 :=
  splitThree (r:=30471) (h:=41472) (branch05460 L) (l08028 L) (branch05462 L)


theorem branch05464 {P : Nat → Prop} (L : Laws P) : AtRow P 2823 13824 :=
  splitThree (r:=2823) (h:=13824) (branch05454 L) (branch05459 L) (branch05463 L)


theorem branch05465 {P : Nat → Prop} (L : Laws P) : AtRow P 9735 41472 :=
  splitThree (r:=9735) (h:=41472) (l08025 L) (l08026 L) (l08027 L)


theorem branch05466 {P : Nat → Prop} (L : Laws P) : AtRow P 23559 41472 :=
  splitThree (r:=23559) (h:=41472) (l08021 L) (l08022 L) (l08023 L)


theorem branch05467 {P : Nat → Prop} (L : Laws P) : AtRow P 37383 41472 :=
  splitThree (r:=37383) (h:=41472) (l04506 L) (l04507 L) (l08024 L)


theorem branch05468 {P : Nat → Prop} (L : Laws P) : AtRow P 9735 13824 :=
  splitThree (r:=9735) (h:=13824) (branch05465 L) (branch05466 L) (branch05467 L)


theorem branch05469 {P : Nat → Prop} (L : Laws P) : AtRow P 2823 6912 :=
  splitTwo (r:=2823) (h:=6912) (branch05464 L) (branch05468 L)


theorem branch05470 {P : Nat → Prop} (L : Laws P) : AtRow P 6279 13824 :=
  splitThree (r:=6279) (h:=13824) (l01086 L) (l01088 L) (l01085 L)


theorem branch05471 {P : Nat → Prop} (L : Laws P) : AtRow P 13191 41472 :=
  splitThree (r:=13191) (h:=41472) (l04502 L) (l04503 L) (l04504 L)


theorem branch05472 {P : Nat → Prop} (L : Laws P) : AtRow P 40839 41472 :=
  splitThree (r:=40839) (h:=41472) (l04508 L) (l04509 L) (l04510 L)


theorem branch05473 {P : Nat → Prop} (L : Laws P) : AtRow P 13191 13824 :=
  splitThree (r:=13191) (h:=13824) (branch05471 L) (l01087 L) (branch05472 L)


theorem branch05474 {P : Nat → Prop} (L : Laws P) : AtRow P 6279 6912 :=
  splitTwo (r:=6279) (h:=6912) (branch05470 L) (branch05473 L)


theorem branch05475 {P : Nat → Prop} (L : Laws P) : AtRow P 2823 3456 :=
  splitTwo (r:=2823) (h:=3456) (branch05469 L) (branch05474 L)


theorem branch05476 {P : Nat → Prop} (L : Laws P) : AtRow P 519 1152 :=
  splitThree (r:=519) (h:=1152) (branch05428 L) (branch05453 L) (branch05475 L)


theorem branch05477 {P : Nat → Prop} (L : Laws P) : AtRow P 208263 497664 :=
  splitThree (r:=208263) (h:=497664) (l11332 L) (l11336 L) (l11335 L)


theorem branch05478 {P : Nat → Prop} (L : Laws P) : AtRow P 457095 497664 :=
  splitThree (r:=457095) (h:=497664) (l11334 L) (l11333 L) (l11337 L)


theorem branch05479 {P : Nat → Prop} (L : Laws P) : AtRow P 208263 248832 :=
  splitTwo (r:=208263) (h:=248832) (branch05477 L) (branch05478 L)


theorem branch05480 {P : Nat → Prop} (L : Laws P) : AtRow P 83847 124416 :=
  splitTwo (r:=83847) (h:=124416) (l09683 L) (branch05479 L)


theorem branch05481 {P : Nat → Prop} (L : Laws P) : AtRow P 903 41472 :=
  splitThree (r:=903) (h:=41472) (l08097 L) (l04635 L) (branch05480 L)


theorem branch05482 {P : Nat → Prop} (L : Laws P) : AtRow P 14727 41472 :=
  splitThree (r:=14727) (h:=41472) (l08103 L) (l08104 L) (l08105 L)


theorem branch05483 {P : Nat → Prop} (L : Laws P) : AtRow P 235911 248832 :=
  splitThree (r:=235911) (h:=248832) (l10474 L) (l10984 L) (l10475 L)


theorem branch05484 {P : Nat → Prop} (L : Laws P) : AtRow P 111495 124416 :=
  splitTwo (r:=111495) (h:=124416) (l09686 L) (branch05483 L)


theorem branch05485 {P : Nat → Prop} (L : Laws P) : AtRow P 28551 41472 :=
  splitThree (r:=28551) (h:=41472) (l04642 L) (l04643 L) (branch05484 L)


theorem branch05486 {P : Nat → Prop} (L : Laws P) : AtRow P 903 13824 :=
  splitThree (r:=903) (h:=13824) (branch05481 L) (branch05482 L) (branch05485 L)


theorem branch05487 {P : Nat → Prop} (L : Laws P) : AtRow P 7815 13824 :=
  splitThree (r:=7815) (h:=13824) (l01100 L) (l01098 L) (l01099 L)


theorem branch05488 {P : Nat → Prop} (L : Laws P) : AtRow P 903 6912 :=
  splitTwo (r:=903) (h:=6912) (branch05486 L) (branch05487 L)


theorem branch05489 {P : Nat → Prop} (L : Laws P) : AtRow P 4359 41472 :=
  splitThree (r:=4359) (h:=41472) (l04640 L) (l08099 L) (l08100 L)


theorem branch05490 {P : Nat → Prop} (L : Laws P) : AtRow P 18183 124416 :=
  splitTwo (r:=18183) (h:=124416) (l09687 L) (l09688 L)


theorem branch05491 {P : Nat → Prop} (L : Laws P) : AtRow P 59655 124416 :=
  splitTwo (r:=59655) (h:=124416) (l09689 L) (l09690 L)


theorem branch05492 {P : Nat → Prop} (L : Laws P) : AtRow P 18183 41472 :=
  splitThree (r:=18183) (h:=41472) (branch05490 L) (branch05491 L) (l04644 L)


theorem branch05493 {P : Nat → Prop} (L : Laws P) : AtRow P 32007 124416 :=
  splitTwo (r:=32007) (h:=124416) (l09684 L) (l09685 L)


theorem branch05494 {P : Nat → Prop} (L : Laws P) : AtRow P 32007 41472 :=
  splitThree (r:=32007) (h:=41472) (branch05493 L) (l04638 L) (l04639 L)


theorem branch05495 {P : Nat → Prop} (L : Laws P) : AtRow P 4359 13824 :=
  splitThree (r:=4359) (h:=13824) (branch05489 L) (branch05492 L) (branch05494 L)


theorem branch05496 {P : Nat → Prop} (L : Laws P) : AtRow P 11271 41472 :=
  splitThree (r:=11271) (h:=41472) (l04636 L) (l04637 L) (l08098 L)


theorem branch05497 {P : Nat → Prop} (L : Laws P) : AtRow P 25095 41472 :=
  splitThree (r:=25095) (h:=41472) (l08101 L) (l04641 L) (l08102 L)


theorem branch05498 {P : Nat → Prop} (L : Laws P) : AtRow P 38919 41472 :=
  splitThree (r:=38919) (h:=41472) (l04645 L) (l08106 L) (l08107 L)


theorem branch05499 {P : Nat → Prop} (L : Laws P) : AtRow P 11271 13824 :=
  splitThree (r:=11271) (h:=13824) (branch05496 L) (branch05497 L) (branch05498 L)


theorem branch05500 {P : Nat → Prop} (L : Laws P) : AtRow P 4359 6912 :=
  splitTwo (r:=4359) (h:=6912) (branch05495 L) (branch05499 L)


theorem branch05501 {P : Nat → Prop} (L : Laws P) : AtRow P 903 3456 :=
  splitTwo (r:=903) (h:=3456) (branch05488 L) (branch05500 L)


theorem branch05502 {P : Nat → Prop} (L : Laws P) : AtRow P 2055 41472 :=
  splitThree (r:=2055) (h:=41472) (l04646 L) (l08108 L) (l08109 L)


theorem branch05503 {P : Nat → Prop} (L : Laws P) : AtRow P 15879 41472 :=
  splitThree (r:=15879) (h:=41472) (l04652 L) (l04653 L) (l04654 L)


theorem branch05504 {P : Nat → Prop} (L : Laws P) : AtRow P 29703 41472 :=
  splitThree (r:=29703) (h:=41472) (l08116 L) (l08117 L) (l08118 L)


theorem branch05505 {P : Nat → Prop} (L : Laws P) : AtRow P 2055 13824 :=
  splitThree (r:=2055) (h:=13824) (branch05502 L) (branch05503 L) (branch05504 L)


theorem branch05506 {P : Nat → Prop} (L : Laws P) : AtRow P 8967 41472 :=
  splitThree (r:=8967) (h:=41472) (l08113 L) (l08114 L) (l08115 L)


theorem branch05507 {P : Nat → Prop} (L : Laws P) : AtRow P 22791 41472 :=
  splitThree (r:=22791) (h:=41472) (l08110 L) (l04647 L) (l08111 L)


theorem branch05508 {P : Nat → Prop} (L : Laws P) : AtRow P 36615 41472 :=
  splitThree (r:=36615) (h:=41472) (l04655 L) (l04656 L) (l04657 L)


theorem branch05509 {P : Nat → Prop} (L : Laws P) : AtRow P 8967 13824 :=
  splitThree (r:=8967) (h:=13824) (branch05506 L) (branch05507 L) (branch05508 L)


theorem branch05510 {P : Nat → Prop} (L : Laws P) : AtRow P 2055 6912 :=
  splitTwo (r:=2055) (h:=6912) (branch05505 L) (branch05509 L)


theorem branch05511 {P : Nat → Prop} (L : Laws P) : AtRow P 5511 41472 :=
  splitThree (r:=5511) (h:=41472) (l04650 L) (l04651 L) (l01454 L)


theorem branch05512 {P : Nat → Prop} (L : Laws P) : AtRow P 143751 248832 :=
  splitThree (r:=143751) (h:=248832) (l10985 L) (l10476 L) (l10986 L)


theorem branch05513 {P : Nat → Prop} (L : Laws P) : AtRow P 19335 124416 :=
  splitTwo (r:=19335) (h:=124416) (l09691 L) (branch05512 L)


theorem branch05514 {P : Nat → Prop} (L : Laws P) : AtRow P 60807 248832 :=
  splitThree (r:=60807) (h:=248832) (l10987 L) (l10477 L) (l10478 L)


theorem branch05515 {P : Nat → Prop} (L : Laws P) : AtRow P 60807 124416 :=
  splitTwo (r:=60807) (h:=124416) (branch05514 L) (l09692 L)


theorem branch05516 {P : Nat → Prop} (L : Laws P) : AtRow P 19335 41472 :=
  splitThree (r:=19335) (h:=41472) (branch05513 L) (branch05515 L) (l08119 L)


theorem branch05517 {P : Nat → Prop} (L : Laws P) : AtRow P 33159 41472 :=
  splitThree (r:=33159) (h:=41472) (l04648 L) (l04649 L) (l08112 L)


theorem branch05518 {P : Nat → Prop} (L : Laws P) : AtRow P 5511 13824 :=
  splitThree (r:=5511) (h:=13824) (branch05511 L) (branch05516 L) (branch05517 L)


theorem branch05519 {P : Nat → Prop} (L : Laws P) : AtRow P 12423 13824 :=
  splitThree (r:=12423) (h:=13824) (l01101 L) (l01102 L) (l01103 L)


theorem branch05520 {P : Nat → Prop} (L : Laws P) : AtRow P 5511 6912 :=
  splitTwo (r:=5511) (h:=6912) (branch05518 L) (branch05519 L)


theorem branch05521 {P : Nat → Prop} (L : Laws P) : AtRow P 2055 3456 :=
  splitTwo (r:=2055) (h:=3456) (branch05510 L) (branch05520 L)


theorem branch05522 {P : Nat → Prop} (L : Laws P) : AtRow P 23943 41472 :=
  splitThree (r:=23943) (h:=41472) (l01468 L) (l04731 L) (l08144 L)


theorem branch05523 {P : Nat → Prop} (L : Laws P) : AtRow P 3207 20736 :=
  splitTwo (r:=3207) (h:=20736) (l01104 L) (branch05522 L)


theorem branch05524 {P : Nat → Prop} (L : Laws P) : AtRow P 13575 124416 :=
  splitTwo (r:=13575) (h:=124416) (l09704 L) (l09705 L)


theorem branch05525 {P : Nat → Prop} (L : Laws P) : AtRow P 13575 41472 :=
  splitThree (r:=13575) (h:=41472) (branch05524 L) (l01469 L) (l04732 L)


theorem branch05526 {P : Nat → Prop} (L : Laws P) : AtRow P 34311 41472 :=
  splitThree (r:=34311) (h:=41472) (l04733 L) (l08145 L) (l01470 L)


theorem branch05527 {P : Nat → Prop} (L : Laws P) : AtRow P 13575 20736 :=
  splitTwo (r:=13575) (h:=20736) (branch05525 L) (branch05526 L)


theorem branch05528 {P : Nat → Prop} (L : Laws P) : AtRow P 3207 10368 :=
  splitTwo (r:=3207) (h:=10368) (branch05523 L) (branch05527 L)


theorem branch05529 {P : Nat → Prop} (L : Laws P) : AtRow P 6663 41472 :=
  splitThree (r:=6663) (h:=41472) (l04734 L) (l04735 L) (l04736 L)


theorem branch05530 {P : Nat → Prop} (L : Laws P) : AtRow P 27399 41472 :=
  splitThree (r:=27399) (h:=41472) (l04737 L) (l04738 L) (l04739 L)


theorem branch05531 {P : Nat → Prop} (L : Laws P) : AtRow P 6663 20736 :=
  splitTwo (r:=6663) (h:=20736) (branch05529 L) (branch05530 L)


theorem branch05532 {P : Nat → Prop} (L : Laws P) : AtRow P 37767 41472 :=
  splitThree (r:=37767) (h:=41472) (l01471 L) (l04740 L) (l04741 L)


theorem branch05533 {P : Nat → Prop} (L : Laws P) : AtRow P 17031 20736 :=
  splitTwo (r:=17031) (h:=20736) (l01105 L) (branch05532 L)


theorem branch05534 {P : Nat → Prop} (L : Laws P) : AtRow P 6663 10368 :=
  splitTwo (r:=6663) (h:=10368) (branch05531 L) (branch05533 L)


theorem branch05535 {P : Nat → Prop} (L : Laws P) : AtRow P 3207 3456 :=
  splitThree (r:=3207) (h:=3456) (branch05528 L) (branch05534 L) (l00267 L)


theorem branch05536 {P : Nat → Prop} (L : Laws P) : AtRow P 903 1152 :=
  splitThree (r:=903) (h:=1152) (branch05501 L) (branch05521 L) (branch05535 L)


theorem branch05537 {P : Nat → Prop} (L : Laws P) : AtRow P 135 384 :=
  splitThree (r:=135) (h:=384) (branch05417 L) (branch05476 L) (branch05536 L)


theorem branch05538 {P : Nat → Prop} (L : Laws P) : AtRow P 327 1152 :=
  splitThree (r:=327) (h:=1152) (l00168 L) (l00169 L) (l00167 L)


theorem branch05539 {P : Nat → Prop} (L : Laws P) : AtRow P 711 1152 :=
  splitThree (r:=711) (h:=1152) (l00178 L) (l00176 L) (l00177 L)


theorem branch05540 {P : Nat → Prop} (L : Laws P) : AtRow P 1095 1152 :=
  splitThree (r:=1095) (h:=1152) (l00164 L) (l00165 L) (l00166 L)


theorem branch05541 {P : Nat → Prop} (L : Laws P) : AtRow P 327 384 :=
  splitThree (r:=327) (h:=384) (branch05538 L) (branch05539 L) (branch05540 L)


theorem branch05542 {P : Nat → Prop} (L : Laws P) : AtRow P 135 192 :=
  splitTwo (r:=135) (h:=192) (branch05537 L) (branch05541 L)


theorem branch05543 {P : Nat → Prop} (L : Laws P) : AtRow P 39 96 :=
  splitTwo (r:=39) (h:=96) (branch05371 L) (branch05542 L)


theorem branch05544 {P : Nat → Prop} (L : Laws P) : AtRow P 87 96 :=
  splitThree (r:=87) (h:=96) (l00028 L) (l00029 L) (l00030 L)


theorem branch05545 {P : Nat → Prop} (L : Laws P) : AtRow P 39 48 :=
  splitTwo (r:=39) (h:=48) (branch05543 L) (branch05544 L)


theorem branch05546 {P : Nat → Prop} (L : Laws P) : AtRow P 15 24 :=
  splitTwo (r:=15) (h:=24) (branch04937 L) (branch05545 L)


theorem branch05547 {P : Nat → Prop} (L : Laws P) : AtRow P 3 12 :=
  splitTwo (r:=3) (h:=12) (branch03981 L) (branch05546 L)


theorem branch05548 {P : Nat → Prop} (L : Laws P) : AtRow P 1285663 1492992 :=
  splitThree (r:=1285663) (h:=1492992) (l11742 L) (l11872 L) (l11873 L)


theorem branch05549 {P : Nat → Prop} (L : Laws P) : AtRow P 539167 746496 :=
  splitTwo (r:=539167) (h:=746496) (l11393 L) (branch05548 L)


theorem branch05550 {P : Nat → Prop} (L : Laws P) : AtRow P 41503 248832 :=
  splitThree (r:=41503) (h:=248832) (l10600 L) (l10601 L) (branch05549 L)


theorem branch05551 {P : Nat → Prop} (L : Laws P) : AtRow P 165919 746496 :=
  splitTwo (r:=165919) (h:=746496) (l11394 L) (l11395 L)


theorem branch05552 {P : Nat → Prop} (L : Laws P) : AtRow P 165919 248832 :=
  splitThree (r:=165919) (h:=248832) (branch05551 L) (l10602 L) (l10603 L)


theorem branch05553 {P : Nat → Prop} (L : Laws P) : AtRow P 41503 124416 :=
  splitTwo (r:=41503) (h:=124416) (branch05550 L) (branch05552 L)


theorem branch05554 {P : Nat → Prop} (L : Laws P) : AtRow P 207391 746496 :=
  splitTwo (r:=207391) (h:=746496) (l11396 L) (l11397 L)


theorem branch05555 {P : Nat → Prop} (L : Laws P) : AtRow P 705055 746496 :=
  splitTwo (r:=705055) (h:=746496) (l11398 L) (l11399 L)


theorem branch05556 {P : Nat → Prop} (L : Laws P) : AtRow P 207391 248832 :=
  splitThree (r:=207391) (h:=248832) (branch05554 L) (l10604 L) (branch05555 L)


theorem branch05557 {P : Nat → Prop} (L : Laws P) : AtRow P 82975 124416 :=
  splitTwo (r:=82975) (h:=124416) (l09776 L) (branch05556 L)


theorem branch05558 {P : Nat → Prop} (L : Laws P) : AtRow P 31 41472 :=
  splitThree (r:=31) (h:=41472) (l08635 L) (branch05553 L) (branch05557 L)


theorem branch05559 {P : Nat → Prop} (L : Laws P) : AtRow P 55327 248832 :=
  splitThree (r:=55327) (h:=248832) (l11013 L) (l11014 L) (l11015 L)


theorem branch05560 {P : Nat → Prop} (L : Laws P) : AtRow P 179743 497664 :=
  splitThree (r:=179743) (h:=497664) (l11400 L) (l11404 L) (l11403 L)


theorem branch05561 {P : Nat → Prop} (L : Laws P) : AtRow P 428575 497664 :=
  splitThree (r:=428575) (h:=497664) (l11402 L) (l11401 L) (l11405 L)


theorem branch05562 {P : Nat → Prop} (L : Laws P) : AtRow P 179743 248832 :=
  splitTwo (r:=179743) (h:=248832) (branch05560 L) (branch05561 L)


theorem branch05563 {P : Nat → Prop} (L : Laws P) : AtRow P 55327 124416 :=
  splitTwo (r:=55327) (h:=124416) (branch05559 L) (branch05562 L)


theorem branch05564 {P : Nat → Prop} (L : Laws P) : AtRow P 96799 746496 :=
  splitTwo (r:=96799) (h:=746496) (l11406 L) (l11407 L)


theorem branch05565 {P : Nat → Prop} (L : Laws P) : AtRow P 96799 248832 :=
  splitThree (r:=96799) (h:=248832) (branch05564 L) (l10605 L) (l10606 L)


theorem branch05566 {P : Nat → Prop} (L : Laws P) : AtRow P 96799 124416 :=
  splitTwo (r:=96799) (h:=124416) (branch05565 L) (l09777 L)


theorem branch05567 {P : Nat → Prop} (L : Laws P) : AtRow P 13855 41472 :=
  splitThree (r:=13855) (h:=41472) (l05312 L) (branch05563 L) (branch05566 L)


theorem branch05568 {P : Nat → Prop} (L : Laws P) : AtRow P 27679 41472 :=
  splitThree (r:=27679) (h:=41472) (l08643 L) (l08644 L) (l05315 L)


theorem branch05569 {P : Nat → Prop} (L : Laws P) : AtRow P 31 13824 :=
  splitThree (r:=31) (h:=13824) (branch05558 L) (branch05567 L) (branch05568 L)


theorem branch05570 {P : Nat → Prop} (L : Laws P) : AtRow P 6943 41472 :=
  splitThree (r:=6943) (h:=41472) (l08641 L) (l05314 L) (l08642 L)


theorem branch05571 {P : Nat → Prop} (L : Laws P) : AtRow P 20767 41472 :=
  splitThree (r:=20767) (h:=41472) (l08636 L) (l08637 L) (l05302 L)


theorem branch05572 {P : Nat → Prop} (L : Laws P) : AtRow P 34591 248832 :=
  splitThree (r:=34591) (h:=248832) (l10607 L) (l10608 L) (l10609 L)


theorem branch05573 {P : Nat → Prop} (L : Laws P) : AtRow P 34591 124416 :=
  splitTwo (r:=34591) (h:=124416) (branch05572 L) (l09778 L)


theorem branch05574 {P : Nat → Prop} (L : Laws P) : AtRow P 615199 746496 :=
  splitTwo (r:=615199) (h:=746496) (l11408 L) (l11409 L)


theorem branch05575 {P : Nat → Prop} (L : Laws P) : AtRow P 117535 248832 :=
  splitThree (r:=117535) (h:=248832) (l10610 L) (l10611 L) (branch05574 L)


theorem branch05576 {P : Nat → Prop} (L : Laws P) : AtRow P 241951 248832 :=
  splitThree (r:=241951) (h:=248832) (l10612 L) (l10613 L) (l10614 L)


theorem branch05577 {P : Nat → Prop} (L : Laws P) : AtRow P 117535 124416 :=
  splitTwo (r:=117535) (h:=124416) (branch05575 L) (branch05576 L)


theorem branch05578 {P : Nat → Prop} (L : Laws P) : AtRow P 34591 41472 :=
  splitThree (r:=34591) (h:=41472) (branch05573 L) (l05313 L) (branch05577 L)


theorem branch05579 {P : Nat → Prop} (L : Laws P) : AtRow P 6943 13824 :=
  splitThree (r:=6943) (h:=13824) (branch05570 L) (branch05571 L) (branch05578 L)


theorem branch05580 {P : Nat → Prop} (L : Laws P) : AtRow P 31 6912 :=
  splitTwo (r:=31) (h:=6912) (branch05569 L) (branch05579 L)


theorem branch05581 {P : Nat → Prop} (L : Laws P) : AtRow P 3487 41472 :=
  splitThree (r:=3487) (h:=41472) (l05308 L) (l05309 L) (l05310 L)


theorem branch05582 {P : Nat → Prop} (L : Laws P) : AtRow P 17311 41472 :=
  splitThree (r:=17311) (h:=41472) (l05316 L) (l05317 L) (l05318 L)


theorem branch05583 {P : Nat → Prop} (L : Laws P) : AtRow P 31135 41472 :=
  splitThree (r:=31135) (h:=41472) (l05305 L) (l05306 L) (l05307 L)


theorem branch05584 {P : Nat → Prop} (L : Laws P) : AtRow P 3487 13824 :=
  splitThree (r:=3487) (h:=13824) (branch05581 L) (branch05582 L) (branch05583 L)


theorem branch05585 {P : Nat → Prop} (L : Laws P) : AtRow P 10399 41472 :=
  splitThree (r:=10399) (h:=41472) (l08638 L) (l05303 L) (l05304 L)


theorem branch05586 {P : Nat → Prop} (L : Laws P) : AtRow P 24223 41472 :=
  splitThree (r:=24223) (h:=41472) (l08639 L) (l08640 L) (l05311 L)


theorem branch05587 {P : Nat → Prop} (L : Laws P) : AtRow P 38047 41472 :=
  splitThree (r:=38047) (h:=41472) (l05319 L) (l05320 L) (l05321 L)


theorem branch05588 {P : Nat → Prop} (L : Laws P) : AtRow P 10399 13824 :=
  splitThree (r:=10399) (h:=13824) (branch05585 L) (branch05586 L) (branch05587 L)


theorem branch05589 {P : Nat → Prop} (L : Laws P) : AtRow P 3487 6912 :=
  splitTwo (r:=3487) (h:=6912) (branch05584 L) (branch05588 L)


theorem branch05590 {P : Nat → Prop} (L : Laws P) : AtRow P 31 3456 :=
  splitTwo (r:=31) (h:=3456) (branch05580 L) (branch05589 L)


theorem branch05591 {P : Nat → Prop} (L : Laws P) : AtRow P 84127 124416 :=
  splitTwo (r:=84127) (h:=124416) (l09785 L) (l09786 L)


theorem branch05592 {P : Nat → Prop} (L : Laws P) : AtRow P 1183 41472 :=
  splitThree (r:=1183) (h:=41472) (l08681 L) (l05339 L) (branch05591 L)


theorem branch05593 {P : Nat → Prop} (L : Laws P) : AtRow P 21919 41472 :=
  splitThree (r:=21919) (h:=41472) (l05340 L) (l05341 L) (l05342 L)


theorem branch05594 {P : Nat → Prop} (L : Laws P) : AtRow P 1183 20736 :=
  splitTwo (r:=1183) (h:=20736) (branch05592 L) (branch05593 L)


theorem branch05595 {P : Nat → Prop} (L : Laws P) : AtRow P 58735903 107495424 :=
  splitThree (r:=58735903) (h:=107495424) (l12173 L) (l12174 L) (l12175 L)


theorem branch05596 {P : Nat → Prop} (L : Laws P) : AtRow P 4988191 53747712 :=
  splitTwo (r:=4988191) (h:=53747712) (l12153 L) (branch05595 L)


theorem branch05597 {P : Nat → Prop} (L : Laws P) : AtRow P 4988191 26873856 :=
  splitTwo (r:=4988191) (h:=26873856) (branch05596 L) (l12097 L)


theorem branch05598 {P : Nat → Prop} (L : Laws P) : AtRow P 4988191 8957952 :=
  splitThree (r:=4988191) (h:=8957952) (branch05597 L) (l12044 L) (l12045 L)


theorem branch05599 {P : Nat → Prop} (L : Laws P) : AtRow P 509215 4478976 :=
  splitTwo (r:=509215) (h:=4478976) (l11942 L) (branch05598 L)


theorem branch05600 {P : Nat → Prop} (L : Laws P) : AtRow P 2002207 8957952 :=
  splitThree (r:=2002207) (h:=8957952) (l12046 L) (l12047 L) (l12048 L)


theorem branch05601 {P : Nat → Prop} (L : Laws P) : AtRow P 2002207 4478976 :=
  splitTwo (r:=2002207) (h:=4478976) (branch05600 L) (l11943 L)


theorem branch05602 {P : Nat → Prop} (L : Laws P) : AtRow P 509215 1492992 :=
  splitThree (r:=509215) (h:=1492992) (branch05599 L) (branch05601 L) (l11756 L)


theorem branch05603 {P : Nat → Prop} (L : Laws P) : AtRow P 509215 746496 :=
  splitTwo (r:=509215) (h:=746496) (branch05602 L) (l11433 L)


theorem branch05604 {P : Nat → Prop} (L : Laws P) : AtRow P 11551 248832 :=
  splitThree (r:=11551) (h:=248832) (l10680 L) (l11038 L) (branch05603 L)


theorem branch05605 {P : Nat → Prop} (L : Laws P) : AtRow P 11551 124416 :=
  splitTwo (r:=11551) (h:=124416) (branch05604 L) (l09787 L)


theorem branch05606 {P : Nat → Prop} (L : Laws P) : AtRow P 592159 746496 :=
  splitTwo (r:=592159) (h:=746496) (l11434 L) (l11435 L)


theorem branch05607 {P : Nat → Prop} (L : Laws P) : AtRow P 94495 248832 :=
  splitThree (r:=94495) (h:=248832) (l10681 L) (l10682 L) (branch05606 L)


theorem branch05608 {P : Nat → Prop} (L : Laws P) : AtRow P 94495 124416 :=
  splitTwo (r:=94495) (h:=124416) (branch05607 L) (l09788 L)


theorem branch05609 {P : Nat → Prop} (L : Laws P) : AtRow P 11551 41472 :=
  splitThree (r:=11551) (h:=41472) (branch05605 L) (l08682 L) (branch05608 L)


theorem branch05610 {P : Nat → Prop} (L : Laws P) : AtRow P 778783 1492992 :=
  splitThree (r:=778783) (h:=1492992) (l11757 L) (l11758 L) (l11759 L)


theorem branch05611 {P : Nat → Prop} (L : Laws P) : AtRow P 32287 746496 :=
  splitTwo (r:=32287) (h:=746496) (l11436 L) (branch05610 L)


theorem branch05612 {P : Nat → Prop} (L : Laws P) : AtRow P 32287 248832 :=
  splitThree (r:=32287) (h:=248832) (branch05611 L) (l10683 L) (l10684 L)


theorem branch05613 {P : Nat → Prop} (L : Laws P) : AtRow P 32214559 53747712 :=
  splitTwo (r:=32214559) (h:=53747712) (l12158 L) (l12159 L)


theorem branch05614 {P : Nat → Prop} (L : Laws P) : AtRow P 5340703 26873856 :=
  splitTwo (r:=5340703) (h:=26873856) (l12100 L) (branch05613 L)


theorem branch05615 {P : Nat → Prop} (L : Laws P) : AtRow P 5340703 8957952 :=
  splitThree (r:=5340703) (h:=8957952) (branch05614 L) (l12050 L) (l12051 L)


theorem branch05616 {P : Nat → Prop} (L : Laws P) : AtRow P 861727 4478976 :=
  splitTwo (r:=861727) (h:=4478976) (l11945 L) (branch05615 L)


theorem branch05617 {P : Nat → Prop} (L : Laws P) : AtRow P 3847711 4478976 :=
  splitTwo (r:=3847711) (h:=4478976) (l11946 L) (l11947 L)


theorem branch05618 {P : Nat → Prop} (L : Laws P) : AtRow P 861727 1492992 :=
  splitThree (r:=861727) (h:=1492992) (branch05616 L) (l11765 L) (branch05617 L)


theorem branch05619 {P : Nat → Prop} (L : Laws P) : AtRow P 115231 746496 :=
  splitTwo (r:=115231) (h:=746496) (l11441 L) (branch05618 L)


theorem branch05620 {P : Nat → Prop} (L : Laws P) : AtRow P 115231 248832 :=
  splitThree (r:=115231) (h:=248832) (branch05619 L) (l11039 L) (l11040 L)


theorem branch05621 {P : Nat → Prop} (L : Laws P) : AtRow P 31799839 53747712 :=
  splitTwo (r:=31799839) (h:=53747712) (l12154 L) (l12155 L)


theorem branch05622 {P : Nat → Prop} (L : Laws P) : AtRow P 4925983 26873856 :=
  splitTwo (r:=4925983) (h:=26873856) (l12098 L) (branch05621 L)


theorem branch05623 {P : Nat → Prop} (L : Laws P) : AtRow P 13883935 53747712 :=
  splitTwo (r:=13883935) (h:=53747712) (l12156 L) (l12157 L)


theorem branch05624 {P : Nat → Prop} (L : Laws P) : AtRow P 13883935 26873856 :=
  splitTwo (r:=13883935) (h:=26873856) (branch05623 L) (l12099 L)


theorem branch05625 {P : Nat → Prop} (L : Laws P) : AtRow P 4925983 8957952 :=
  splitThree (r:=4925983) (h:=8957952) (branch05622 L) (branch05624 L) (l12049 L)


theorem branch05626 {P : Nat → Prop} (L : Laws P) : AtRow P 447007 4478976 :=
  splitTwo (r:=447007) (h:=4478976) (l11944 L) (branch05625 L)


theorem branch05627 {P : Nat → Prop} (L : Laws P) : AtRow P 447007 1492992 :=
  splitThree (r:=447007) (h:=1492992) (branch05626 L) (l11763 L) (l11764 L)


theorem branch05628 {P : Nat → Prop} (L : Laws P) : AtRow P 447007 746496 :=
  splitTwo (r:=447007) (h:=746496) (branch05627 L) (l11438 L)


theorem branch05629 {P : Nat → Prop} (L : Laws P) : AtRow P 695839 746496 :=
  splitTwo (r:=695839) (h:=746496) (l11439 L) (l11440 L)


theorem branch05630 {P : Nat → Prop} (L : Laws P) : AtRow P 198175 248832 :=
  splitThree (r:=198175) (h:=248832) (l10687 L) (branch05628 L) (branch05629 L)


theorem branch05631 {P : Nat → Prop} (L : Laws P) : AtRow P 32287 82944 :=
  splitThree (r:=32287) (h:=82944) (branch05612 L) (branch05620 L) (branch05630 L)


theorem branch05632 {P : Nat → Prop} (L : Laws P) : AtRow P 405535 1492992 :=
  splitThree (r:=405535) (h:=1492992) (l11760 L) (l11761 L) (l11762 L)


theorem branch05633 {P : Nat → Prop} (L : Laws P) : AtRow P 405535 746496 :=
  splitTwo (r:=405535) (h:=746496) (branch05632 L) (l11437 L)


theorem branch05634 {P : Nat → Prop} (L : Laws P) : AtRow P 156703 248832 :=
  splitThree (r:=156703) (h:=248832) (l10685 L) (branch05633 L) (l10686 L)


theorem branch05635 {P : Nat → Prop} (L : Laws P) : AtRow P 4220959 4478976 :=
  splitTwo (r:=4220959) (h:=4478976) (l11948 L) (l11949 L)


theorem branch05636 {P : Nat → Prop} (L : Laws P) : AtRow P 1234975 1492992 :=
  splitThree (r:=1234975) (h:=1492992) (l11766 L) (l11877 L) (branch05635 L)


theorem branch05637 {P : Nat → Prop} (L : Laws P) : AtRow P 488479 746496 :=
  splitTwo (r:=488479) (h:=746496) (l11442 L) (branch05636 L)


theorem branch05638 {P : Nat → Prop} (L : Laws P) : AtRow P 239647 248832 :=
  splitThree (r:=239647) (h:=248832) (l11041 L) (branch05637 L) (l11042 L)


theorem branch05639 {P : Nat → Prop} (L : Laws P) : AtRow P 73759 82944 :=
  splitThree (r:=73759) (h:=82944) (l09789 L) (branch05634 L) (branch05638 L)


theorem branch05640 {P : Nat → Prop} (L : Laws P) : AtRow P 32287 41472 :=
  splitTwo (r:=32287) (h:=41472) (branch05631 L) (branch05639 L)


theorem branch05641 {P : Nat → Prop} (L : Laws P) : AtRow P 11551 20736 :=
  splitTwo (r:=11551) (h:=20736) (branch05609 L) (branch05640 L)


theorem branch05642 {P : Nat → Prop} (L : Laws P) : AtRow P 1183 10368 :=
  splitTwo (r:=1183) (h:=10368) (branch05594 L) (branch05641 L)


theorem branch05643 {P : Nat → Prop} (L : Laws P) : AtRow P 8095 41472 :=
  splitThree (r:=8095) (h:=41472) (l05343 L) (l05344 L) (l05345 L)


theorem branch05644 {P : Nat → Prop} (L : Laws P) : AtRow P 28831 41472 :=
  splitThree (r:=28831) (h:=41472) (l05346 L) (l05347 L) (l05348 L)


theorem branch05645 {P : Nat → Prop} (L : Laws P) : AtRow P 8095 20736 :=
  splitTwo (r:=8095) (h:=20736) (branch05643 L) (branch05644 L)


theorem branch05646 {P : Nat → Prop} (L : Laws P) : AtRow P 599071 746496 :=
  splitTwo (r:=599071) (h:=746496) (l11448 L) (l11449 L)


theorem branch05647 {P : Nat → Prop} (L : Laws P) : AtRow P 101407 248832 :=
  splitThree (r:=101407) (h:=248832) (l10693 L) (l10694 L) (branch05646 L)


theorem branch05648 {P : Nat → Prop} (L : Laws P) : AtRow P 184351 248832 :=
  splitThree (r:=184351) (h:=248832) (l10690 L) (l10691 L) (l10692 L)


theorem branch05649 {P : Nat → Prop} (L : Laws P) : AtRow P 18463 82944 :=
  splitThree (r:=18463) (h:=82944) (l09790 L) (branch05647 L) (branch05648 L)


theorem branch05650 {P : Nat → Prop} (L : Laws P) : AtRow P 308767 746496 :=
  splitTwo (r:=308767) (h:=746496) (l11446 L) (l11447 L)


theorem branch05651 {P : Nat → Prop} (L : Laws P) : AtRow P 59935 248832 :=
  splitThree (r:=59935) (h:=248832) (l10688 L) (branch05650 L) (l10689 L)


theorem branch05652 {P : Nat → Prop} (L : Laws P) : AtRow P 142879 497664 :=
  splitThree (r:=142879) (h:=497664) (l11443 L) (l11445 L) (l11444 L)


theorem branch05653 {P : Nat → Prop} (L : Laws P) : AtRow P 391711 1492992 :=
  splitThree (r:=391711) (h:=1492992) (l11770 L) (l11771 L) (l11772 L)


theorem branch05654 {P : Nat → Prop} (L : Laws P) : AtRow P 889375 1492992 :=
  splitThree (r:=889375) (h:=1492992) (l11767 L) (l11768 L) (l11769 L)


theorem branch05655 {P : Nat → Prop} (L : Laws P) : AtRow P 1387039 1492992 :=
  splitThree (r:=1387039) (h:=1492992) (l11773 L) (l11774 L) (l11775 L)


theorem branch05656 {P : Nat → Prop} (L : Laws P) : AtRow P 391711 497664 :=
  splitThree (r:=391711) (h:=497664) (branch05653 L) (branch05654 L) (branch05655 L)


theorem branch05657 {P : Nat → Prop} (L : Laws P) : AtRow P 142879 248832 :=
  splitTwo (r:=142879) (h:=248832) (branch05652 L) (branch05656 L)


theorem branch05658 {P : Nat → Prop} (L : Laws P) : AtRow P 225823 746496 :=
  splitTwo (r:=225823) (h:=746496) (l11450 L) (l11451 L)


theorem branch05659 {P : Nat → Prop} (L : Laws P) : AtRow P 225823 248832 :=
  splitThree (r:=225823) (h:=248832) (branch05658 L) (l10695 L) (l10696 L)


theorem branch05660 {P : Nat → Prop} (L : Laws P) : AtRow P 59935 82944 :=
  splitThree (r:=59935) (h:=82944) (branch05651 L) (branch05657 L) (branch05659 L)


theorem branch05661 {P : Nat → Prop} (L : Laws P) : AtRow P 18463 41472 :=
  splitTwo (r:=18463) (h:=41472) (branch05649 L) (branch05660 L)


theorem branch05662 {P : Nat → Prop} (L : Laws P) : AtRow P 2361631 4478976 :=
  splitTwo (r:=2361631) (h:=4478976) (l11950 L) (l11951 L)


theorem branch05663 {P : Nat → Prop} (L : Laws P) : AtRow P 868639 1492992 :=
  splitThree (r:=868639) (h:=1492992) (l11782 L) (branch05662 L) (l11878 L)


theorem branch05664 {P : Nat → Prop} (L : Laws P) : AtRow P 122143 746496 :=
  splitTwo (r:=122143) (h:=746496) (l11454 L) (branch05663 L)


theorem branch05665 {P : Nat → Prop} (L : Laws P) : AtRow P 122143 248832 :=
  splitThree (r:=122143) (h:=248832) (branch05664 L) (l10703 L) (l10704 L)


theorem branch05666 {P : Nat → Prop} (L : Laws P) : AtRow P 205087 1492992 :=
  splitThree (r:=205087) (h:=1492992) (l11776 L) (l11777 L) (l11778 L)


theorem branch05667 {P : Nat → Prop} (L : Laws P) : AtRow P 951583 1492992 :=
  splitThree (r:=951583) (h:=1492992) (l11779 L) (l11780 L) (l11781 L)


theorem branch05668 {P : Nat → Prop} (L : Laws P) : AtRow P 205087 746496 :=
  splitTwo (r:=205087) (h:=746496) (branch05666 L) (branch05667 L)


theorem branch05669 {P : Nat → Prop} (L : Laws P) : AtRow P 205087 248832 :=
  splitThree (r:=205087) (h:=248832) (branch05668 L) (l10701 L) (l10702 L)


theorem branch05670 {P : Nat → Prop} (L : Laws P) : AtRow P 39199 82944 :=
  splitThree (r:=39199) (h:=82944) (l09791 L) (branch05665 L) (branch05669 L)


theorem branch05671 {P : Nat → Prop} (L : Laws P) : AtRow P 578335 746496 :=
  splitTwo (r:=578335) (h:=746496) (l11452 L) (l11453 L)


theorem branch05672 {P : Nat → Prop} (L : Laws P) : AtRow P 80671 248832 :=
  splitThree (r:=80671) (h:=248832) (l11043 L) (l10700 L) (branch05671 L)


theorem branch05673 {P : Nat → Prop} (L : Laws P) : AtRow P 163615 248832 :=
  splitThree (r:=163615) (h:=248832) (l10697 L) (l10698 L) (l10699 L)


theorem branch05674 {P : Nat → Prop} (L : Laws P) : AtRow P 495391 746496 :=
  splitTwo (r:=495391) (h:=746496) (l11455 L) (l11456 L)


theorem branch05675 {P : Nat → Prop} (L : Laws P) : AtRow P 246559 248832 :=
  splitThree (r:=246559) (h:=248832) (l10705 L) (branch05674 L) (l10706 L)


theorem branch05676 {P : Nat → Prop} (L : Laws P) : AtRow P 80671 82944 :=
  splitThree (r:=80671) (h:=82944) (branch05672 L) (branch05673 L) (branch05675 L)


theorem branch05677 {P : Nat → Prop} (L : Laws P) : AtRow P 39199 41472 :=
  splitTwo (r:=39199) (h:=41472) (branch05670 L) (branch05676 L)


theorem branch05678 {P : Nat → Prop} (L : Laws P) : AtRow P 18463 20736 :=
  splitTwo (r:=18463) (h:=20736) (branch05661 L) (branch05677 L)


theorem branch05679 {P : Nat → Prop} (L : Laws P) : AtRow P 8095 10368 :=
  splitTwo (r:=8095) (h:=10368) (branch05645 L) (branch05678 L)


theorem branch05680 {P : Nat → Prop} (L : Laws P) : AtRow P 1183 3456 :=
  splitThree (r:=1183) (h:=3456) (branch05642 L) (l00273 L) (branch05679 L)


theorem branch05681 {P : Nat → Prop} (L : Laws P) : AtRow P 2335 41472 :=
  splitThree (r:=2335) (h:=41472) (l05349 L) (l05350 L) (l05351 L)


theorem branch05682 {P : Nat → Prop} (L : Laws P) : AtRow P 23071 41472 :=
  splitThree (r:=23071) (h:=41472) (l05352 L) (l05353 L) (l05354 L)


theorem branch05683 {P : Nat → Prop} (L : Laws P) : AtRow P 2335 20736 :=
  splitTwo (r:=2335) (h:=20736) (branch05681 L) (branch05682 L)


theorem branch05684 {P : Nat → Prop} (L : Laws P) : AtRow P 2335 10368 :=
  splitTwo (r:=2335) (h:=10368) (branch05683 L) (l00642 L)


theorem branch05685 {P : Nat → Prop} (L : Laws P) : AtRow P 9247 41472 :=
  splitThree (r:=9247) (h:=41472) (l05355 L) (l05356 L) (l05357 L)


theorem branch05686 {P : Nat → Prop} (L : Laws P) : AtRow P 29983 41472 :=
  splitThree (r:=29983) (h:=41472) (l05358 L) (l05359 L) (l05360 L)


theorem branch05687 {P : Nat → Prop} (L : Laws P) : AtRow P 9247 20736 :=
  splitTwo (r:=9247) (h:=20736) (branch05685 L) (branch05686 L)


theorem branch05688 {P : Nat → Prop} (L : Laws P) : AtRow P 9247 10368 :=
  splitTwo (r:=9247) (h:=10368) (branch05687 L) (l00643 L)


theorem branch05689 {P : Nat → Prop} (L : Laws P) : AtRow P 2335 3456 :=
  splitThree (r:=2335) (h:=3456) (branch05684 L) (l00291 L) (branch05688 L)


theorem branch05690 {P : Nat → Prop} (L : Laws P) : AtRow P 31 1152 :=
  splitThree (r:=31) (h:=1152) (branch05590 L) (branch05680 L) (branch05689 L)


theorem branch05691 {P : Nat → Prop} (L : Laws P) : AtRow P 607 1152 :=
  splitThree (r:=607) (h:=1152) (l00181 L) (l00179 L) (l00180 L)


theorem branch05692 {P : Nat → Prop} (L : Laws P) : AtRow P 31 576 :=
  splitTwo (r:=31) (h:=576) (branch05690 L) (branch05691 L)


theorem branch05693 {P : Nat → Prop} (L : Laws P) : AtRow P 10687 41472 :=
  splitThree (r:=10687) (h:=41472) (l05333 L) (l08670 L) (l08671 L)


theorem branch05694 {P : Nat → Prop} (L : Laws P) : AtRow P 31423 248832 :=
  splitThree (r:=31423) (h:=248832) (l10644 L) (l10645 L) (l11028 L)


theorem branch05695 {P : Nat → Prop} (L : Laws P) : AtRow P 155839 248832 :=
  splitThree (r:=155839) (h:=248832) (l11029 L) (l10646 L) (l10647 L)


theorem branch05696 {P : Nat → Prop} (L : Laws P) : AtRow P 31423 124416 :=
  splitTwo (r:=31423) (h:=124416) (branch05694 L) (branch05695 L)


theorem branch05697 {P : Nat → Prop} (L : Laws P) : AtRow P 612031 1492992 :=
  splitThree (r:=612031) (h:=1492992) (l11875 L) (l11749 L) (l11876 L)


theorem branch05698 {P : Nat → Prop} (L : Laws P) : AtRow P 612031 746496 :=
  splitTwo (r:=612031) (h:=746496) (branch05697 L) (l11421 L)


theorem branch05699 {P : Nat → Prop} (L : Laws P) : AtRow P 114367 248832 :=
  splitThree (r:=114367) (h:=248832) (l10648 L) (l10649 L) (branch05698 L)


theorem branch05700 {P : Nat → Prop} (L : Laws P) : AtRow P 238783 746496 :=
  splitTwo (r:=238783) (h:=746496) (l11422 L) (l11423 L)


theorem branch05701 {P : Nat → Prop} (L : Laws P) : AtRow P 238783 248832 :=
  splitThree (r:=238783) (h:=248832) (branch05700 L) (l10650 L) (l10651 L)


theorem branch05702 {P : Nat → Prop} (L : Laws P) : AtRow P 114367 124416 :=
  splitTwo (r:=114367) (h:=124416) (branch05699 L) (branch05701 L)


theorem branch05703 {P : Nat → Prop} (L : Laws P) : AtRow P 31423 41472 :=
  splitThree (r:=31423) (h:=41472) (branch05696 L) (l05334 L) (branch05702 L)


theorem branch05704 {P : Nat → Prop} (L : Laws P) : AtRow P 10687 20736 :=
  splitTwo (r:=10687) (h:=20736) (branch05693 L) (branch05703 L)


theorem branch05705 {P : Nat → Prop} (L : Laws P) : AtRow P 319 10368 :=
  splitTwo (r:=319) (h:=10368) (l00640 L) (branch05704 L)


theorem branch05706 {P : Nat → Prop} (L : Laws P) : AtRow P 3775 248832 :=
  splitThree (r:=3775) (h:=248832) (l10652 L) (l11030 L) (l10653 L)


theorem branch05707 {P : Nat → Prop} (L : Laws P) : AtRow P 86719 248832 :=
  splitThree (r:=86719) (h:=248832) (l10656 L) (l10657 L) (l11033 L)


theorem branch05708 {P : Nat → Prop} (L : Laws P) : AtRow P 3775 82944 :=
  splitThree (r:=3775) (h:=82944) (branch05706 L) (branch05707 L) (l09781 L)


theorem branch05709 {P : Nat → Prop} (L : Laws P) : AtRow P 45247 248832 :=
  splitThree (r:=45247) (h:=248832) (l10655 L) (l11031 L) (l11032 L)


theorem branch05710 {P : Nat → Prop} (L : Laws P) : AtRow P 377023 746496 :=
  splitTwo (r:=377023) (h:=746496) (l11424 L) (l11425 L)


theorem branch05711 {P : Nat → Prop} (L : Laws P) : AtRow P 625855 746496 :=
  splitTwo (r:=625855) (h:=746496) (l11426 L) (l11427 L)


theorem branch05712 {P : Nat → Prop} (L : Laws P) : AtRow P 128191 248832 :=
  splitThree (r:=128191) (h:=248832) (l10654 L) (branch05710 L) (branch05711 L)


theorem branch05713 {P : Nat → Prop} (L : Laws P) : AtRow P 211135 248832 :=
  splitThree (r:=211135) (h:=248832) (l11034 L) (l10658 L) (l10659 L)


theorem branch05714 {P : Nat → Prop} (L : Laws P) : AtRow P 45247 82944 :=
  splitThree (r:=45247) (h:=82944) (branch05709 L) (branch05712 L) (branch05713 L)


theorem branch05715 {P : Nat → Prop} (L : Laws P) : AtRow P 3775 41472 :=
  splitTwo (r:=3775) (h:=41472) (branch05708 L) (branch05714 L)


theorem branch05716 {P : Nat → Prop} (L : Laws P) : AtRow P 24511 41472 :=
  splitThree (r:=24511) (h:=41472) (l08672 L) (l08673 L) (l08674 L)


theorem branch05717 {P : Nat → Prop} (L : Laws P) : AtRow P 3775 20736 :=
  splitTwo (r:=3775) (h:=20736) (branch05715 L) (branch05716 L)


theorem branch05718 {P : Nat → Prop} (L : Laws P) : AtRow P 3775 10368 :=
  splitTwo (r:=3775) (h:=10368) (branch05717 L) (l00641 L)


theorem branch05719 {P : Nat → Prop} (L : Laws P) : AtRow P 319 3456 :=
  splitThree (r:=319) (h:=3456) (branch05705 L) (branch05718 L) (l00271 L)


theorem branch05720 {P : Nat → Prop} (L : Laws P) : AtRow P 26239 41472 :=
  splitThree (r:=26239) (h:=41472) (l05335 L) (l05336 L) (l08675 L)


theorem branch05721 {P : Nat → Prop} (L : Laws P) : AtRow P 5503 20736 :=
  splitTwo (r:=5503) (h:=20736) (l01140 L) (branch05720 L)


theorem branch05722 {P : Nat → Prop} (L : Laws P) : AtRow P 15871 41472 :=
  splitThree (r:=15871) (h:=41472) (l08676 L) (l05337 L) (l01505 L)


theorem branch05723 {P : Nat → Prop} (L : Laws P) : AtRow P 36607 41472 :=
  splitThree (r:=36607) (h:=41472) (l01506 L) (l08677 L) (l05338 L)


theorem branch05724 {P : Nat → Prop} (L : Laws P) : AtRow P 15871 20736 :=
  splitTwo (r:=15871) (h:=20736) (branch05722 L) (branch05723 L)


theorem branch05725 {P : Nat → Prop} (L : Laws P) : AtRow P 5503 10368 :=
  splitTwo (r:=5503) (h:=10368) (branch05721 L) (branch05724 L)


theorem branch05726 {P : Nat → Prop} (L : Laws P) : AtRow P 8959 248832 :=
  splitThree (r:=8959) (h:=248832) (l10660 L) (l11035 L) (l10661 L)


theorem branch05727 {P : Nat → Prop} (L : Laws P) : AtRow P 8959 124416 :=
  splitTwo (r:=8959) (h:=124416) (branch05726 L) (l09782 L)


theorem branch05728 {P : Nat → Prop} (L : Laws P) : AtRow P 174847 248832 :=
  splitThree (r:=174847) (h:=248832) (l10662 L) (l10663 L) (l11036 L)


theorem branch05729 {P : Nat → Prop} (L : Laws P) : AtRow P 50431 124416 :=
  splitTwo (r:=50431) (h:=124416) (l09783 L) (branch05728 L)


theorem branch05730 {P : Nat → Prop} (L : Laws P) : AtRow P 8959 41472 :=
  splitThree (r:=8959) (h:=41472) (branch05727 L) (branch05729 L) (l08678 L)


theorem branch05731 {P : Nat → Prop} (L : Laws P) : AtRow P 112639 248832 :=
  splitThree (r:=112639) (h:=248832) (l10664 L) (l10665 L) (l10666 L)


theorem branch05732 {P : Nat → Prop} (L : Laws P) : AtRow P 237055 248832 :=
  splitThree (r:=237055) (h:=248832) (l10667 L) (l10668 L) (l10669 L)


theorem branch05733 {P : Nat → Prop} (L : Laws P) : AtRow P 112639 124416 :=
  splitTwo (r:=112639) (h:=124416) (branch05731 L) (branch05732 L)


theorem branch05734 {P : Nat → Prop} (L : Laws P) : AtRow P 29695 41472 :=
  splitThree (r:=29695) (h:=41472) (l08679 L) (l08680 L) (branch05733 L)


theorem branch05735 {P : Nat → Prop} (L : Laws P) : AtRow P 8959 20736 :=
  splitTwo (r:=8959) (h:=20736) (branch05730 L) (branch05734 L)


theorem branch05736 {P : Nat → Prop} (L : Laws P) : AtRow P 40063 248832 :=
  splitThree (r:=40063) (h:=248832) (l10670 L) (l10671 L) (l10672 L)


theorem branch05737 {P : Nat → Prop} (L : Laws P) : AtRow P 5929087 8957952 :=
  splitThree (r:=5929087) (h:=8957952) (l12041 L) (l12042 L) (l12043 L)


theorem branch05738 {P : Nat → Prop} (L : Laws P) : AtRow P 1450111 4478976 :=
  splitTwo (r:=1450111) (h:=4478976) (l11941 L) (branch05737 L)


theorem branch05739 {P : Nat → Prop} (L : Laws P) : AtRow P 1450111 1492992 :=
  splitThree (r:=1450111) (h:=1492992) (branch05738 L) (l11754 L) (l11755 L)


theorem branch05740 {P : Nat → Prop} (L : Laws P) : AtRow P 703615 746496 :=
  splitTwo (r:=703615) (h:=746496) (l11432 L) (branch05739 L)


theorem branch05741 {P : Nat → Prop} (L : Laws P) : AtRow P 205951 248832 :=
  splitThree (r:=205951) (h:=248832) (l10676 L) (l10677 L) (branch05740 L)


theorem branch05742 {P : Nat → Prop} (L : Laws P) : AtRow P 40063 82944 :=
  splitThree (r:=40063) (h:=82944) (branch05736 L) (l09784 L) (branch05741 L)


theorem branch05743 {P : Nat → Prop} (L : Laws P) : AtRow P 330367 746496 :=
  splitTwo (r:=330367) (h:=746496) (l11429 L) (l11430 L)


theorem branch05744 {P : Nat → Prop} (L : Laws P) : AtRow P 579199 8957952 :=
  splitThree (r:=579199) (h:=8957952) (l12035 L) (l12036 L) (l12037 L)


theorem branch05745 {P : Nat → Prop} (L : Laws P) : AtRow P 579199 4478976 :=
  splitTwo (r:=579199) (h:=4478976) (branch05744 L) (l11939 L)


theorem branch05746 {P : Nat → Prop} (L : Laws P) : AtRow P 6551167 8957952 :=
  splitThree (r:=6551167) (h:=8957952) (l12038 L) (l12039 L) (l12040 L)


theorem branch05747 {P : Nat → Prop} (L : Laws P) : AtRow P 2072191 4478976 :=
  splitTwo (r:=2072191) (h:=4478976) (l11940 L) (branch05746 L)


theorem branch05748 {P : Nat → Prop} (L : Laws P) : AtRow P 579199 1492992 :=
  splitThree (r:=579199) (h:=1492992) (branch05745 L) (branch05747 L) (l11753 L)


theorem branch05749 {P : Nat → Prop} (L : Laws P) : AtRow P 579199 746496 :=
  splitTwo (r:=579199) (h:=746496) (branch05748 L) (l11431 L)


theorem branch05750 {P : Nat → Prop} (L : Laws P) : AtRow P 81535 248832 :=
  splitThree (r:=81535) (h:=248832) (l10675 L) (branch05743 L) (branch05749 L)


theorem branch05751 {P : Nat → Prop} (L : Laws P) : AtRow P 662143 1492992 :=
  splitThree (r:=662143) (h:=1492992) (l11750 L) (l11751 L) (l11752 L)


theorem branch05752 {P : Nat → Prop} (L : Laws P) : AtRow P 662143 746496 :=
  splitTwo (r:=662143) (h:=746496) (branch05751 L) (l11428 L)


theorem branch05753 {P : Nat → Prop} (L : Laws P) : AtRow P 164479 248832 :=
  splitThree (r:=164479) (h:=248832) (l10673 L) (l10674 L) (branch05752 L)


theorem branch05754 {P : Nat → Prop} (L : Laws P) : AtRow P 247423 248832 :=
  splitThree (r:=247423) (h:=248832) (l11037 L) (l10678 L) (l10679 L)


theorem branch05755 {P : Nat → Prop} (L : Laws P) : AtRow P 81535 82944 :=
  splitThree (r:=81535) (h:=82944) (branch05750 L) (branch05753 L) (branch05754 L)


theorem branch05756 {P : Nat → Prop} (L : Laws P) : AtRow P 40063 41472 :=
  splitTwo (r:=40063) (h:=41472) (branch05742 L) (branch05755 L)


theorem branch05757 {P : Nat → Prop} (L : Laws P) : AtRow P 19327 20736 :=
  splitTwo (r:=19327) (h:=20736) (l01141 L) (branch05756 L)


theorem branch05758 {P : Nat → Prop} (L : Laws P) : AtRow P 8959 10368 :=
  splitTwo (r:=8959) (h:=10368) (branch05735 L) (branch05757 L)


theorem branch05759 {P : Nat → Prop} (L : Laws P) : AtRow P 2047 3456 :=
  splitThree (r:=2047) (h:=3456) (l00272 L) (branch05725 L) (branch05758 L)


theorem branch05760 {P : Nat → Prop} (L : Laws P) : AtRow P 319 1728 :=
  splitTwo (r:=319) (h:=1728) (branch05719 L) (branch05759 L)


theorem branch05761 {P : Nat → Prop} (L : Laws P) : AtRow P 895 13824 :=
  splitThree (r:=895) (h:=13824) (l01137 L) (l01138 L) (l01139 L)


theorem branch05762 {P : Nat → Prop} (L : Laws P) : AtRow P 7807 41472 :=
  splitThree (r:=7807) (h:=41472) (l08655 L) (l08656 L) (l05324 L)


theorem branch05763 {P : Nat → Prop} (L : Laws P) : AtRow P 21631 248832 :=
  splitThree (r:=21631) (h:=248832) (l10615 L) (l10616 L) (l10617 L)


theorem branch05764 {P : Nat → Prop} (L : Laws P) : AtRow P 146047 248832 :=
  splitThree (r:=146047) (h:=248832) (l10618 L) (l10619 L) (l10620 L)


theorem branch05765 {P : Nat → Prop} (L : Laws P) : AtRow P 21631 124416 :=
  splitTwo (r:=21631) (h:=124416) (branch05763 L) (branch05764 L)


theorem branch05766 {P : Nat → Prop} (L : Laws P) : AtRow P 63103 248832 :=
  splitThree (r:=63103) (h:=248832) (l11016 L) (l11017 L) (l10621 L)


theorem branch05767 {P : Nat → Prop} (L : Laws P) : AtRow P 187519 248832 :=
  splitThree (r:=187519) (h:=248832) (l10622 L) (l11018 L) (l11019 L)


theorem branch05768 {P : Nat → Prop} (L : Laws P) : AtRow P 63103 124416 :=
  splitTwo (r:=63103) (h:=124416) (branch05766 L) (branch05767 L)


theorem branch05769 {P : Nat → Prop} (L : Laws P) : AtRow P 21631 41472 :=
  splitThree (r:=21631) (h:=41472) (branch05765 L) (branch05768 L) (l05322 L)


theorem branch05770 {P : Nat → Prop} (L : Laws P) : AtRow P 35455 41472 :=
  splitThree (r:=35455) (h:=41472) (l08653 L) (l08654 L) (l05323 L)


theorem branch05771 {P : Nat → Prop} (L : Laws P) : AtRow P 7807 13824 :=
  splitThree (r:=7807) (h:=13824) (branch05762 L) (branch05769 L) (branch05770 L)


theorem branch05772 {P : Nat → Prop} (L : Laws P) : AtRow P 895 6912 :=
  splitTwo (r:=895) (h:=6912) (branch05761 L) (branch05771 L)


theorem branch05773 {P : Nat → Prop} (L : Laws P) : AtRow P 4351 41472 :=
  splitThree (r:=4351) (h:=41472) (l08647 L) (l08648 L) (l08649 L)


theorem branch05774 {P : Nat → Prop} (L : Laws P) : AtRow P 18175 41472 :=
  splitThree (r:=18175) (h:=41472) (l08657 L) (l05325 L) (l08658 L)


theorem branch05775 {P : Nat → Prop} (L : Laws P) : AtRow P 156415 248832 :=
  splitThree (r:=156415) (h:=248832) (l11026 L) (l10629 L) (l11027 L)


theorem branch05776 {P : Nat → Prop} (L : Laws P) : AtRow P 31999 124416 :=
  splitTwo (r:=31999) (h:=124416) (l09779 L) (branch05775 L)


theorem branch05777 {P : Nat → Prop} (L : Laws P) : AtRow P 239359 248832 :=
  splitThree (r:=239359) (h:=248832) (l10630 L) (l10631 L) (l10632 L)


theorem branch05778 {P : Nat → Prop} (L : Laws P) : AtRow P 114943 124416 :=
  splitTwo (r:=114943) (h:=124416) (l09780 L) (branch05777 L)


theorem branch05779 {P : Nat → Prop} (L : Laws P) : AtRow P 31999 41472 :=
  splitThree (r:=31999) (h:=41472) (branch05776 L) (l08646 L) (branch05778 L)


theorem branch05780 {P : Nat → Prop} (L : Laws P) : AtRow P 4351 13824 :=
  splitThree (r:=4351) (h:=13824) (branch05773 L) (branch05774 L) (branch05779 L)


theorem branch05781 {P : Nat → Prop} (L : Laws P) : AtRow P 52735 248832 :=
  splitThree (r:=52735) (h:=248832) (l10623 L) (l10624 L) (l10625 L)


theorem branch05782 {P : Nat → Prop} (L : Laws P) : AtRow P 177151 248832 :=
  splitThree (r:=177151) (h:=248832) (l10626 L) (l10627 L) (l10628 L)


theorem branch05783 {P : Nat → Prop} (L : Laws P) : AtRow P 52735 124416 :=
  splitTwo (r:=52735) (h:=124416) (branch05781 L) (branch05782 L)


theorem branch05784 {P : Nat → Prop} (L : Laws P) : AtRow P 94207 248832 :=
  splitThree (r:=94207) (h:=248832) (l11020 L) (l11021 L) (l11022 L)


theorem branch05785 {P : Nat → Prop} (L : Laws P) : AtRow P 218623 248832 :=
  splitThree (r:=218623) (h:=248832) (l11023 L) (l11024 L) (l11025 L)


theorem branch05786 {P : Nat → Prop} (L : Laws P) : AtRow P 94207 124416 :=
  splitTwo (r:=94207) (h:=124416) (branch05784 L) (branch05785 L)


theorem branch05787 {P : Nat → Prop} (L : Laws P) : AtRow P 11263 41472 :=
  splitThree (r:=11263) (h:=41472) (l08645 L) (branch05783 L) (branch05786 L)


theorem branch05788 {P : Nat → Prop} (L : Laws P) : AtRow P 25087 41472 :=
  splitThree (r:=25087) (h:=41472) (l08650 L) (l08651 L) (l08652 L)


theorem branch05789 {P : Nat → Prop} (L : Laws P) : AtRow P 38911 41472 :=
  splitThree (r:=38911) (h:=41472) (l08659 L) (l08660 L) (l05326 L)


theorem branch05790 {P : Nat → Prop} (L : Laws P) : AtRow P 11263 13824 :=
  splitThree (r:=11263) (h:=13824) (branch05787 L) (branch05788 L) (branch05789 L)


theorem branch05791 {P : Nat → Prop} (L : Laws P) : AtRow P 4351 6912 :=
  splitTwo (r:=4351) (h:=6912) (branch05780 L) (branch05790 L)


theorem branch05792 {P : Nat → Prop} (L : Laws P) : AtRow P 895 3456 :=
  splitTwo (r:=895) (h:=3456) (branch05772 L) (branch05791 L)


theorem branch05793 {P : Nat → Prop} (L : Laws P) : AtRow P 2623 6912 :=
  splitThree (r:=2623) (h:=6912) (l00637 L) (l00639 L) (l00638 L)


theorem branch05794 {P : Nat → Prop} (L : Laws P) : AtRow P 6079 41472 :=
  splitThree (r:=6079) (h:=41472) (l08665 L) (l08666 L) (l05329 L)


theorem branch05795 {P : Nat → Prop} (L : Laws P) : AtRow P 19903 41472 :=
  splitThree (r:=19903) (h:=41472) (l08667 L) (l08668 L) (l05331 L)


theorem branch05796 {P : Nat → Prop} (L : Laws P) : AtRow P 33727 41472 :=
  splitThree (r:=33727) (h:=41472) (l08663 L) (l05328 L) (l08664 L)


theorem branch05797 {P : Nat → Prop} (L : Laws P) : AtRow P 6079 13824 :=
  splitThree (r:=6079) (h:=13824) (branch05794 L) (branch05795 L) (branch05796 L)


theorem branch05798 {P : Nat → Prop} (L : Laws P) : AtRow P 12991 41472 :=
  splitThree (r:=12991) (h:=41472) (l05327 L) (l08661 L) (l08662 L)


theorem branch05799 {P : Nat → Prop} (L : Laws P) : AtRow P 68287 248832 :=
  splitThree (r:=68287) (h:=248832) (l10633 L) (l10634 L) (l10635 L)


theorem branch05800 {P : Nat → Prop} (L : Laws P) : AtRow P 192703 248832 :=
  splitThree (r:=192703) (h:=248832) (l10636 L) (l10637 L) (l10638 L)


theorem branch05801 {P : Nat → Prop} (L : Laws P) : AtRow P 68287 124416 :=
  splitTwo (r:=68287) (h:=124416) (branch05799 L) (branch05800 L)


theorem branch05802 {P : Nat → Prop} (L : Laws P) : AtRow P 109759 497664 :=
  splitThree (r:=109759) (h:=497664) (l11410 L) (l11414 L) (l11413 L)


theorem branch05803 {P : Nat → Prop} (L : Laws P) : AtRow P 358591 497664 :=
  splitThree (r:=358591) (h:=497664) (l11412 L) (l11411 L) (l11415 L)


theorem branch05804 {P : Nat → Prop} (L : Laws P) : AtRow P 109759 248832 :=
  splitTwo (r:=109759) (h:=248832) (branch05802 L) (branch05803 L)


theorem branch05805 {P : Nat → Prop} (L : Laws P) : AtRow P 234175 497664 :=
  splitThree (r:=234175) (h:=497664) (l11416 L) (l11418 L) (l11417 L)


theorem branch05806 {P : Nat → Prop} (L : Laws P) : AtRow P 483007 8957952 :=
  splitThree (r:=483007) (h:=8957952) (l12030 L) (l12031 L) (l12032 L)


theorem branch05807 {P : Nat → Prop} (L : Laws P) : AtRow P 483007 4478976 :=
  splitTwo (r:=483007) (h:=4478976) (branch05806 L) (l11937 L)


theorem branch05808 {P : Nat → Prop} (L : Laws P) : AtRow P 3468991 53747712 :=
  splitTwo (r:=3468991) (h:=53747712) (l12151 L) (l12152 L)


theorem branch05809 {P : Nat → Prop} (L : Laws P) : AtRow P 3468991 26873856 :=
  splitTwo (r:=3468991) (h:=26873856) (branch05808 L) (l12096 L)


theorem branch05810 {P : Nat → Prop} (L : Laws P) : AtRow P 3468991 8957952 :=
  splitThree (r:=3468991) (h:=8957952) (branch05809 L) (l12033 L) (l12034 L)


theorem branch05811 {P : Nat → Prop} (L : Laws P) : AtRow P 3468991 4478976 :=
  splitTwo (r:=3468991) (h:=4478976) (branch05810 L) (l11938 L)


theorem branch05812 {P : Nat → Prop} (L : Laws P) : AtRow P 483007 1492992 :=
  splitThree (r:=483007) (h:=1492992) (branch05807 L) (l11745 L) (branch05811 L)


theorem branch05813 {P : Nat → Prop} (L : Laws P) : AtRow P 980671 1492992 :=
  splitThree (r:=980671) (h:=1492992) (l11743 L) (l11744 L) (l11874 L)


theorem branch05814 {P : Nat → Prop} (L : Laws P) : AtRow P 1478335 1492992 :=
  splitThree (r:=1478335) (h:=1492992) (l11746 L) (l11747 L) (l11748 L)


theorem branch05815 {P : Nat → Prop} (L : Laws P) : AtRow P 483007 497664 :=
  splitThree (r:=483007) (h:=497664) (branch05812 L) (branch05813 L) (branch05814 L)


theorem branch05816 {P : Nat → Prop} (L : Laws P) : AtRow P 234175 248832 :=
  splitTwo (r:=234175) (h:=248832) (branch05805 L) (branch05815 L)


theorem branch05817 {P : Nat → Prop} (L : Laws P) : AtRow P 109759 124416 :=
  splitTwo (r:=109759) (h:=124416) (branch05804 L) (branch05816 L)


theorem branch05818 {P : Nat → Prop} (L : Laws P) : AtRow P 26815 41472 :=
  splitThree (r:=26815) (h:=41472) (l05330 L) (branch05801 L) (branch05817 L)


theorem branch05819 {P : Nat → Prop} (L : Laws P) : AtRow P 123583 248832 :=
  splitThree (r:=123583) (h:=248832) (l10639 L) (l10640 L) (l10641 L)


theorem branch05820 {P : Nat → Prop} (L : Laws P) : AtRow P 745663 746496 :=
  splitTwo (r:=745663) (h:=746496) (l11419 L) (l11420 L)


theorem branch05821 {P : Nat → Prop} (L : Laws P) : AtRow P 247999 248832 :=
  splitThree (r:=247999) (h:=248832) (l10642 L) (l10643 L) (branch05820 L)


theorem branch05822 {P : Nat → Prop} (L : Laws P) : AtRow P 123583 124416 :=
  splitTwo (r:=123583) (h:=124416) (branch05819 L) (branch05821 L)


theorem branch05823 {P : Nat → Prop} (L : Laws P) : AtRow P 40639 41472 :=
  splitThree (r:=40639) (h:=41472) (l05332 L) (l08669 L) (branch05822 L)


theorem branch05824 {P : Nat → Prop} (L : Laws P) : AtRow P 12991 13824 :=
  splitThree (r:=12991) (h:=13824) (branch05798 L) (branch05818 L) (branch05823 L)


theorem branch05825 {P : Nat → Prop} (L : Laws P) : AtRow P 6079 6912 :=
  splitTwo (r:=6079) (h:=6912) (branch05797 L) (branch05824 L)


theorem branch05826 {P : Nat → Prop} (L : Laws P) : AtRow P 2623 3456 :=
  splitTwo (r:=2623) (h:=3456) (branch05793 L) (branch05825 L)


theorem branch05827 {P : Nat → Prop} (L : Laws P) : AtRow P 895 1728 :=
  splitTwo (r:=895) (h:=1728) (branch05792 L) (branch05826 L)


theorem branch05828 {P : Nat → Prop} (L : Laws P) : AtRow P 319 576 :=
  splitThree (r:=319) (h:=576) (branch05760 L) (branch05827 L) (l00108 L)


theorem branch05829 {P : Nat → Prop} (L : Laws P) : AtRow P 31 288 :=
  splitTwo (r:=31) (h:=288) (branch05692 L) (branch05828 L)


theorem branch05830 {P : Nat → Prop} (L : Laws P) : AtRow P 1327 41472 :=
  splitThree (r:=1327) (h:=41472) (l05383 L) (l08686 L) (l08687 L)


theorem branch05831 {P : Nat → Prop} (L : Laws P) : AtRow P 15151 41472 :=
  splitThree (r:=15151) (h:=41472) (l08690 L) (l08691 L) (l08692 L)


theorem branch05832 {P : Nat → Prop} (L : Laws P) : AtRow P 28975 41472 :=
  splitThree (r:=28975) (h:=41472) (l08698 L) (l08699 L) (l08700 L)


theorem branch05833 {P : Nat → Prop} (L : Laws P) : AtRow P 1327 13824 :=
  splitThree (r:=1327) (h:=13824) (branch05830 L) (branch05831 L) (branch05832 L)


theorem branch05834 {P : Nat → Prop} (L : Laws P) : AtRow P 8239 41472 :=
  splitThree (r:=8239) (h:=41472) (l08695 L) (l08696 L) (l08697 L)


theorem branch05835 {P : Nat → Prop} (L : Laws P) : AtRow P 22063 41472 :=
  splitThree (r:=22063) (h:=41472) (l08688 L) (l05384 L) (l08689 L)


theorem branch05836 {P : Nat → Prop} (L : Laws P) : AtRow P 35887 746496 :=
  splitTwo (r:=35887) (h:=746496) (l11457 L) (l11458 L)


theorem branch05837 {P : Nat → Prop} (L : Laws P) : AtRow P 533551 746496 :=
  splitTwo (r:=533551) (h:=746496) (l11459 L) (l11460 L)


theorem branch05838 {P : Nat → Prop} (L : Laws P) : AtRow P 35887 248832 :=
  splitThree (r:=35887) (h:=248832) (branch05836 L) (l10711 L) (branch05837 L)


theorem branch05839 {P : Nat → Prop} (L : Laws P) : AtRow P 35887 124416 :=
  splitTwo (r:=35887) (h:=124416) (branch05838 L) (l09792 L)


theorem branch05840 {P : Nat → Prop} (L : Laws P) : AtRow P 35887 41472 :=
  splitThree (r:=35887) (h:=41472) (branch05839 L) (l08693 L) (l08694 L)


theorem branch05841 {P : Nat → Prop} (L : Laws P) : AtRow P 8239 13824 :=
  splitThree (r:=8239) (h:=13824) (branch05834 L) (branch05835 L) (branch05840 L)


theorem branch05842 {P : Nat → Prop} (L : Laws P) : AtRow P 1327 6912 :=
  splitTwo (r:=1327) (h:=6912) (branch05833 L) (branch05841 L)


theorem branch05843 {P : Nat → Prop} (L : Laws P) : AtRow P 4783 6912 :=
  splitThree (r:=4783) (h:=6912) (l00645 L) (l00644 L) (l00646 L)


theorem branch05844 {P : Nat → Prop} (L : Laws P) : AtRow P 1327 3456 :=
  splitTwo (r:=1327) (h:=3456) (branch05842 L) (branch05843 L)


theorem branch05845 {P : Nat → Prop} (L : Laws P) : AtRow P 12847 41472 :=
  splitThree (r:=12847) (h:=41472) (l08710 L) (l08711 L) (l01508 L)


theorem branch05846 {P : Nat → Prop} (L : Laws P) : AtRow P 75055 124416 :=
  splitTwo (r:=75055) (h:=124416) (l09795 L) (l09796 L)


theorem branch05847 {P : Nat → Prop} (L : Laws P) : AtRow P 33583 41472 :=
  splitThree (r:=33583) (h:=41472) (l01509 L) (branch05846 L) (l05433 L)


theorem branch05848 {P : Nat → Prop} (L : Laws P) : AtRow P 12847 20736 :=
  splitTwo (r:=12847) (h:=20736) (branch05845 L) (branch05847 L)


theorem branch05849 {P : Nat → Prop} (L : Laws P) : AtRow P 2479 10368 :=
  splitTwo (r:=2479) (h:=10368) (l00647 L) (branch05848 L)


theorem branch05850 {P : Nat → Prop} (L : Laws P) : AtRow P 19759 248832 :=
  splitThree (r:=19759) (h:=248832) (l10720 L) (l10721 L) (l11049 L)


theorem branch05851 {P : Nat → Prop} (L : Laws P) : AtRow P 19759 124416 :=
  splitTwo (r:=19759) (h:=124416) (branch05850 L) (l09797 L)


theorem branch05852 {P : Nat → Prop} (L : Laws P) : AtRow P 19759 41472 :=
  splitThree (r:=19759) (h:=41472) (branch05851 L) (l05434 L) (l08712 L)


theorem branch05853 {P : Nat → Prop} (L : Laws P) : AtRow P 81967 124416 :=
  splitTwo (r:=81967) (h:=124416) (l09798 L) (l09799 L)


theorem branch05854 {P : Nat → Prop} (L : Laws P) : AtRow P 40495 41472 :=
  splitThree (r:=40495) (h:=41472) (l08713 L) (branch05853 L) (l05435 L)


theorem branch05855 {P : Nat → Prop} (L : Laws P) : AtRow P 19759 20736 :=
  splitTwo (r:=19759) (h:=20736) (branch05852 L) (branch05854 L)


theorem branch05856 {P : Nat → Prop} (L : Laws P) : AtRow P 9391 10368 :=
  splitTwo (r:=9391) (h:=10368) (l00648 L) (branch05855 L)


theorem branch05857 {P : Nat → Prop} (L : Laws P) : AtRow P 2479 3456 :=
  splitThree (r:=2479) (h:=3456) (branch05849 L) (l00275 L) (branch05856 L)


theorem branch05858 {P : Nat → Prop} (L : Laws P) : AtRow P 175 1152 :=
  splitThree (r:=175) (h:=1152) (l00182 L) (branch05844 L) (branch05857 L)


theorem branch05859 {P : Nat → Prop} (L : Laws P) : AtRow P 4207 41472 :=
  splitThree (r:=4207) (h:=41472) (l05413 L) (l05414 L) (l05415 L)


theorem branch05860 {P : Nat → Prop} (L : Laws P) : AtRow P 24943 41472 :=
  splitThree (r:=24943) (h:=41472) (l05416 L) (l05417 L) (l05418 L)


theorem branch05861 {P : Nat → Prop} (L : Laws P) : AtRow P 4207 20736 :=
  splitTwo (r:=4207) (h:=20736) (branch05859 L) (branch05860 L)


theorem branch05862 {P : Nat → Prop} (L : Laws P) : AtRow P 14575 41472 :=
  splitThree (r:=14575) (h:=41472) (l05419 L) (l05420 L) (l05421 L)


theorem branch05863 {P : Nat → Prop} (L : Laws P) : AtRow P 35311 248832 :=
  splitThree (r:=35311) (h:=248832) (l10712 L) (l10713 L) (l10714 L)


theorem branch05864 {P : Nat → Prop} (L : Laws P) : AtRow P 35311 124416 :=
  splitTwo (r:=35311) (h:=124416) (branch05863 L) (l09793 L)


theorem branch05865 {P : Nat → Prop} (L : Laws P) : AtRow P 76783 248832 :=
  splitThree (r:=76783) (h:=248832) (l11046 L) (l11047 L) (l10715 L)


theorem branch05866 {P : Nat → Prop} (L : Laws P) : AtRow P 450031 1492992 :=
  splitThree (r:=450031) (h:=1492992) (l11783 L) (l11784 L) (l11879 L)


theorem branch05867 {P : Nat → Prop} (L : Laws P) : AtRow P 450031 746496 :=
  splitTwo (r:=450031) (h:=746496) (branch05866 L) (l11461 L)


theorem branch05868 {P : Nat → Prop} (L : Laws P) : AtRow P 201199 248832 :=
  splitThree (r:=201199) (h:=248832) (l10716 L) (branch05867 L) (l11048 L)


theorem branch05869 {P : Nat → Prop} (L : Laws P) : AtRow P 76783 124416 :=
  splitTwo (r:=76783) (h:=124416) (branch05865 L) (branch05868 L)


theorem branch05870 {P : Nat → Prop} (L : Laws P) : AtRow P 35311 41472 :=
  splitThree (r:=35311) (h:=41472) (branch05864 L) (branch05869 L) (l08709 L)


theorem branch05871 {P : Nat → Prop} (L : Laws P) : AtRow P 14575 20736 :=
  splitTwo (r:=14575) (h:=20736) (branch05862 L) (branch05870 L)


theorem branch05872 {P : Nat → Prop} (L : Laws P) : AtRow P 4207 10368 :=
  splitTwo (r:=4207) (h:=10368) (branch05861 L) (branch05871 L)


theorem branch05873 {P : Nat → Prop} (L : Laws P) : AtRow P 215023 248832 :=
  splitThree (r:=215023) (h:=248832) (l10717 L) (l10718 L) (l10719 L)


theorem branch05874 {P : Nat → Prop} (L : Laws P) : AtRow P 90607 124416 :=
  splitTwo (r:=90607) (h:=124416) (l09794 L) (branch05873 L)


theorem branch05875 {P : Nat → Prop} (L : Laws P) : AtRow P 7663 41472 :=
  splitThree (r:=7663) (h:=41472) (l05422 L) (l05423 L) (branch05874 L)


theorem branch05876 {P : Nat → Prop} (L : Laws P) : AtRow P 28399 41472 :=
  splitThree (r:=28399) (h:=41472) (l05424 L) (l05425 L) (l05426 L)


theorem branch05877 {P : Nat → Prop} (L : Laws P) : AtRow P 7663 20736 :=
  splitTwo (r:=7663) (h:=20736) (branch05875 L) (branch05876 L)


theorem branch05878 {P : Nat → Prop} (L : Laws P) : AtRow P 18031 41472 :=
  splitThree (r:=18031) (h:=41472) (l05427 L) (l05428 L) (l05429 L)


theorem branch05879 {P : Nat → Prop} (L : Laws P) : AtRow P 38767 41472 :=
  splitThree (r:=38767) (h:=41472) (l05430 L) (l05431 L) (l05432 L)


theorem branch05880 {P : Nat → Prop} (L : Laws P) : AtRow P 18031 20736 :=
  splitTwo (r:=18031) (h:=20736) (branch05878 L) (branch05879 L)


theorem branch05881 {P : Nat → Prop} (L : Laws P) : AtRow P 7663 10368 :=
  splitTwo (r:=7663) (h:=10368) (branch05877 L) (branch05880 L)


theorem branch05882 {P : Nat → Prop} (L : Laws P) : AtRow P 751 3456 :=
  splitThree (r:=751) (h:=3456) (l00274 L) (branch05872 L) (branch05881 L)


theorem branch05883 {P : Nat → Prop} (L : Laws P) : AtRow P 1903 13824 :=
  splitThree (r:=1903) (h:=13824) (l01142 L) (l01143 L) (l01144 L)


theorem branch05884 {P : Nat → Prop} (L : Laws P) : AtRow P 8815 41472 :=
  splitThree (r:=8815) (h:=41472) (l05376 L) (l05377 L) (l05378 L)


theorem branch05885 {P : Nat → Prop} (L : Laws P) : AtRow P 22639 41472 :=
  splitThree (r:=22639) (h:=41472) (l05361 L) (l05362 L) (l05363 L)


theorem branch05886 {P : Nat → Prop} (L : Laws P) : AtRow P 36463 41472 :=
  splitThree (r:=36463) (h:=41472) (l05373 L) (l05374 L) (l05375 L)


theorem branch05887 {P : Nat → Prop} (L : Laws P) : AtRow P 8815 13824 :=
  splitThree (r:=8815) (h:=13824) (branch05884 L) (branch05885 L) (branch05886 L)


theorem branch05888 {P : Nat → Prop} (L : Laws P) : AtRow P 1903 6912 :=
  splitTwo (r:=1903) (h:=6912) (branch05883 L) (branch05887 L)


theorem branch05889 {P : Nat → Prop} (L : Laws P) : AtRow P 5359 41472 :=
  splitThree (r:=5359) (h:=41472) (l05367 L) (l05368 L) (l05369 L)


theorem branch05890 {P : Nat → Prop} (L : Laws P) : AtRow P 19183 41472 :=
  splitThree (r:=19183) (h:=41472) (l05379 L) (l05380 L) (l05381 L)


theorem branch05891 {P : Nat → Prop} (L : Laws P) : AtRow P 33007 41472 :=
  splitThree (r:=33007) (h:=41472) (l05364 L) (l05365 L) (l05366 L)


theorem branch05892 {P : Nat → Prop} (L : Laws P) : AtRow P 5359 13824 :=
  splitThree (r:=5359) (h:=13824) (branch05889 L) (branch05890 L) (branch05891 L)


theorem branch05893 {P : Nat → Prop} (L : Laws P) : AtRow P 12271 41472 :=
  splitThree (r:=12271) (h:=41472) (l01507 L) (l08683 L) (l08684 L)


theorem branch05894 {P : Nat → Prop} (L : Laws P) : AtRow P 26095 41472 :=
  splitThree (r:=26095) (h:=41472) (l05370 L) (l05371 L) (l05372 L)


theorem branch05895 {P : Nat → Prop} (L : Laws P) : AtRow P 122863 248832 :=
  splitThree (r:=122863) (h:=248832) (l10707 L) (l10708 L) (l11044 L)


theorem branch05896 {P : Nat → Prop} (L : Laws P) : AtRow P 247279 248832 :=
  splitThree (r:=247279) (h:=248832) (l11045 L) (l10709 L) (l10710 L)


theorem branch05897 {P : Nat → Prop} (L : Laws P) : AtRow P 122863 124416 :=
  splitTwo (r:=122863) (h:=124416) (branch05895 L) (branch05896 L)


theorem branch05898 {P : Nat → Prop} (L : Laws P) : AtRow P 39919 41472 :=
  splitThree (r:=39919) (h:=41472) (l05382 L) (l08685 L) (branch05897 L)


theorem branch05899 {P : Nat → Prop} (L : Laws P) : AtRow P 12271 13824 :=
  splitThree (r:=12271) (h:=13824) (branch05893 L) (branch05894 L) (branch05898 L)


theorem branch05900 {P : Nat → Prop} (L : Laws P) : AtRow P 5359 6912 :=
  splitTwo (r:=5359) (h:=6912) (branch05892 L) (branch05899 L)


theorem branch05901 {P : Nat → Prop} (L : Laws P) : AtRow P 1903 3456 :=
  splitTwo (r:=1903) (h:=3456) (branch05888 L) (branch05900 L)


theorem branch05902 {P : Nat → Prop} (L : Laws P) : AtRow P 3055 41472 :=
  splitThree (r:=3055) (h:=41472) (l08701 L) (l08702 L) (l08703 L)


theorem branch05903 {P : Nat → Prop} (L : Laws P) : AtRow P 16879 41472 :=
  splitThree (r:=16879) (h:=41472) (l08704 L) (l08705 L) (l05400 L)


theorem branch05904 {P : Nat → Prop} (L : Laws P) : AtRow P 30703 41472 :=
  splitThree (r:=30703) (h:=41472) (l08706 L) (l08707 L) (l08708 L)


theorem branch05905 {P : Nat → Prop} (L : Laws P) : AtRow P 3055 13824 :=
  splitThree (r:=3055) (h:=13824) (branch05902 L) (branch05903 L) (branch05904 L)


theorem branch05906 {P : Nat → Prop} (L : Laws P) : AtRow P 9967 41472 :=
  splitThree (r:=9967) (h:=41472) (l05404 L) (l05405 L) (l05406 L)


theorem branch05907 {P : Nat → Prop} (L : Laws P) : AtRow P 23791 41472 :=
  splitThree (r:=23791) (h:=41472) (l05385 L) (l05386 L) (l05387 L)


theorem branch05908 {P : Nat → Prop} (L : Laws P) : AtRow P 37615 41472 :=
  splitThree (r:=37615) (h:=41472) (l05401 L) (l05402 L) (l05403 L)


theorem branch05909 {P : Nat → Prop} (L : Laws P) : AtRow P 9967 13824 :=
  splitThree (r:=9967) (h:=13824) (branch05906 L) (branch05907 L) (branch05908 L)


theorem branch05910 {P : Nat → Prop} (L : Laws P) : AtRow P 3055 6912 :=
  splitTwo (r:=3055) (h:=6912) (branch05905 L) (branch05909 L)


theorem branch05911 {P : Nat → Prop} (L : Laws P) : AtRow P 6511 41472 :=
  splitThree (r:=6511) (h:=41472) (l05394 L) (l05395 L) (l05396 L)


theorem branch05912 {P : Nat → Prop} (L : Laws P) : AtRow P 20335 41472 :=
  splitThree (r:=20335) (h:=41472) (l05407 L) (l05408 L) (l05409 L)


theorem branch05913 {P : Nat → Prop} (L : Laws P) : AtRow P 34159 41472 :=
  splitThree (r:=34159) (h:=41472) (l05391 L) (l05392 L) (l05393 L)


theorem branch05914 {P : Nat → Prop} (L : Laws P) : AtRow P 6511 13824 :=
  splitThree (r:=6511) (h:=13824) (branch05911 L) (branch05912 L) (branch05913 L)


theorem branch05915 {P : Nat → Prop} (L : Laws P) : AtRow P 13423 41472 :=
  splitThree (r:=13423) (h:=41472) (l05388 L) (l05389 L) (l05390 L)


theorem branch05916 {P : Nat → Prop} (L : Laws P) : AtRow P 27247 41472 :=
  splitThree (r:=27247) (h:=41472) (l05397 L) (l05398 L) (l05399 L)


theorem branch05917 {P : Nat → Prop} (L : Laws P) : AtRow P 41071 41472 :=
  splitThree (r:=41071) (h:=41472) (l05410 L) (l05411 L) (l05412 L)


theorem branch05918 {P : Nat → Prop} (L : Laws P) : AtRow P 13423 13824 :=
  splitThree (r:=13423) (h:=13824) (branch05915 L) (branch05916 L) (branch05917 L)


theorem branch05919 {P : Nat → Prop} (L : Laws P) : AtRow P 6511 6912 :=
  splitTwo (r:=6511) (h:=6912) (branch05914 L) (branch05918 L)


theorem branch05920 {P : Nat → Prop} (L : Laws P) : AtRow P 3055 3456 :=
  splitTwo (r:=3055) (h:=3456) (branch05910 L) (branch05919 L)


theorem branch05921 {P : Nat → Prop} (L : Laws P) : AtRow P 751 1152 :=
  splitThree (r:=751) (h:=1152) (branch05882 L) (branch05901 L) (branch05920 L)


theorem branch05922 {P : Nat → Prop} (L : Laws P) : AtRow P 175 576 :=
  splitTwo (r:=175) (h:=576) (branch05858 L) (branch05921 L)


theorem branch05923 {P : Nat → Prop} (L : Laws P) : AtRow P 463 576 :=
  splitThree (r:=463) (h:=576) (l00110 L) (l00109 L) (l00111 L)


theorem branch05924 {P : Nat → Prop} (L : Laws P) : AtRow P 175 288 :=
  splitTwo (r:=175) (h:=288) (branch05922 L) (branch05923 L)


theorem branch05925 {P : Nat → Prop} (L : Laws P) : AtRow P 31 144 :=
  splitTwo (r:=31) (h:=144) (branch05829 L) (branch05924 L)


theorem branch05926 {P : Nat → Prop} (L : Laws P) : AtRow P 3559 41472 :=
  splitThree (r:=3559) (h:=41472) (l05436 L) (l08714 L) (l08715 L)


theorem branch05927 {P : Nat → Prop} (L : Laws P) : AtRow P 148711 248832 :=
  splitThree (r:=148711) (h:=248832) (l11050 L) (l10722 L) (l11051 L)


theorem branch05928 {P : Nat → Prop} (L : Laws P) : AtRow P 24295 124416 :=
  splitTwo (r:=24295) (h:=124416) (l09800 L) (branch05927 L)


theorem branch05929 {P : Nat → Prop} (L : Laws P) : AtRow P 231655 248832 :=
  splitThree (r:=231655) (h:=248832) (l10723 L) (l10724 L) (l10725 L)


theorem branch05930 {P : Nat → Prop} (L : Laws P) : AtRow P 107239 124416 :=
  splitTwo (r:=107239) (h:=124416) (l09801 L) (branch05929 L)


theorem branch05931 {P : Nat → Prop} (L : Laws P) : AtRow P 24295 41472 :=
  splitThree (r:=24295) (h:=41472) (branch05928 L) (l05437 L) (branch05930 L)


theorem branch05932 {P : Nat → Prop} (L : Laws P) : AtRow P 3559 20736 :=
  splitTwo (r:=3559) (h:=20736) (branch05926 L) (branch05931 L)


theorem branch05933 {P : Nat → Prop} (L : Laws P) : AtRow P 13927 41472 :=
  splitThree (r:=13927) (h:=41472) (l05438 L) (l05439 L) (l01510 L)


theorem branch05934 {P : Nat → Prop} (L : Laws P) : AtRow P 34663 41472 :=
  splitThree (r:=34663) (h:=41472) (l05440 L) (l05441 L) (l05442 L)


theorem branch05935 {P : Nat → Prop} (L : Laws P) : AtRow P 13927 20736 :=
  splitTwo (r:=13927) (h:=20736) (branch05933 L) (branch05934 L)


theorem branch05936 {P : Nat → Prop} (L : Laws P) : AtRow P 3559 10368 :=
  splitTwo (r:=3559) (h:=10368) (branch05932 L) (branch05935 L)


theorem branch05937 {P : Nat → Prop} (L : Laws P) : AtRow P 7015 41472 :=
  splitThree (r:=7015) (h:=41472) (l05443 L) (l05444 L) (l05445 L)


theorem branch05938 {P : Nat → Prop} (L : Laws P) : AtRow P 27751 41472 :=
  splitThree (r:=27751) (h:=41472) (l05446 L) (l05447 L) (l05448 L)


theorem branch05939 {P : Nat → Prop} (L : Laws P) : AtRow P 7015 20736 :=
  splitTwo (r:=7015) (h:=20736) (branch05937 L) (branch05938 L)


theorem branch05940 {P : Nat → Prop} (L : Laws P) : AtRow P 17383 41472 :=
  splitThree (r:=17383) (h:=41472) (l05449 L) (l05450 L) (l05451 L)


theorem branch05941 {P : Nat → Prop} (L : Laws P) : AtRow P 38119 41472 :=
  splitThree (r:=38119) (h:=41472) (l05452 L) (l05453 L) (l05454 L)


theorem branch05942 {P : Nat → Prop} (L : Laws P) : AtRow P 17383 20736 :=
  splitTwo (r:=17383) (h:=20736) (branch05940 L) (branch05941 L)


theorem branch05943 {P : Nat → Prop} (L : Laws P) : AtRow P 7015 10368 :=
  splitTwo (r:=7015) (h:=10368) (branch05939 L) (branch05942 L)


theorem branch05944 {P : Nat → Prop} (L : Laws P) : AtRow P 103 3456 :=
  splitThree (r:=103) (h:=3456) (l00276 L) (branch05936 L) (branch05943 L)


theorem branch05945 {P : Nat → Prop} (L : Laws P) : AtRow P 1255 41472 :=
  splitThree (r:=1255) (h:=41472) (l08732 L) (l05481 L) (l05482 L)


theorem branch05946 {P : Nat → Prop} (L : Laws P) : AtRow P 15079 41472 :=
  splitThree (r:=15079) (h:=41472) (l05490 L) (l05491 L) (l05492 L)


theorem branch05947 {P : Nat → Prop} (L : Laws P) : AtRow P 28903 41472 :=
  splitThree (r:=28903) (h:=41472) (l05497 L) (l08736 L) (l08737 L)


theorem branch05948 {P : Nat → Prop} (L : Laws P) : AtRow P 1255 13824 :=
  splitThree (r:=1255) (h:=13824) (branch05945 L) (branch05946 L) (branch05947 L)


theorem branch05949 {P : Nat → Prop} (L : Laws P) : AtRow P 8167 41472 :=
  splitThree (r:=8167) (h:=41472) (l08734 L) (l08735 L) (l05496 L)


theorem branch05950 {P : Nat → Prop} (L : Laws P) : AtRow P 21991 41472 :=
  splitThree (r:=21991) (h:=41472) (l05483 L) (l08733 L) (l05484 L)


theorem branch05951 {P : Nat → Prop} (L : Laws P) : AtRow P 35815 41472 :=
  splitThree (r:=35815) (h:=41472) (l05493 L) (l05494 L) (l05495 L)


theorem branch05952 {P : Nat → Prop} (L : Laws P) : AtRow P 8167 13824 :=
  splitThree (r:=8167) (h:=13824) (branch05949 L) (branch05950 L) (branch05951 L)


theorem branch05953 {P : Nat → Prop} (L : Laws P) : AtRow P 1255 6912 :=
  splitTwo (r:=1255) (h:=6912) (branch05948 L) (branch05952 L)


theorem branch05954 {P : Nat → Prop} (L : Laws P) : AtRow P 11623 41472 :=
  splitThree (r:=11623) (h:=41472) (l05485 L) (l05486 L) (l05487 L)


theorem branch05955 {P : Nat → Prop} (L : Laws P) : AtRow P 32359 41472 :=
  splitThree (r:=32359) (h:=41472) (l05488 L) (l05489 L) (l01517 L)


theorem branch05956 {P : Nat → Prop} (L : Laws P) : AtRow P 11623 20736 :=
  splitTwo (r:=11623) (h:=20736) (branch05954 L) (branch05955 L)


theorem branch05957 {P : Nat → Prop} (L : Laws P) : AtRow P 18535 41472 :=
  splitThree (r:=18535) (h:=41472) (l05498 L) (l05499 L) (l05500 L)


theorem branch05958 {P : Nat → Prop} (L : Laws P) : AtRow P 39271 41472 :=
  splitThree (r:=39271) (h:=41472) (l05501 L) (l05502 L) (l05503 L)


theorem branch05959 {P : Nat → Prop} (L : Laws P) : AtRow P 18535 20736 :=
  splitTwo (r:=18535) (h:=20736) (branch05957 L) (branch05958 L)


theorem branch05960 {P : Nat → Prop} (L : Laws P) : AtRow P 4711 6912 :=
  splitThree (r:=4711) (h:=6912) (l00649 L) (branch05956 L) (branch05959 L)


theorem branch05961 {P : Nat → Prop} (L : Laws P) : AtRow P 1255 3456 :=
  splitTwo (r:=1255) (h:=3456) (branch05953 L) (branch05960 L)


theorem branch05962 {P : Nat → Prop} (L : Laws P) : AtRow P 2407 41472 :=
  splitThree (r:=2407) (h:=41472) (l05544 L) (l05545 L) (l05546 L)


theorem branch05963 {P : Nat → Prop} (L : Laws P) : AtRow P 16231 41472 :=
  splitThree (r:=16231) (h:=41472) (l05556 L) (l05557 L) (l05558 L)


theorem branch05964 {P : Nat → Prop} (L : Laws P) : AtRow P 30055 41472 :=
  splitThree (r:=30055) (h:=41472) (l05564 L) (l05565 L) (l05566 L)


theorem branch05965 {P : Nat → Prop} (L : Laws P) : AtRow P 2407 13824 :=
  splitThree (r:=2407) (h:=13824) (branch05962 L) (branch05963 L) (branch05964 L)


theorem branch05966 {P : Nat → Prop} (L : Laws P) : AtRow P 9319 41472 :=
  splitThree (r:=9319) (h:=41472) (l05561 L) (l05562 L) (l05563 L)


theorem branch05967 {P : Nat → Prop} (L : Laws P) : AtRow P 23143 41472 :=
  splitThree (r:=23143) (h:=41472) (l05547 L) (l05548 L) (l05549 L)


theorem branch05968 {P : Nat → Prop} (L : Laws P) : AtRow P 36967 41472 :=
  splitThree (r:=36967) (h:=41472) (l05559 L) (l01520 L) (l05560 L)


theorem branch05969 {P : Nat → Prop} (L : Laws P) : AtRow P 9319 13824 :=
  splitThree (r:=9319) (h:=13824) (branch05966 L) (branch05967 L) (branch05968 L)


theorem branch05970 {P : Nat → Prop} (L : Laws P) : AtRow P 2407 6912 :=
  splitTwo (r:=2407) (h:=6912) (branch05965 L) (branch05969 L)


theorem branch05971 {P : Nat → Prop} (L : Laws P) : AtRow P 5863 41472 :=
  splitThree (r:=5863) (h:=41472) (l05552 L) (l05553 L) (l05554 L)


theorem branch05972 {P : Nat → Prop} (L : Laws P) : AtRow P 19687 41472 :=
  splitThree (r:=19687) (h:=41472) (l05567 L) (l05568 L) (l08757 L)


theorem branch05973 {P : Nat → Prop} (L : Laws P) : AtRow P 157927 248832 :=
  splitThree (r:=157927) (h:=248832) (l10730 L) (l11053 L) (l10731 L)


theorem branch05974 {P : Nat → Prop} (L : Laws P) : AtRow P 33511 124416 :=
  splitTwo (r:=33511) (h:=124416) (l09806 L) (branch05973 L)


theorem branch05975 {P : Nat → Prop} (L : Laws P) : AtRow P 74983 746496 :=
  splitTwo (r:=74983) (h:=746496) (l11463 L) (l11464 L)


theorem branch05976 {P : Nat → Prop} (L : Laws P) : AtRow P 74983 248832 :=
  splitThree (r:=74983) (h:=248832) (branch05975 L) (l10732 L) (l10733 L)


theorem branch05977 {P : Nat → Prop} (L : Laws P) : AtRow P 74983 124416 :=
  splitTwo (r:=74983) (h:=124416) (branch05976 L) (l09807 L)


theorem branch05978 {P : Nat → Prop} (L : Laws P) : AtRow P 33511 41472 :=
  splitThree (r:=33511) (h:=41472) (branch05974 L) (branch05977 L) (l05551 L)


theorem branch05979 {P : Nat → Prop} (L : Laws P) : AtRow P 5863 13824 :=
  splitThree (r:=5863) (h:=13824) (branch05971 L) (branch05972 L) (branch05978 L)


theorem branch05980 {P : Nat → Prop} (L : Laws P) : AtRow P 1008103 1492992 :=
  splitThree (r:=1008103) (h:=1492992) (l11880 L) (l11881 L) (l11785 L)


theorem branch05981 {P : Nat → Prop} (L : Laws P) : AtRow P 261607 746496 :=
  splitTwo (r:=261607) (h:=746496) (l11462 L) (branch05980 L)


theorem branch05982 {P : Nat → Prop} (L : Laws P) : AtRow P 12775 248832 :=
  splitThree (r:=12775) (h:=248832) (l10726 L) (branch05981 L) (l10727 L)


theorem branch05983 {P : Nat → Prop} (L : Laws P) : AtRow P 12775 124416 :=
  splitTwo (r:=12775) (h:=124416) (branch05982 L) (l09804 L)


theorem branch05984 {P : Nat → Prop} (L : Laws P) : AtRow P 95719 248832 :=
  splitThree (r:=95719) (h:=248832) (l10728 L) (l10729 L) (l11052 L)


theorem branch05985 {P : Nat → Prop} (L : Laws P) : AtRow P 95719 124416 :=
  splitTwo (r:=95719) (h:=124416) (branch05984 L) (l09805 L)


theorem branch05986 {P : Nat → Prop} (L : Laws P) : AtRow P 12775 41472 :=
  splitThree (r:=12775) (h:=41472) (branch05983 L) (l05550 L) (branch05985 L)


theorem branch05987 {P : Nat → Prop} (L : Laws P) : AtRow P 26599 41472 :=
  splitThree (r:=26599) (h:=41472) (l05555 L) (l08755 L) (l08756 L)


theorem branch05988 {P : Nat → Prop} (L : Laws P) : AtRow P 40423 41472 :=
  splitThree (r:=40423) (h:=41472) (l08758 L) (l05569 L) (l05570 L)


theorem branch05989 {P : Nat → Prop} (L : Laws P) : AtRow P 12775 13824 :=
  splitThree (r:=12775) (h:=13824) (branch05986 L) (branch05987 L) (branch05988 L)


theorem branch05990 {P : Nat → Prop} (L : Laws P) : AtRow P 5863 6912 :=
  splitTwo (r:=5863) (h:=6912) (branch05979 L) (branch05989 L)


theorem branch05991 {P : Nat → Prop} (L : Laws P) : AtRow P 2407 3456 :=
  splitTwo (r:=2407) (h:=3456) (branch05970 L) (branch05990 L)


theorem branch05992 {P : Nat → Prop} (L : Laws P) : AtRow P 103 1152 :=
  splitThree (r:=103) (h:=1152) (branch05944 L) (branch05961 L) (branch05991 L)


theorem branch05993 {P : Nat → Prop} (L : Laws P) : AtRow P 679 41472 :=
  splitThree (r:=679) (h:=41472) (l08738 L) (l05526 L) (l08739 L)


theorem branch05994 {P : Nat → Prop} (L : Laws P) : AtRow P 14503 41472 :=
  splitThree (r:=14503) (h:=41472) (l08745 L) (l08746 L) (l05537 L)


theorem branch05995 {P : Nat → Prop} (L : Laws P) : AtRow P 28327 124416 :=
  splitTwo (r:=28327) (h:=124416) (l09802 L) (l09803 L)


theorem branch05996 {P : Nat → Prop} (L : Laws P) : AtRow P 28327 41472 :=
  splitThree (r:=28327) (h:=41472) (branch05995 L) (l08747 L) (l08748 L)


theorem branch05997 {P : Nat → Prop} (L : Laws P) : AtRow P 679 13824 :=
  splitThree (r:=679) (h:=13824) (branch05993 L) (branch05994 L) (branch05996 L)


theorem branch05998 {P : Nat → Prop} (L : Laws P) : AtRow P 7591 41472 :=
  splitThree (r:=7591) (h:=41472) (l05541 L) (l05542 L) (l05543 L)


theorem branch05999 {P : Nat → Prop} (L : Laws P) : AtRow P 21415 41472 :=
  splitThree (r:=21415) (h:=41472) (l05527 L) (l05528 L) (l05529 L)


theorem branch06000 {P : Nat → Prop} (L : Laws P) : AtRow P 35239 41472 :=
  splitThree (r:=35239) (h:=41472) (l05538 L) (l05539 L) (l05540 L)


theorem branch06001 {P : Nat → Prop} (L : Laws P) : AtRow P 7591 13824 :=
  splitThree (r:=7591) (h:=13824) (branch05998 L) (branch05999 L) (branch06000 L)


theorem branch06002 {P : Nat → Prop} (L : Laws P) : AtRow P 679 6912 :=
  splitTwo (r:=679) (h:=6912) (branch05997 L) (branch06001 L)


theorem branch06003 {P : Nat → Prop} (L : Laws P) : AtRow P 4135 41472 :=
  splitThree (r:=4135) (h:=41472) (l05532 L) (l05533 L) (l05534 L)


theorem branch06004 {P : Nat → Prop} (L : Laws P) : AtRow P 17959 41472 :=
  splitThree (r:=17959) (h:=41472) (l08749 L) (l08750 L) (l08751 L)


theorem branch06005 {P : Nat → Prop} (L : Laws P) : AtRow P 31783 41472 :=
  splitThree (r:=31783) (h:=41472) (l08742 L) (l05531 L) (l08743 L)


theorem branch06006 {P : Nat → Prop} (L : Laws P) : AtRow P 4135 13824 :=
  splitThree (r:=4135) (h:=13824) (branch06003 L) (branch06004 L) (branch06005 L)


theorem branch06007 {P : Nat → Prop} (L : Laws P) : AtRow P 11047 41472 :=
  splitThree (r:=11047) (h:=41472) (l05530 L) (l08740 L) (l08741 L)


theorem branch06008 {P : Nat → Prop} (L : Laws P) : AtRow P 24871 41472 :=
  splitThree (r:=24871) (h:=41472) (l05535 L) (l05536 L) (l08744 L)


theorem branch06009 {P : Nat → Prop} (L : Laws P) : AtRow P 38695 41472 :=
  splitThree (r:=38695) (h:=41472) (l08752 L) (l08753 L) (l08754 L)


theorem branch06010 {P : Nat → Prop} (L : Laws P) : AtRow P 11047 13824 :=
  splitThree (r:=11047) (h:=13824) (branch06007 L) (branch06008 L) (branch06009 L)


theorem branch06011 {P : Nat → Prop} (L : Laws P) : AtRow P 4135 6912 :=
  splitTwo (r:=4135) (h:=6912) (branch06006 L) (branch06010 L)


theorem branch06012 {P : Nat → Prop} (L : Laws P) : AtRow P 679 3456 :=
  splitTwo (r:=679) (h:=3456) (branch06002 L) (branch06011 L)


theorem branch06013 {P : Nat → Prop} (L : Laws P) : AtRow P 1831 41472 :=
  splitThree (r:=1831) (h:=41472) (l05455 L) (l05456 L) (l05457 L)


theorem branch06014 {P : Nat → Prop} (L : Laws P) : AtRow P 22567 41472 :=
  splitThree (r:=22567) (h:=41472) (l05458 L) (l05459 L) (l05460 L)


theorem branch06015 {P : Nat → Prop} (L : Laws P) : AtRow P 1831 20736 :=
  splitTwo (r:=1831) (h:=20736) (branch06013 L) (branch06014 L)


theorem branch06016 {P : Nat → Prop} (L : Laws P) : AtRow P 12199 41472 :=
  splitThree (r:=12199) (h:=41472) (l05461 L) (l05462 L) (l05463 L)


theorem branch06017 {P : Nat → Prop} (L : Laws P) : AtRow P 32935 41472 :=
  splitThree (r:=32935) (h:=41472) (l05464 L) (l05465 L) (l05466 L)


theorem branch06018 {P : Nat → Prop} (L : Laws P) : AtRow P 12199 20736 :=
  splitTwo (r:=12199) (h:=20736) (branch06016 L) (branch06017 L)


theorem branch06019 {P : Nat → Prop} (L : Laws P) : AtRow P 1831 10368 :=
  splitTwo (r:=1831) (h:=10368) (branch06015 L) (branch06018 L)


theorem branch06020 {P : Nat → Prop} (L : Laws P) : AtRow P 8743 41472 :=
  splitThree (r:=8743) (h:=41472) (l08716 L) (l01511 L) (l08717 L)


theorem branch06021 {P : Nat → Prop} (L : Laws P) : AtRow P 29479 41472 :=
  splitThree (r:=29479) (h:=41472) (l08718 L) (l08719 L) (l01512 L)


theorem branch06022 {P : Nat → Prop} (L : Laws P) : AtRow P 8743 20736 :=
  splitTwo (r:=8743) (h:=20736) (branch06020 L) (branch06021 L)


theorem branch06023 {P : Nat → Prop} (L : Laws P) : AtRow P 19111 41472 :=
  splitThree (r:=19111) (h:=41472) (l05467 L) (l08720 L) (l08721 L)


theorem branch06024 {P : Nat → Prop} (L : Laws P) : AtRow P 39847 41472 :=
  splitThree (r:=39847) (h:=41472) (l05468 L) (l05469 L) (l05470 L)


theorem branch06025 {P : Nat → Prop} (L : Laws P) : AtRow P 19111 20736 :=
  splitTwo (r:=19111) (h:=20736) (branch06023 L) (branch06024 L)


theorem branch06026 {P : Nat → Prop} (L : Laws P) : AtRow P 8743 10368 :=
  splitTwo (r:=8743) (h:=10368) (branch06022 L) (branch06025 L)


theorem branch06027 {P : Nat → Prop} (L : Laws P) : AtRow P 1831 3456 :=
  splitThree (r:=1831) (h:=3456) (branch06019 L) (l00277 L) (branch06026 L)


theorem branch06028 {P : Nat → Prop} (L : Laws P) : AtRow P 2983 41472 :=
  splitThree (r:=2983) (h:=41472) (l05504 L) (l05505 L) (l05506 L)


theorem branch06029 {P : Nat → Prop} (L : Laws P) : AtRow P 16807 41472 :=
  splitThree (r:=16807) (h:=41472) (l05517 L) (l05518 L) (l05519 L)


theorem branch06030 {P : Nat → Prop} (L : Laws P) : AtRow P 2983 13824 :=
  splitThree (r:=2983) (h:=13824) (branch06028 L) (branch06029 L) (l01156 L)


theorem branch06031 {P : Nat → Prop} (L : Laws P) : AtRow P 9895 13824 :=
  splitThree (r:=9895) (h:=13824) (l01155 L) (l01153 L) (l01154 L)


theorem branch06032 {P : Nat → Prop} (L : Laws P) : AtRow P 2983 6912 :=
  splitTwo (r:=2983) (h:=6912) (branch06030 L) (branch06031 L)


theorem branch06033 {P : Nat → Prop} (L : Laws P) : AtRow P 6439 41472 :=
  splitThree (r:=6439) (h:=41472) (l01518 L) (l05513 L) (l05514 L)


theorem branch06034 {P : Nat → Prop} (L : Laws P) : AtRow P 20263 41472 :=
  splitThree (r:=20263) (h:=41472) (l05520 L) (l05521 L) (l05522 L)


theorem branch06035 {P : Nat → Prop} (L : Laws P) : AtRow P 34087 41472 :=
  splitThree (r:=34087) (h:=41472) (l05510 L) (l05511 L) (l05512 L)


theorem branch06036 {P : Nat → Prop} (L : Laws P) : AtRow P 6439 13824 :=
  splitThree (r:=6439) (h:=13824) (branch06033 L) (branch06034 L) (branch06035 L)


theorem branch06037 {P : Nat → Prop} (L : Laws P) : AtRow P 13351 41472 :=
  splitThree (r:=13351) (h:=41472) (l05507 L) (l05508 L) (l05509 L)


theorem branch06038 {P : Nat → Prop} (L : Laws P) : AtRow P 27175 41472 :=
  splitThree (r:=27175) (h:=41472) (l05515 L) (l01519 L) (l05516 L)


theorem branch06039 {P : Nat → Prop} (L : Laws P) : AtRow P 40999 41472 :=
  splitThree (r:=40999) (h:=41472) (l05523 L) (l05524 L) (l05525 L)


theorem branch06040 {P : Nat → Prop} (L : Laws P) : AtRow P 13351 13824 :=
  splitThree (r:=13351) (h:=13824) (branch06037 L) (branch06038 L) (branch06039 L)


theorem branch06041 {P : Nat → Prop} (L : Laws P) : AtRow P 6439 6912 :=
  splitTwo (r:=6439) (h:=6912) (branch06036 L) (branch06040 L)


theorem branch06042 {P : Nat → Prop} (L : Laws P) : AtRow P 2983 3456 :=
  splitTwo (r:=2983) (h:=3456) (branch06032 L) (branch06041 L)


theorem branch06043 {P : Nat → Prop} (L : Laws P) : AtRow P 679 1152 :=
  splitThree (r:=679) (h:=1152) (branch06012 L) (branch06027 L) (branch06042 L)


theorem branch06044 {P : Nat → Prop} (L : Laws P) : AtRow P 103 576 :=
  splitTwo (r:=103) (h:=576) (branch05992 L) (branch06043 L)


theorem branch06045 {P : Nat → Prop} (L : Laws P) : AtRow P 391 41472 :=
  splitThree (r:=391) (h:=41472) (l05471 L) (l05472 L) (l05473 L)


theorem branch06046 {P : Nat → Prop} (L : Laws P) : AtRow P 391 20736 :=
  splitTwo (r:=391) (h:=20736) (branch06045 L) (l01149 L)


theorem branch06047 {P : Nat → Prop} (L : Laws P) : AtRow P 10759 41472 :=
  splitThree (r:=10759) (h:=41472) (l05474 L) (l05475 L) (l05476 L)


theorem branch06048 {P : Nat → Prop} (L : Laws P) : AtRow P 10759 20736 :=
  splitTwo (r:=10759) (h:=20736) (branch06047 L) (l01150 L)


theorem branch06049 {P : Nat → Prop} (L : Laws P) : AtRow P 391 10368 :=
  splitTwo (r:=391) (h:=10368) (branch06046 L) (branch06048 L)


theorem branch06050 {P : Nat → Prop} (L : Laws P) : AtRow P 24583 41472 :=
  splitThree (r:=24583) (h:=41472) (l05477 L) (l05478 L) (l01515 L)


theorem branch06051 {P : Nat → Prop} (L : Laws P) : AtRow P 3847 20736 :=
  splitTwo (r:=3847) (h:=20736) (l01151 L) (branch06050 L)


theorem branch06052 {P : Nat → Prop} (L : Laws P) : AtRow P 14215 41472 :=
  splitThree (r:=14215) (h:=41472) (l01516 L) (l05479 L) (l05480 L)


theorem branch06053 {P : Nat → Prop} (L : Laws P) : AtRow P 14215 20736 :=
  splitTwo (r:=14215) (h:=20736) (branch06052 L) (l01152 L)


theorem branch06054 {P : Nat → Prop} (L : Laws P) : AtRow P 3847 10368 :=
  splitTwo (r:=3847) (h:=10368) (branch06051 L) (branch06053 L)


theorem branch06055 {P : Nat → Prop} (L : Laws P) : AtRow P 391 3456 :=
  splitThree (r:=391) (h:=3456) (branch06049 L) (branch06054 L) (l00292 L)


theorem branch06056 {P : Nat → Prop} (L : Laws P) : AtRow P 1543 41472 :=
  splitThree (r:=1543) (h:=41472) (l08759 L) (l05571 L) (l05572 L)


theorem branch06057 {P : Nat → Prop} (L : Laws P) : AtRow P 15367 41472 :=
  splitThree (r:=15367) (h:=41472) (l08762 L) (l08763 L) (l08764 L)


theorem branch06058 {P : Nat → Prop} (L : Laws P) : AtRow P 29191 41472 :=
  splitThree (r:=29191) (h:=41472) (l08765 L) (l08766 L) (l05577 L)


theorem branch06059 {P : Nat → Prop} (L : Laws P) : AtRow P 1543 13824 :=
  splitThree (r:=1543) (h:=13824) (branch06056 L) (branch06057 L) (branch06058 L)


theorem branch06060 {P : Nat → Prop} (L : Laws P) : AtRow P 8455 13824 :=
  splitThree (r:=8455) (h:=13824) (l01161 L) (l01157 L) (l01160 L)


theorem branch06061 {P : Nat → Prop} (L : Laws P) : AtRow P 1543 6912 :=
  splitTwo (r:=1543) (h:=6912) (branch06059 L) (branch06060 L)


theorem branch06062 {P : Nat → Prop} (L : Laws P) : AtRow P 4999 41472 :=
  splitThree (r:=4999) (h:=41472) (l05575 L) (l05576 L) (l08761 L)


theorem branch06063 {P : Nat → Prop} (L : Laws P) : AtRow P 18823 41472 :=
  splitThree (r:=18823) (h:=41472) (l05578 L) (l08767 L) (l08768 L)


theorem branch06064 {P : Nat → Prop} (L : Laws P) : AtRow P 32647 41472 :=
  splitThree (r:=32647) (h:=41472) (l08760 L) (l05573 L) (l05574 L)


theorem branch06065 {P : Nat → Prop} (L : Laws P) : AtRow P 4999 13824 :=
  splitThree (r:=4999) (h:=13824) (branch06062 L) (branch06063 L) (branch06064 L)


theorem branch06066 {P : Nat → Prop} (L : Laws P) : AtRow P 11911 13824 :=
  splitThree (r:=11911) (h:=13824) (l01158 L) (l01159 L) (l01162 L)


theorem branch06067 {P : Nat → Prop} (L : Laws P) : AtRow P 4999 6912 :=
  splitTwo (r:=4999) (h:=6912) (branch06065 L) (branch06066 L)


theorem branch06068 {P : Nat → Prop} (L : Laws P) : AtRow P 1543 3456 :=
  splitTwo (r:=1543) (h:=3456) (branch06061 L) (branch06067 L)


theorem branch06069 {P : Nat → Prop} (L : Laws P) : AtRow P 6151 41472 :=
  splitThree (r:=6151) (h:=41472) (l08722 L) (l08723 L) (l01513 L)


theorem branch06070 {P : Nat → Prop} (L : Laws P) : AtRow P 6151 20736 :=
  splitTwo (r:=6151) (h:=20736) (branch06069 L) (l01145 L)


theorem branch06071 {P : Nat → Prop} (L : Laws P) : AtRow P 37255 41472 :=
  splitThree (r:=37255) (h:=41472) (l08724 L) (l08725 L) (l01514 L)


theorem branch06072 {P : Nat → Prop} (L : Laws P) : AtRow P 16519 20736 :=
  splitTwo (r:=16519) (h:=20736) (l01146 L) (branch06071 L)


theorem branch06073 {P : Nat → Prop} (L : Laws P) : AtRow P 6151 10368 :=
  splitTwo (r:=6151) (h:=10368) (branch06070 L) (branch06072 L)


theorem branch06074 {P : Nat → Prop} (L : Laws P) : AtRow P 9607 41472 :=
  splitThree (r:=9607) (h:=41472) (l08726 L) (l08727 L) (l08728 L)


theorem branch06075 {P : Nat → Prop} (L : Laws P) : AtRow P 9607 20736 :=
  splitTwo (r:=9607) (h:=20736) (branch06074 L) (l01147 L)


theorem branch06076 {P : Nat → Prop} (L : Laws P) : AtRow P 19975 41472 :=
  splitThree (r:=19975) (h:=41472) (l08729 L) (l08730 L) (l08731 L)


theorem branch06077 {P : Nat → Prop} (L : Laws P) : AtRow P 19975 20736 :=
  splitTwo (r:=19975) (h:=20736) (branch06076 L) (l01148 L)


theorem branch06078 {P : Nat → Prop} (L : Laws P) : AtRow P 9607 10368 :=
  splitTwo (r:=9607) (h:=10368) (branch06075 L) (branch06077 L)


theorem branch06079 {P : Nat → Prop} (L : Laws P) : AtRow P 2695 3456 :=
  splitThree (r:=2695) (h:=3456) (l00278 L) (branch06073 L) (branch06078 L)


theorem branch06080 {P : Nat → Prop} (L : Laws P) : AtRow P 391 1152 :=
  splitThree (r:=391) (h:=1152) (branch06055 L) (branch06068 L) (branch06079 L)


theorem branch06081 {P : Nat → Prop} (L : Laws P) : AtRow P 967 1152 :=
  splitThree (r:=967) (h:=1152) (l00183 L) (l00184 L) (l00185 L)


theorem branch06082 {P : Nat → Prop} (L : Laws P) : AtRow P 391 576 :=
  splitTwo (r:=391) (h:=576) (branch06080 L) (branch06081 L)


theorem branch06083 {P : Nat → Prop} (L : Laws P) : AtRow P 103 288 :=
  splitTwo (r:=103) (h:=288) (branch06044 L) (branch06082 L)


theorem branch06084 {P : Nat → Prop} (L : Laws P) : AtRow P 103 144 :=
  splitTwo (r:=103) (h:=144) (branch06083 L) (l00031 L)


theorem branch06085 {P : Nat → Prop} (L : Laws P) : AtRow P 31 72 :=
  splitTwo (r:=31) (h:=72) (branch05925 L) (branch06084 L)


theorem branch06086 {P : Nat → Prop} (L : Laws P) : AtRow P 199 1152 :=
  splitThree (r:=199) (h:=1152) (l00186 L) (l00187 L) (l00188 L)


theorem branch06087 {P : Nat → Prop} (L : Laws P) : AtRow P 208135 248832 :=
  splitThree (r:=208135) (h:=248832) (l10735 L) (l11056 L) (l10736 L)


theorem branch06088 {P : Nat → Prop} (L : Laws P) : AtRow P 83719 124416 :=
  splitTwo (r:=83719) (h:=124416) (l09813 L) (branch06087 L)


theorem branch06089 {P : Nat → Prop} (L : Laws P) : AtRow P 775 41472 :=
  splitThree (r:=775) (h:=41472) (l08853 L) (l08854 L) (branch06088 L)


theorem branch06090 {P : Nat → Prop} (L : Laws P) : AtRow P 97543 124416 :=
  splitTwo (r:=97543) (h:=124416) (l09814 L) (l09815 L)


theorem branch06091 {P : Nat → Prop} (L : Laws P) : AtRow P 14599 41472 :=
  splitThree (r:=14599) (h:=41472) (l05687 L) (l05688 L) (branch06090 L)


theorem branch06092 {P : Nat → Prop} (L : Laws P) : AtRow P 152839 248832 :=
  splitThree (r:=152839) (h:=248832) (l10737 L) (l10738 L) (l10739 L)


theorem branch06093 {P : Nat → Prop} (L : Laws P) : AtRow P 28423 124416 :=
  splitTwo (r:=28423) (h:=124416) (l09816 L) (branch06092 L)


theorem branch06094 {P : Nat → Prop} (L : Laws P) : AtRow P 28423 41472 :=
  splitThree (r:=28423) (h:=41472) (branch06093 L) (l08866 L) (l08867 L)


theorem branch06095 {P : Nat → Prop} (L : Laws P) : AtRow P 775 13824 :=
  splitThree (r:=775) (h:=13824) (branch06089 L) (branch06091 L) (branch06094 L)


theorem branch06096 {P : Nat → Prop} (L : Laws P) : AtRow P 5383 41472 :=
  splitThree (r:=5383) (h:=41472) (l08775 L) (l05580 L) (l08776 L)


theorem branch06097 {P : Nat → Prop} (L : Laws P) : AtRow P 19207 41472 :=
  splitThree (r:=19207) (h:=41472) (l08782 L) (l05584 L) (l08783 L)


theorem branch06098 {P : Nat → Prop} (L : Laws P) : AtRow P 74503 124416 :=
  splitTwo (r:=74503) (h:=124416) (l09809 L) (l09810 L)


theorem branch06099 {P : Nat → Prop} (L : Laws P) : AtRow P 33031 41472 :=
  splitThree (r:=33031) (h:=41472) (l08773 L) (branch06098 L) (l08774 L)


theorem branch06100 {P : Nat → Prop} (L : Laws P) : AtRow P 5383 13824 :=
  splitThree (r:=5383) (h:=13824) (branch06096 L) (branch06097 L) (branch06099 L)


theorem branch06101 {P : Nat → Prop} (L : Laws P) : AtRow P 9991 41472 :=
  splitThree (r:=9991) (h:=41472) (l05678 L) (l05679 L) (l05680 L)


theorem branch06102 {P : Nat → Prop} (L : Laws P) : AtRow P 23815 41472 :=
  splitThree (r:=23815) (h:=41472) (l05668 L) (l05669 L) (l05670 L)


theorem branch06103 {P : Nat → Prop} (L : Laws P) : AtRow P 37639 41472 :=
  splitThree (r:=37639) (h:=41472) (l05675 L) (l05676 L) (l05677 L)


theorem branch06104 {P : Nat → Prop} (L : Laws P) : AtRow P 9991 13824 :=
  splitThree (r:=9991) (h:=13824) (branch06101 L) (branch06102 L) (branch06103 L)


theorem branch06105 {P : Nat → Prop} (L : Laws P) : AtRow P 775 4608 :=
  splitThree (r:=775) (h:=4608) (branch06095 L) (branch06100 L) (branch06104 L)


theorem branch06106 {P : Nat → Prop} (L : Laws P) : AtRow P 3079 41472 :=
  splitThree (r:=3079) (h:=41472) (l05665 L) (l05666 L) (l05667 L)


theorem branch06107 {P : Nat → Prop} (L : Laws P) : AtRow P 16903 41472 :=
  splitThree (r:=16903) (h:=41472) (l05672 L) (l05673 L) (l05674 L)


theorem branch06108 {P : Nat → Prop} (L : Laws P) : AtRow P 30727 41472 :=
  splitThree (r:=30727) (h:=41472) (l05681 L) (l05682 L) (l05683 L)


theorem branch06109 {P : Nat → Prop} (L : Laws P) : AtRow P 3079 13824 :=
  splitThree (r:=3079) (h:=13824) (branch06106 L) (branch06107 L) (branch06108 L)


theorem branch06110 {P : Nat → Prop} (L : Laws P) : AtRow P 7687 41472 :=
  splitThree (r:=7687) (h:=41472) (l08864 L) (l08865 L) (l05690 L)


theorem branch06111 {P : Nat → Prop} (L : Laws P) : AtRow P 21511 41472 :=
  splitThree (r:=21511) (h:=41472) (l08855 L) (l08856 L) (l08857 L)


theorem branch06112 {P : Nat → Prop} (L : Laws P) : AtRow P 35335 41472 :=
  splitThree (r:=35335) (h:=41472) (l08862 L) (l05689 L) (l08863 L)


theorem branch06113 {P : Nat → Prop} (L : Laws P) : AtRow P 7687 13824 :=
  splitThree (r:=7687) (h:=13824) (branch06110 L) (branch06111 L) (branch06112 L)


theorem branch06114 {P : Nat → Prop} (L : Laws P) : AtRow P 12295 41472 :=
  splitThree (r:=12295) (h:=41472) (l08771 L) (l05579 L) (l08772 L)


theorem branch06115 {P : Nat → Prop} (L : Laws P) : AtRow P 26119 41472 :=
  splitThree (r:=26119) (h:=41472) (l08777 L) (l08778 L) (l05581 L)


theorem branch06116 {P : Nat → Prop} (L : Laws P) : AtRow P 39943 41472 :=
  splitThree (r:=39943) (h:=41472) (l08784 L) (l08785 L) (l05585 L)


theorem branch06117 {P : Nat → Prop} (L : Laws P) : AtRow P 12295 13824 :=
  splitThree (r:=12295) (h:=13824) (branch06114 L) (branch06115 L) (branch06116 L)


theorem branch06118 {P : Nat → Prop} (L : Laws P) : AtRow P 3079 4608 :=
  splitThree (r:=3079) (h:=4608) (branch06109 L) (branch06113 L) (branch06117 L)


theorem branch06119 {P : Nat → Prop} (L : Laws P) : AtRow P 775 2304 :=
  splitTwo (r:=775) (h:=2304) (branch06105 L) (branch06118 L)


theorem branch06120 {P : Nat → Prop} (L : Laws P) : AtRow P 43399 248832 :=
  splitThree (r:=43399) (h:=248832) (l11054 L) (l10734 L) (l11055 L)


theorem branch06121 {P : Nat → Prop} (L : Laws P) : AtRow P 43399 124416 :=
  splitTwo (r:=43399) (h:=124416) (branch06120 L) (l09808 L)


theorem branch06122 {P : Nat → Prop} (L : Laws P) : AtRow P 1927 41472 :=
  splitThree (r:=1927) (h:=41472) (l08769 L) (branch06121 L) (l08770 L)


theorem branch06123 {P : Nat → Prop} (L : Laws P) : AtRow P 15751 41472 :=
  splitThree (r:=15751) (h:=41472) (l05582 L) (l08779 L) (l01521 L)


theorem branch06124 {P : Nat → Prop} (L : Laws P) : AtRow P 29575 41472 :=
  splitThree (r:=29575) (h:=41472) (l05583 L) (l08780 L) (l08781 L)


theorem branch06125 {P : Nat → Prop} (L : Laws P) : AtRow P 1927 13824 :=
  splitThree (r:=1927) (h:=13824) (branch06122 L) (branch06123 L) (branch06124 L)


theorem branch06126 {P : Nat → Prop} (L : Laws P) : AtRow P 20359 41472 :=
  splitThree (r:=20359) (h:=41472) (l08851 L) (l05684 L) (l08852 L)


theorem branch06127 {P : Nat → Prop} (L : Laws P) : AtRow P 34183 41472 :=
  splitThree (r:=34183) (h:=41472) (l08850 L) (l05671 L) (l01522 L)


theorem branch06128 {P : Nat → Prop} (L : Laws P) : AtRow P 6535 13824 :=
  splitThree (r:=6535) (h:=13824) (l01167 L) (branch06126 L) (branch06127 L)


theorem branch06129 {P : Nat → Prop} (L : Laws P) : AtRow P 11143 41472 :=
  splitThree (r:=11143) (h:=41472) (l08858 L) (l08859 L) (l08860 L)


theorem branch06130 {P : Nat → Prop} (L : Laws P) : AtRow P 24967 41472 :=
  splitThree (r:=24967) (h:=41472) (l05685 L) (l08861 L) (l05686 L)


theorem branch06131 {P : Nat → Prop} (L : Laws P) : AtRow P 38791 41472 :=
  splitThree (r:=38791) (h:=41472) (l05691 L) (l05692 L) (l05693 L)


theorem branch06132 {P : Nat → Prop} (L : Laws P) : AtRow P 11143 13824 :=
  splitThree (r:=11143) (h:=13824) (branch06129 L) (branch06130 L) (branch06131 L)


theorem branch06133 {P : Nat → Prop} (L : Laws P) : AtRow P 1927 4608 :=
  splitThree (r:=1927) (h:=4608) (branch06125 L) (branch06128 L) (branch06132 L)


theorem branch06134 {P : Nat → Prop} (L : Laws P) : AtRow P 4231 13824 :=
  splitThree (r:=4231) (h:=13824) (l01171 L) (l01172 L) (l01170 L)


theorem branch06135 {P : Nat → Prop} (L : Laws P) : AtRow P 8839 13824 :=
  splitThree (r:=8839) (h:=13824) (l01165 L) (l01163 L) (l01164 L)


theorem branch06136 {P : Nat → Prop} (L : Laws P) : AtRow P 13447 13824 :=
  splitThree (r:=13447) (h:=13824) (l01166 L) (l01168 L) (l01169 L)


theorem branch06137 {P : Nat → Prop} (L : Laws P) : AtRow P 4231 4608 :=
  splitThree (r:=4231) (h:=4608) (branch06134 L) (branch06135 L) (branch06136 L)


theorem branch06138 {P : Nat → Prop} (L : Laws P) : AtRow P 1927 2304 :=
  splitTwo (r:=1927) (h:=2304) (branch06133 L) (branch06137 L)


theorem branch06139 {P : Nat → Prop} (L : Laws P) : AtRow P 775 1152 :=
  splitTwo (r:=775) (h:=1152) (branch06119 L) (branch06138 L)


theorem branch06140 {P : Nat → Prop} (L : Laws P) : AtRow P 199 576 :=
  splitTwo (r:=199) (h:=576) (branch06086 L) (branch06139 L)


theorem branch06141 {P : Nat → Prop} (L : Laws P) : AtRow P 487 41472 :=
  splitThree (r:=487) (h:=41472) (l05618 L) (l08826 L) (l05619 L)


theorem branch06142 {P : Nat → Prop} (L : Laws P) : AtRow P 14311 41472 :=
  splitThree (r:=14311) (h:=41472) (l05633 L) (l05634 L) (l05635 L)


theorem branch06143 {P : Nat → Prop} (L : Laws P) : AtRow P 28135 41472 :=
  splitThree (r:=28135) (h:=41472) (l05639 L) (l08832 L) (l08833 L)


theorem branch06144 {P : Nat → Prop} (L : Laws P) : AtRow P 487 13824 :=
  splitThree (r:=487) (h:=13824) (branch06141 L) (branch06142 L) (branch06143 L)


theorem branch06145 {P : Nat → Prop} (L : Laws P) : AtRow P 5095 41472 :=
  splitThree (r:=5095) (h:=41472) (l01523 L) (l08871 L) (l08872 L)


theorem branch06146 {P : Nat → Prop} (L : Laws P) : AtRow P 18919 41472 :=
  splitThree (r:=18919) (h:=41472) (l08875 L) (l08876 L) (l08877 L)


theorem branch06147 {P : Nat → Prop} (L : Laws P) : AtRow P 32743 41472 :=
  splitThree (r:=32743) (h:=41472) (l08869 L) (l08870 L) (l05701 L)


theorem branch06148 {P : Nat → Prop} (L : Laws P) : AtRow P 5095 13824 :=
  splitThree (r:=5095) (h:=13824) (branch06145 L) (branch06146 L) (branch06147 L)


theorem branch06149 {P : Nat → Prop} (L : Laws P) : AtRow P 9703 41472 :=
  splitThree (r:=9703) (h:=41472) (l08820 L) (l08821 L) (l08822 L)


theorem branch06150 {P : Nat → Prop} (L : Laws P) : AtRow P 23527 41472 :=
  splitThree (r:=23527) (h:=41472) (l08811 L) (l08812 L) (l08813 L)


theorem branch06151 {P : Nat → Prop} (L : Laws P) : AtRow P 37351 41472 :=
  splitThree (r:=37351) (h:=41472) (l08817 L) (l08818 L) (l08819 L)


theorem branch06152 {P : Nat → Prop} (L : Laws P) : AtRow P 9703 13824 :=
  splitThree (r:=9703) (h:=13824) (branch06149 L) (branch06150 L) (branch06151 L)


theorem branch06153 {P : Nat → Prop} (L : Laws P) : AtRow P 487 4608 :=
  splitThree (r:=487) (h:=4608) (branch06144 L) (branch06148 L) (branch06152 L)


theorem branch06154 {P : Nat → Prop} (L : Laws P) : AtRow P 2791 41472 :=
  splitThree (r:=2791) (h:=41472) (l08808 L) (l08809 L) (l08810 L)


theorem branch06155 {P : Nat → Prop} (L : Laws P) : AtRow P 16615 41472 :=
  splitThree (r:=16615) (h:=41472) (l08814 L) (l08815 L) (l08816 L)


theorem branch06156 {P : Nat → Prop} (L : Laws P) : AtRow P 30439 41472 :=
  splitThree (r:=30439) (h:=41472) (l08823 L) (l08824 L) (l08825 L)


theorem branch06157 {P : Nat → Prop} (L : Laws P) : AtRow P 2791 13824 :=
  splitThree (r:=2791) (h:=13824) (branch06154 L) (branch06155 L) (branch06156 L)


theorem branch06158 {P : Nat → Prop} (L : Laws P) : AtRow P 7399 41472 :=
  splitThree (r:=7399) (h:=41472) (l08829 L) (l08830 L) (l08831 L)


theorem branch06159 {P : Nat → Prop} (L : Laws P) : AtRow P 21223 41472 :=
  splitThree (r:=21223) (h:=41472) (l05620 L) (l08827 L) (l08828 L)


theorem branch06160 {P : Nat → Prop} (L : Laws P) : AtRow P 35047 41472 :=
  splitThree (r:=35047) (h:=41472) (l05636 L) (l05637 L) (l05638 L)


theorem branch06161 {P : Nat → Prop} (L : Laws P) : AtRow P 7399 13824 :=
  splitThree (r:=7399) (h:=13824) (branch06158 L) (branch06159 L) (branch06160 L)


theorem branch06162 {P : Nat → Prop} (L : Laws P) : AtRow P 136423 248832 :=
  splitThree (r:=136423) (h:=248832) (l10740 L) (l11057 L) (l10741 L)


theorem branch06163 {P : Nat → Prop} (L : Laws P) : AtRow P 12007 124416 :=
  splitTwo (r:=12007) (h:=124416) (l09817 L) (branch06162 L)


theorem branch06164 {P : Nat → Prop} (L : Laws P) : AtRow P 12007 41472 :=
  splitThree (r:=12007) (h:=41472) (branch06163 L) (l05700 L) (l08868 L)


theorem branch06165 {P : Nat → Prop} (L : Laws P) : AtRow P 25831 41472 :=
  splitThree (r:=25831) (h:=41472) (l08873 L) (l01524 L) (l08874 L)


theorem branch06166 {P : Nat → Prop} (L : Laws P) : AtRow P 81127 248832 :=
  splitThree (r:=81127) (h:=248832) (l10742 L) (l11058 L) (l10743 L)


theorem branch06167 {P : Nat → Prop} (L : Laws P) : AtRow P 81127 124416 :=
  splitTwo (r:=81127) (h:=124416) (branch06166 L) (l09818 L)


theorem branch06168 {P : Nat → Prop} (L : Laws P) : AtRow P 39655 41472 :=
  splitThree (r:=39655) (h:=41472) (l08878 L) (branch06167 L) (l08879 L)


theorem branch06169 {P : Nat → Prop} (L : Laws P) : AtRow P 12007 13824 :=
  splitThree (r:=12007) (h:=13824) (branch06164 L) (branch06165 L) (branch06168 L)


theorem branch06170 {P : Nat → Prop} (L : Laws P) : AtRow P 2791 4608 :=
  splitThree (r:=2791) (h:=4608) (branch06157 L) (branch06161 L) (branch06169 L)


theorem branch06171 {P : Nat → Prop} (L : Laws P) : AtRow P 487 2304 :=
  splitTwo (r:=487) (h:=2304) (branch06153 L) (branch06170 L)


theorem branch06172 {P : Nat → Prop} (L : Laws P) : AtRow P 1639 41472 :=
  splitThree (r:=1639) (h:=41472) (l05694 L) (l05695 L) (l05696 L)


theorem branch06173 {P : Nat → Prop} (L : Laws P) : AtRow P 15463 41472 :=
  splitThree (r:=15463) (h:=41472) (l05702 L) (l05703 L) (l05704 L)


theorem branch06174 {P : Nat → Prop} (L : Laws P) : AtRow P 29287 41472 :=
  splitThree (r:=29287) (h:=41472) (l05711 L) (l05712 L) (l05713 L)


theorem branch06175 {P : Nat → Prop} (L : Laws P) : AtRow P 1639 13824 :=
  splitThree (r:=1639) (h:=13824) (branch06172 L) (branch06173 L) (branch06174 L)


theorem branch06176 {P : Nat → Prop} (L : Laws P) : AtRow P 6247 41472 :=
  splitThree (r:=6247) (h:=41472) (l05606 L) (l05607 L) (l05608 L)


theorem branch06177 {P : Nat → Prop} (L : Laws P) : AtRow P 20071 41472 :=
  splitThree (r:=20071) (h:=41472) (l05612 L) (l05613 L) (l05614 L)


theorem branch06178 {P : Nat → Prop} (L : Laws P) : AtRow P 33895 41472 :=
  splitThree (r:=33895) (h:=41472) (l05603 L) (l05604 L) (l05605 L)


theorem branch06179 {P : Nat → Prop} (L : Laws P) : AtRow P 6247 13824 :=
  splitThree (r:=6247) (h:=13824) (branch06176 L) (branch06177 L) (branch06178 L)


theorem branch06180 {P : Nat → Prop} (L : Laws P) : AtRow P 10855 41472 :=
  splitThree (r:=10855) (h:=41472) (l05621 L) (l05622 L) (l05623 L)


theorem branch06181 {P : Nat → Prop} (L : Laws P) : AtRow P 24679 41472 :=
  splitThree (r:=24679) (h:=41472) (l05630 L) (l05631 L) (l05632 L)


theorem branch06182 {P : Nat → Prop} (L : Laws P) : AtRow P 38503 41472 :=
  splitThree (r:=38503) (h:=41472) (l05643 L) (l05644 L) (l05645 L)


theorem branch06183 {P : Nat → Prop} (L : Laws P) : AtRow P 10855 13824 :=
  splitThree (r:=10855) (h:=13824) (branch06180 L) (branch06181 L) (branch06182 L)


theorem branch06184 {P : Nat → Prop} (L : Laws P) : AtRow P 1639 4608 :=
  splitThree (r:=1639) (h:=4608) (branch06175 L) (branch06179 L) (branch06183 L)


theorem branch06185 {P : Nat → Prop} (L : Laws P) : AtRow P 3943 41472 :=
  splitThree (r:=3943) (h:=41472) (l05627 L) (l05628 L) (l05629 L)


theorem branch06186 {P : Nat → Prop} (L : Laws P) : AtRow P 17767 41472 :=
  splitThree (r:=17767) (h:=41472) (l05640 L) (l05641 L) (l05642 L)


theorem branch06187 {P : Nat → Prop} (L : Laws P) : AtRow P 31591 41472 :=
  splitThree (r:=31591) (h:=41472) (l05624 L) (l05625 L) (l05626 L)


theorem branch06188 {P : Nat → Prop} (L : Laws P) : AtRow P 3943 13824 :=
  splitThree (r:=3943) (h:=13824) (branch06185 L) (branch06186 L) (branch06187 L)


theorem branch06189 {P : Nat → Prop} (L : Laws P) : AtRow P 8551 41472 :=
  splitThree (r:=8551) (h:=41472) (l05708 L) (l05709 L) (l05710 L)


theorem branch06190 {P : Nat → Prop} (L : Laws P) : AtRow P 22375 41472 :=
  splitThree (r:=22375) (h:=41472) (l05697 L) (l05698 L) (l05699 L)


theorem branch06191 {P : Nat → Prop} (L : Laws P) : AtRow P 36199 41472 :=
  splitThree (r:=36199) (h:=41472) (l05705 L) (l05706 L) (l05707 L)


theorem branch06192 {P : Nat → Prop} (L : Laws P) : AtRow P 8551 13824 :=
  splitThree (r:=8551) (h:=13824) (branch06189 L) (branch06190 L) (branch06191 L)


theorem branch06193 {P : Nat → Prop} (L : Laws P) : AtRow P 13159 41472 :=
  splitThree (r:=13159) (h:=41472) (l05600 L) (l05601 L) (l05602 L)


theorem branch06194 {P : Nat → Prop} (L : Laws P) : AtRow P 26983 41472 :=
  splitThree (r:=26983) (h:=41472) (l05609 L) (l05610 L) (l05611 L)


theorem branch06195 {P : Nat → Prop} (L : Laws P) : AtRow P 40807 41472 :=
  splitThree (r:=40807) (h:=41472) (l05615 L) (l05616 L) (l05617 L)


theorem branch06196 {P : Nat → Prop} (L : Laws P) : AtRow P 13159 13824 :=
  splitThree (r:=13159) (h:=13824) (branch06193 L) (branch06194 L) (branch06195 L)


theorem branch06197 {P : Nat → Prop} (L : Laws P) : AtRow P 3943 4608 :=
  splitThree (r:=3943) (h:=4608) (branch06188 L) (branch06192 L) (branch06196 L)


theorem branch06198 {P : Nat → Prop} (L : Laws P) : AtRow P 1639 2304 :=
  splitTwo (r:=1639) (h:=2304) (branch06184 L) (branch06197 L)


theorem branch06199 {P : Nat → Prop} (L : Laws P) : AtRow P 487 1152 :=
  splitTwo (r:=487) (h:=1152) (branch06171 L) (branch06198 L)


theorem branch06200 {P : Nat → Prop} (L : Laws P) : AtRow P 1063 41472 :=
  splitThree (r:=1063) (h:=41472) (l08786 L) (l08787 L) (l05586 L)


theorem branch06201 {P : Nat → Prop} (L : Laws P) : AtRow P 14887 41472 :=
  splitThree (r:=14887) (h:=41472) (l08797 L) (l08798 L) (l08799 L)


theorem branch06202 {P : Nat → Prop} (L : Laws P) : AtRow P 28711 41472 :=
  splitThree (r:=28711) (h:=41472) (l08805 L) (l08806 L) (l05594 L)


theorem branch06203 {P : Nat → Prop} (L : Laws P) : AtRow P 1063 13824 :=
  splitThree (r:=1063) (h:=13824) (branch06200 L) (branch06201 L) (branch06202 L)


theorem branch06204 {P : Nat → Prop} (L : Laws P) : AtRow P 5671 41472 :=
  splitThree (r:=5671) (h:=41472) (l05649 L) (l05650 L) (l08843 L)


theorem branch06205 {P : Nat → Prop} (L : Laws P) : AtRow P 19495 41472 :=
  splitThree (r:=19495) (h:=41472) (l05661 L) (l05662 L) (l05663 L)


theorem branch06206 {P : Nat → Prop} (L : Laws P) : AtRow P 33319 41472 :=
  splitThree (r:=33319) (h:=41472) (l08840 L) (l08841 L) (l08842 L)


theorem branch06207 {P : Nat → Prop} (L : Laws P) : AtRow P 5671 13824 :=
  splitThree (r:=5671) (h:=13824) (branch06204 L) (branch06205 L) (branch06206 L)


theorem branch06208 {P : Nat → Prop} (L : Laws P) : AtRow P 10279 41472 :=
  splitThree (r:=10279) (h:=41472) (l08895 L) (l08896 L) (l08897 L)


theorem branch06209 {P : Nat → Prop} (L : Laws P) : AtRow P 24103 41472 :=
  splitThree (r:=24103) (h:=41472) (l08883 L) (l08884 L) (l08885 L)


theorem branch06210 {P : Nat → Prop} (L : Laws P) : AtRow P 37927 41472 :=
  splitThree (r:=37927) (h:=41472) (l05722 L) (l08893 L) (l08894 L)


theorem branch06211 {P : Nat → Prop} (L : Laws P) : AtRow P 10279 13824 :=
  splitThree (r:=10279) (h:=13824) (branch06208 L) (branch06209 L) (branch06210 L)


theorem branch06212 {P : Nat → Prop} (L : Laws P) : AtRow P 1063 4608 :=
  splitThree (r:=1063) (h:=4608) (branch06203 L) (branch06207 L) (branch06211 L)


theorem branch06213 {P : Nat → Prop} (L : Laws P) : AtRow P 3367 41472 :=
  splitThree (r:=3367) (h:=41472) (l08880 L) (l08881 L) (l08882 L)


theorem branch06214 {P : Nat → Prop} (L : Laws P) : AtRow P 17191 41472 :=
  splitThree (r:=17191) (h:=41472) (l08891 L) (l08892 L) (l05721 L)


theorem branch06215 {P : Nat → Prop} (L : Laws P) : AtRow P 31015 41472 :=
  splitThree (r:=31015) (h:=41472) (l08898 L) (l08899 L) (l08900 L)


theorem branch06216 {P : Nat → Prop} (L : Laws P) : AtRow P 3367 13824 :=
  splitThree (r:=3367) (h:=13824) (branch06213 L) (branch06214 L) (branch06215 L)


theorem branch06217 {P : Nat → Prop} (L : Laws P) : AtRow P 7975 41472 :=
  splitThree (r:=7975) (h:=41472) (l08803 L) (l05593 L) (l08804 L)


theorem branch06218 {P : Nat → Prop} (L : Laws P) : AtRow P 21799 41472 :=
  splitThree (r:=21799) (h:=41472) (l08788 L) (l08789 L) (l08790 L)


theorem branch06219 {P : Nat → Prop} (L : Laws P) : AtRow P 35623 41472 :=
  splitThree (r:=35623) (h:=41472) (l08800 L) (l08801 L) (l08802 L)


theorem branch06220 {P : Nat → Prop} (L : Laws P) : AtRow P 7975 13824 :=
  splitThree (r:=7975) (h:=13824) (branch06217 L) (branch06218 L) (branch06219 L)


theorem branch06221 {P : Nat → Prop} (L : Laws P) : AtRow P 12583 41472 :=
  splitThree (r:=12583) (h:=41472) (l08837 L) (l08838 L) (l08839 L)


theorem branch06222 {P : Nat → Prop} (L : Laws P) : AtRow P 26407 41472 :=
  splitThree (r:=26407) (h:=41472) (l08844 L) (l05651 L) (l05652 L)


theorem branch06223 {P : Nat → Prop} (L : Laws P) : AtRow P 40231 124416 :=
  splitTwo (r:=40231) (h:=124416) (l09811 L) (l09812 L)


theorem branch06224 {P : Nat → Prop} (L : Laws P) : AtRow P 40231 41472 :=
  splitThree (r:=40231) (h:=41472) (branch06223 L) (l05664 L) (l08849 L)


theorem branch06225 {P : Nat → Prop} (L : Laws P) : AtRow P 12583 13824 :=
  splitThree (r:=12583) (h:=13824) (branch06221 L) (branch06222 L) (branch06224 L)


theorem branch06226 {P : Nat → Prop} (L : Laws P) : AtRow P 3367 4608 :=
  splitThree (r:=3367) (h:=4608) (branch06216 L) (branch06220 L) (branch06225 L)


theorem branch06227 {P : Nat → Prop} (L : Laws P) : AtRow P 1063 2304 :=
  splitTwo (r:=1063) (h:=2304) (branch06212 L) (branch06226 L)


theorem branch06228 {P : Nat → Prop} (L : Laws P) : AtRow P 2215 41472 :=
  splitThree (r:=2215) (h:=41472) (l08834 L) (l08835 L) (l08836 L)


theorem branch06229 {P : Nat → Prop} (L : Laws P) : AtRow P 16039 41472 :=
  splitThree (r:=16039) (h:=41472) (l08845 L) (l08846 L) (l05653 L)


theorem branch06230 {P : Nat → Prop} (L : Laws P) : AtRow P 29863 41472 :=
  splitThree (r:=29863) (h:=41472) (l08847 L) (l08848 L) (l05660 L)


theorem branch06231 {P : Nat → Prop} (L : Laws P) : AtRow P 2215 13824 :=
  splitThree (r:=2215) (h:=13824) (branch06228 L) (branch06229 L) (branch06230 L)


theorem branch06232 {P : Nat → Prop} (L : Laws P) : AtRow P 6823 41472 :=
  splitThree (r:=6823) (h:=41472) (l05717 L) (l08889 L) (l08890 L)


theorem branch06233 {P : Nat → Prop} (L : Laws P) : AtRow P 20647 41472 :=
  splitThree (r:=20647) (h:=41472) (l01525 L) (l08901 L) (l08902 L)


theorem branch06234 {P : Nat → Prop} (L : Laws P) : AtRow P 34471 41472 :=
  splitThree (r:=34471) (h:=41472) (l08886 L) (l08887 L) (l08888 L)


theorem branch06235 {P : Nat → Prop} (L : Laws P) : AtRow P 6823 13824 :=
  splitThree (r:=6823) (h:=13824) (branch06232 L) (branch06233 L) (branch06234 L)


theorem branch06236 {P : Nat → Prop} (L : Laws P) : AtRow P 11431 41472 :=
  splitThree (r:=11431) (h:=41472) (l08791 L) (l08792 L) (l08793 L)


theorem branch06237 {P : Nat → Prop} (L : Laws P) : AtRow P 25255 41472 :=
  splitThree (r:=25255) (h:=41472) (l08794 L) (l08795 L) (l08796 L)


theorem branch06238 {P : Nat → Prop} (L : Laws P) : AtRow P 39079 41472 :=
  splitThree (r:=39079) (h:=41472) (l08807 L) (l05598 L) (l05599 L)


theorem branch06239 {P : Nat → Prop} (L : Laws P) : AtRow P 11431 13824 :=
  splitThree (r:=11431) (h:=13824) (branch06236 L) (branch06237 L) (branch06238 L)


theorem branch06240 {P : Nat → Prop} (L : Laws P) : AtRow P 2215 4608 :=
  splitThree (r:=2215) (h:=4608) (branch06231 L) (branch06235 L) (branch06239 L)


theorem branch06241 {P : Nat → Prop} (L : Laws P) : AtRow P 4519 41472 :=
  splitThree (r:=4519) (h:=41472) (l05590 L) (l05591 L) (l05592 L)


theorem branch06242 {P : Nat → Prop} (L : Laws P) : AtRow P 18343 41472 :=
  splitThree (r:=18343) (h:=41472) (l05595 L) (l05596 L) (l05597 L)


theorem branch06243 {P : Nat → Prop} (L : Laws P) : AtRow P 32167 41472 :=
  splitThree (r:=32167) (h:=41472) (l05587 L) (l05588 L) (l05589 L)


theorem branch06244 {P : Nat → Prop} (L : Laws P) : AtRow P 4519 13824 :=
  splitThree (r:=4519) (h:=13824) (branch06241 L) (branch06242 L) (branch06243 L)


theorem branch06245 {P : Nat → Prop} (L : Laws P) : AtRow P 9127 41472 :=
  splitThree (r:=9127) (h:=41472) (l05657 L) (l05658 L) (l05659 L)


theorem branch06246 {P : Nat → Prop} (L : Laws P) : AtRow P 22951 41472 :=
  splitThree (r:=22951) (h:=41472) (l05646 L) (l05647 L) (l05648 L)


theorem branch06247 {P : Nat → Prop} (L : Laws P) : AtRow P 36775 41472 :=
  splitThree (r:=36775) (h:=41472) (l05654 L) (l05655 L) (l05656 L)


theorem branch06248 {P : Nat → Prop} (L : Laws P) : AtRow P 9127 13824 :=
  splitThree (r:=9127) (h:=13824) (branch06245 L) (branch06246 L) (branch06247 L)


theorem branch06249 {P : Nat → Prop} (L : Laws P) : AtRow P 13735 41472 :=
  splitThree (r:=13735) (h:=41472) (l05714 L) (l05715 L) (l05716 L)


theorem branch06250 {P : Nat → Prop} (L : Laws P) : AtRow P 27559 41472 :=
  splitThree (r:=27559) (h:=41472) (l05718 L) (l05719 L) (l05720 L)


theorem branch06251 {P : Nat → Prop} (L : Laws P) : AtRow P 41383 41472 :=
  splitThree (r:=41383) (h:=41472) (l05723 L) (l05724 L) (l05725 L)


theorem branch06252 {P : Nat → Prop} (L : Laws P) : AtRow P 13735 13824 :=
  splitThree (r:=13735) (h:=13824) (branch06249 L) (branch06250 L) (branch06251 L)


theorem branch06253 {P : Nat → Prop} (L : Laws P) : AtRow P 4519 4608 :=
  splitThree (r:=4519) (h:=4608) (branch06244 L) (branch06248 L) (branch06252 L)


theorem branch06254 {P : Nat → Prop} (L : Laws P) : AtRow P 2215 2304 :=
  splitTwo (r:=2215) (h:=2304) (branch06240 L) (branch06253 L)


theorem branch06255 {P : Nat → Prop} (L : Laws P) : AtRow P 1063 1152 :=
  splitTwo (r:=1063) (h:=1152) (branch06227 L) (branch06254 L)


theorem branch06256 {P : Nat → Prop} (L : Laws P) : AtRow P 487 576 :=
  splitTwo (r:=487) (h:=576) (branch06199 L) (branch06255 L)


theorem branch06257 {P : Nat → Prop} (L : Laws P) : AtRow P 199 288 :=
  splitTwo (r:=199) (h:=288) (branch06140 L) (branch06256 L)


theorem branch06258 {P : Nat → Prop} (L : Laws P) : AtRow P 55 144 :=
  splitTwo (r:=55) (h:=144) (l00032 L) (branch06257 L)


theorem branch06259 {P : Nat → Prop} (L : Laws P) : AtRow P 6096511 8957952 :=
  splitThree (r:=6096511) (h:=8957952) (l12052 L) (l12053 L) (l12054 L)


theorem branch06260 {P : Nat → Prop} (L : Laws P) : AtRow P 1617535 4478976 :=
  splitTwo (r:=1617535) (h:=4478976) (l11952 L) (branch06259 L)


theorem branch06261 {P : Nat → Prop} (L : Laws P) : AtRow P 124543 1492992 :=
  splitThree (r:=124543) (h:=1492992) (l11786 L) (branch06260 L) (l11787 L)


theorem branch06262 {P : Nat → Prop} (L : Laws P) : AtRow P 124543 746496 :=
  splitTwo (r:=124543) (h:=746496) (branch06261 L) (l11465 L)


theorem branch06263 {P : Nat → Prop} (L : Laws P) : AtRow P 124543 248832 :=
  splitThree (r:=124543) (h:=248832) (branch06262 L) (l10744 L) (l10745 L)


theorem branch06264 {P : Nat → Prop} (L : Laws P) : AtRow P 127 124416 :=
  splitTwo (r:=127) (h:=124416) (l09819 L) (branch06263 L)


theorem branch06265 {P : Nat → Prop} (L : Laws P) : AtRow P 41599 248832 :=
  splitThree (r:=41599) (h:=248832) (l10746 L) (l10747 L) (l11059 L)


theorem branch06266 {P : Nat → Prop} (L : Laws P) : AtRow P 166015 248832 :=
  splitThree (r:=166015) (h:=248832) (l11060 L) (l10748 L) (l10749 L)


theorem branch06267 {P : Nat → Prop} (L : Laws P) : AtRow P 41599 124416 :=
  splitTwo (r:=41599) (h:=124416) (branch06265 L) (branch06266 L)


theorem branch06268 {P : Nat → Prop} (L : Laws P) : AtRow P 127 41472 :=
  splitThree (r:=127) (h:=41472) (branch06264 L) (branch06267 L) (l08903 L)


theorem branch06269 {P : Nat → Prop} (L : Laws P) : AtRow P 13951 41472 :=
  splitThree (r:=13951) (h:=41472) (l08912 L) (l05728 L) (l08913 L)


theorem branch06270 {P : Nat → Prop} (L : Laws P) : AtRow P 27775 41472 :=
  splitThree (r:=27775) (h:=41472) (l05729 L) (l08914 L) (l05730 L)


theorem branch06271 {P : Nat → Prop} (L : Laws P) : AtRow P 127 13824 :=
  splitThree (r:=127) (h:=13824) (branch06268 L) (branch06269 L) (branch06270 L)


theorem branch06272 {P : Nat → Prop} (L : Laws P) : AtRow P 7039 13824 :=
  splitThree (r:=7039) (h:=13824) (l01175 L) (l01173 L) (l01174 L)


theorem branch06273 {P : Nat → Prop} (L : Laws P) : AtRow P 127 6912 :=
  splitTwo (r:=127) (h:=6912) (branch06271 L) (branch06272 L)


theorem branch06274 {P : Nat → Prop} (L : Laws P) : AtRow P 3583 41472 :=
  splitThree (r:=3583) (h:=41472) (l08908 L) (l08909 L) (l05726 L)


theorem branch06275 {P : Nat → Prop} (L : Laws P) : AtRow P 17407 41472 :=
  splitThree (r:=17407) (h:=41472) (l05731 L) (l05732 L) (l08915 L)


theorem branch06276 {P : Nat → Prop} (L : Laws P) : AtRow P 72703 248832 :=
  splitThree (r:=72703) (h:=248832) (l10750 L) (l10751 L) (l10752 L)


theorem branch06277 {P : Nat → Prop} (L : Laws P) : AtRow P 197119 248832 :=
  splitThree (r:=197119) (h:=248832) (l10753 L) (l10754 L) (l10755 L)


theorem branch06278 {P : Nat → Prop} (L : Laws P) : AtRow P 72703 124416 :=
  splitTwo (r:=72703) (h:=124416) (branch06276 L) (branch06277 L)


theorem branch06279 {P : Nat → Prop} (L : Laws P) : AtRow P 31231 41472 :=
  splitThree (r:=31231) (h:=41472) (l08906 L) (branch06278 L) (l08907 L)


theorem branch06280 {P : Nat → Prop} (L : Laws P) : AtRow P 3583 13824 :=
  splitThree (r:=3583) (h:=13824) (branch06274 L) (branch06275 L) (branch06279 L)


theorem branch06281 {P : Nat → Prop} (L : Laws P) : AtRow P 10495 124416 :=
  splitTwo (r:=10495) (h:=124416) (l09820 L) (l09821 L)


theorem branch06282 {P : Nat → Prop} (L : Laws P) : AtRow P 10495 41472 :=
  splitThree (r:=10495) (h:=41472) (branch06281 L) (l08904 L) (l08905 L)


theorem branch06283 {P : Nat → Prop} (L : Laws P) : AtRow P 24319 41472 :=
  splitThree (r:=24319) (h:=41472) (l05727 L) (l08910 L) (l08911 L)


theorem branch06284 {P : Nat → Prop} (L : Laws P) : AtRow P 38143 41472 :=
  splitThree (r:=38143) (h:=41472) (l08916 L) (l05733 L) (l05734 L)


theorem branch06285 {P : Nat → Prop} (L : Laws P) : AtRow P 10495 13824 :=
  splitThree (r:=10495) (h:=13824) (branch06282 L) (branch06283 L) (branch06284 L)


theorem branch06286 {P : Nat → Prop} (L : Laws P) : AtRow P 3583 6912 :=
  splitTwo (r:=3583) (h:=6912) (branch06280 L) (branch06285 L)


theorem branch06287 {P : Nat → Prop} (L : Laws P) : AtRow P 127 3456 :=
  splitTwo (r:=127) (h:=3456) (branch06273 L) (branch06286 L)


theorem branch06288 {P : Nat → Prop} (L : Laws P) : AtRow P 1279 41472 :=
  splitThree (r:=1279) (h:=41472) (l08965 L) (l08966 L) (l08967 L)


theorem branch06289 {P : Nat → Prop} (L : Laws P) : AtRow P 15103 41472 :=
  splitThree (r:=15103) (h:=41472) (l08976 L) (l08977 L) (l08978 L)


theorem branch06290 {P : Nat → Prop} (L : Laws P) : AtRow P 28927 124416 :=
  splitTwo (r:=28927) (h:=124416) (l09831 L) (l09832 L)


theorem branch06291 {P : Nat → Prop} (L : Laws P) : AtRow P 28927 41472 :=
  splitThree (r:=28927) (h:=41472) (branch06290 L) (l05775 L) (l08982 L)


theorem branch06292 {P : Nat → Prop} (L : Laws P) : AtRow P 1279 13824 :=
  splitThree (r:=1279) (h:=13824) (branch06288 L) (branch06289 L) (branch06291 L)


theorem branch06293 {P : Nat → Prop} (L : Laws P) : AtRow P 8191 41472 :=
  splitThree (r:=8191) (h:=41472) (l05773 L) (l08981 L) (l05774 L)


theorem branch06294 {P : Nat → Prop} (L : Laws P) : AtRow P 22015 41472 :=
  splitThree (r:=22015) (h:=41472) (l05771 L) (l08968 L) (l08969 L)


theorem branch06295 {P : Nat → Prop} (L : Laws P) : AtRow P 35839 41472 :=
  splitThree (r:=35839) (h:=41472) (l08979 L) (l05772 L) (l08980 L)


theorem branch06296 {P : Nat → Prop} (L : Laws P) : AtRow P 8191 13824 :=
  splitThree (r:=8191) (h:=13824) (branch06293 L) (branch06294 L) (branch06295 L)


theorem branch06297 {P : Nat → Prop} (L : Laws P) : AtRow P 1279 6912 :=
  splitTwo (r:=1279) (h:=6912) (branch06292 L) (branch06296 L)


theorem branch06298 {P : Nat → Prop} (L : Laws P) : AtRow P 4735 41472 :=
  splitThree (r:=4735) (h:=41472) (l08973 L) (l08974 L) (l08975 L)


theorem branch06299 {P : Nat → Prop} (L : Laws P) : AtRow P 18559 41472 :=
  splitThree (r:=18559) (h:=41472) (l08983 L) (l08984 L) (l05776 L)


theorem branch06300 {P : Nat → Prop} (L : Laws P) : AtRow P 32383 41472 :=
  splitThree (r:=32383) (h:=41472) (l08970 L) (l08971 L) (l08972 L)


theorem branch06301 {P : Nat → Prop} (L : Laws P) : AtRow P 4735 13824 :=
  splitThree (r:=4735) (h:=13824) (branch06298 L) (branch06299 L) (branch06300 L)


theorem branch06302 {P : Nat → Prop} (L : Laws P) : AtRow P 11647 13824 :=
  splitThree (r:=11647) (h:=13824) (l01176 L) (l01177 L) (l01178 L)


theorem branch06303 {P : Nat → Prop} (L : Laws P) : AtRow P 4735 6912 :=
  splitTwo (r:=4735) (h:=6912) (branch06301 L) (branch06302 L)


theorem branch06304 {P : Nat → Prop} (L : Laws P) : AtRow P 1279 3456 :=
  splitTwo (r:=1279) (h:=3456) (branch06297 L) (branch06303 L)


theorem branch06305 {P : Nat → Prop} (L : Laws P) : AtRow P 23167 41472 :=
  splitThree (r:=23167) (h:=41472) (l05783 L) (l09008 L) (l09009 L)


theorem branch06306 {P : Nat → Prop} (L : Laws P) : AtRow P 2431 20736 :=
  splitTwo (r:=2431) (h:=20736) (l01179 L) (branch06305 L)


theorem branch06307 {P : Nat → Prop} (L : Laws P) : AtRow P 12799 41472 :=
  splitThree (r:=12799) (h:=41472) (l09010 L) (l09011 L) (l09012 L)


theorem branch06308 {P : Nat → Prop} (L : Laws P) : AtRow P 33535 41472 :=
  splitThree (r:=33535) (h:=41472) (l09013 L) (l09014 L) (l09015 L)


theorem branch06309 {P : Nat → Prop} (L : Laws P) : AtRow P 12799 20736 :=
  splitTwo (r:=12799) (h:=20736) (branch06307 L) (branch06308 L)


theorem branch06310 {P : Nat → Prop} (L : Laws P) : AtRow P 2431 10368 :=
  splitTwo (r:=2431) (h:=10368) (branch06306 L) (branch06309 L)


theorem branch06311 {P : Nat → Prop} (L : Laws P) : AtRow P 9343 41472 :=
  splitThree (r:=9343) (h:=41472) (l05784 L) (l09016 L) (l09017 L)


theorem branch06312 {P : Nat → Prop} (L : Laws P) : AtRow P 9343 20736 :=
  splitTwo (r:=9343) (h:=20736) (branch06311 L) (l01180 L)


theorem branch06313 {P : Nat → Prop} (L : Laws P) : AtRow P 19711 41472 :=
  splitThree (r:=19711) (h:=41472) (l09018 L) (l09019 L) (l09020 L)


theorem branch06314 {P : Nat → Prop} (L : Laws P) : AtRow P 40447 41472 :=
  splitThree (r:=40447) (h:=41472) (l09021 L) (l09022 L) (l09023 L)


theorem branch06315 {P : Nat → Prop} (L : Laws P) : AtRow P 19711 20736 :=
  splitTwo (r:=19711) (h:=20736) (branch06313 L) (branch06314 L)


theorem branch06316 {P : Nat → Prop} (L : Laws P) : AtRow P 9343 10368 :=
  splitTwo (r:=9343) (h:=10368) (branch06312 L) (branch06315 L)


theorem branch06317 {P : Nat → Prop} (L : Laws P) : AtRow P 2431 3456 :=
  splitThree (r:=2431) (h:=3456) (branch06310 L) (l00294 L) (branch06316 L)


theorem branch06318 {P : Nat → Prop} (L : Laws P) : AtRow P 127 1152 :=
  splitThree (r:=127) (h:=1152) (branch06287 L) (branch06304 L) (branch06317 L)


theorem branch06319 {P : Nat → Prop} (L : Laws P) : AtRow P 97471 248832 :=
  splitThree (r:=97471) (h:=248832) (l10759 L) (l11064 L) (l11065 L)


theorem branch06320 {P : Nat → Prop} (L : Laws P) : AtRow P 221887 248832 :=
  splitThree (r:=221887) (h:=248832) (l11066 L) (l10760 L) (l11067 L)


theorem branch06321 {P : Nat → Prop} (L : Laws P) : AtRow P 97471 124416 :=
  splitTwo (r:=97471) (h:=124416) (branch06319 L) (branch06320 L)


theorem branch06322 {P : Nat → Prop} (L : Laws P) : AtRow P 14527 41472 :=
  splitThree (r:=14527) (h:=41472) (l09001 L) (l05779 L) (branch06321 L)


theorem branch06323 {P : Nat → Prop} (L : Laws P) : AtRow P 35263 41472 :=
  splitThree (r:=35263) (h:=41472) (l09002 L) (l09003 L) (l05780 L)


theorem branch06324 {P : Nat → Prop} (L : Laws P) : AtRow P 14527 20736 :=
  splitTwo (r:=14527) (h:=20736) (branch06322 L) (branch06323 L)


theorem branch06325 {P : Nat → Prop} (L : Laws P) : AtRow P 4159 10368 :=
  splitTwo (r:=4159) (h:=10368) (l00656 L) (branch06324 L)


theorem branch06326 {P : Nat → Prop} (L : Laws P) : AtRow P 7615 41472 :=
  splitThree (r:=7615) (h:=41472) (l05781 L) (l09004 L) (l09005 L)


theorem branch06327 {P : Nat → Prop} (L : Laws P) : AtRow P 28351 41472 :=
  splitThree (r:=28351) (h:=41472) (l09006 L) (l09007 L) (l05782 L)


theorem branch06328 {P : Nat → Prop} (L : Laws P) : AtRow P 7615 20736 :=
  splitTwo (r:=7615) (h:=20736) (branch06326 L) (branch06327 L)


theorem branch06329 {P : Nat → Prop} (L : Laws P) : AtRow P 7615 10368 :=
  splitTwo (r:=7615) (h:=10368) (branch06328 L) (l00657 L)


theorem branch06330 {P : Nat → Prop} (L : Laws P) : AtRow P 703 3456 :=
  splitThree (r:=703) (h:=3456) (l00293 L) (branch06325 L) (branch06329 L)


theorem branch06331 {P : Nat → Prop} (L : Laws P) : AtRow P 1855 6912 :=
  splitThree (r:=1855) (h:=6912) (l00650 L) (l00652 L) (l00651 L)


theorem branch06332 {P : Nat → Prop} (L : Laws P) : AtRow P 5311 41472 :=
  splitThree (r:=5311) (h:=41472) (l08920 L) (l08921 L) (l08922 L)


theorem branch06333 {P : Nat → Prop} (L : Laws P) : AtRow P 60607 248832 :=
  splitThree (r:=60607) (h:=248832) (l10756 L) (l11061 L) (l11062 L)


theorem branch06334 {P : Nat → Prop} (L : Laws P) : AtRow P 60607 124416 :=
  splitTwo (r:=60607) (h:=124416) (branch06333 L) (l09822 L)


theorem branch06335 {P : Nat → Prop} (L : Laws P) : AtRow P 19135 41472 :=
  splitThree (r:=19135) (h:=41472) (l08925 L) (branch06334 L) (l05739 L)


theorem branch06336 {P : Nat → Prop} (L : Laws P) : AtRow P 32959 41472 :=
  splitThree (r:=32959) (h:=41472) (l05737 L) (l08918 L) (l08919 L)


theorem branch06337 {P : Nat → Prop} (L : Laws P) : AtRow P 5311 13824 :=
  splitThree (r:=5311) (h:=13824) (branch06332 L) (branch06335 L) (branch06336 L)


theorem branch06338 {P : Nat → Prop} (L : Laws P) : AtRow P 12223 41472 :=
  splitThree (r:=12223) (h:=41472) (l05735 L) (l08917 L) (l05736 L)


theorem branch06339 {P : Nat → Prop} (L : Laws P) : AtRow P 26047 41472 :=
  splitThree (r:=26047) (h:=41472) (l08923 L) (l05738 L) (l08924 L)


theorem branch06340 {P : Nat → Prop} (L : Laws P) : AtRow P 39871 41472 :=
  splitThree (r:=39871) (h:=41472) (l05740 L) (l08926 L) (l08927 L)


theorem branch06341 {P : Nat → Prop} (L : Laws P) : AtRow P 12223 13824 :=
  splitThree (r:=12223) (h:=13824) (branch06338 L) (branch06339 L) (branch06340 L)


theorem branch06342 {P : Nat → Prop} (L : Laws P) : AtRow P 5311 6912 :=
  splitTwo (r:=5311) (h:=6912) (branch06337 L) (branch06341 L)


theorem branch06343 {P : Nat → Prop} (L : Laws P) : AtRow P 1855 3456 :=
  splitTwo (r:=1855) (h:=3456) (branch06331 L) (branch06342 L)


theorem branch06344 {P : Nat → Prop} (L : Laws P) : AtRow P 3007 41472 :=
  splitThree (r:=3007) (h:=41472) (l08985 L) (l08986 L) (l05777 L)


theorem branch06345 {P : Nat → Prop} (L : Laws P) : AtRow P 16831 41472 :=
  splitThree (r:=16831) (h:=41472) (l08989 L) (l08990 L) (l08991 L)


theorem branch06346 {P : Nat → Prop} (L : Laws P) : AtRow P 30655 41472 :=
  splitThree (r:=30655) (h:=41472) (l08998 L) (l08999 L) (l09000 L)


theorem branch06347 {P : Nat → Prop} (L : Laws P) : AtRow P 3007 13824 :=
  splitThree (r:=3007) (h:=13824) (branch06344 L) (branch06345 L) (branch06346 L)


theorem branch06348 {P : Nat → Prop} (L : Laws P) : AtRow P 9919 41472 :=
  splitThree (r:=9919) (h:=41472) (l08995 L) (l08996 L) (l08997 L)


theorem branch06349 {P : Nat → Prop} (L : Laws P) : AtRow P 23743 41472 :=
  splitThree (r:=23743) (h:=41472) (l05778 L) (l08987 L) (l08988 L)


theorem branch06350 {P : Nat → Prop} (L : Laws P) : AtRow P 37567 41472 :=
  splitThree (r:=37567) (h:=41472) (l08992 L) (l08993 L) (l08994 L)


theorem branch06351 {P : Nat → Prop} (L : Laws P) : AtRow P 9919 13824 :=
  splitThree (r:=9919) (h:=13824) (branch06348 L) (branch06349 L) (branch06350 L)


theorem branch06352 {P : Nat → Prop} (L : Laws P) : AtRow P 3007 6912 :=
  splitTwo (r:=3007) (h:=6912) (branch06347 L) (branch06351 L)


theorem branch06353 {P : Nat → Prop} (L : Laws P) : AtRow P 6463 6912 :=
  splitThree (r:=6463) (h:=6912) (l00654 L) (l00653 L) (l00655 L)


theorem branch06354 {P : Nat → Prop} (L : Laws P) : AtRow P 3007 3456 :=
  splitTwo (r:=3007) (h:=3456) (branch06352 L) (branch06353 L)


theorem branch06355 {P : Nat → Prop} (L : Laws P) : AtRow P 703 1152 :=
  splitThree (r:=703) (h:=1152) (branch06330 L) (branch06343 L) (branch06354 L)


theorem branch06356 {P : Nat → Prop} (L : Laws P) : AtRow P 127 576 :=
  splitTwo (r:=127) (h:=576) (branch06318 L) (branch06355 L)


theorem branch06357 {P : Nat → Prop} (L : Laws P) : AtRow P 415 41472 :=
  splitThree (r:=415) (h:=41472) (l05756 L) (l05757 L) (l05758 L)


theorem branch06358 {P : Nat → Prop} (L : Laws P) : AtRow P 14239 41472 :=
  splitThree (r:=14239) (h:=41472) (l05762 L) (l05763 L) (l05764 L)


theorem branch06359 {P : Nat → Prop} (L : Laws P) : AtRow P 28063 41472 :=
  splitThree (r:=28063) (h:=41472) (l05765 L) (l05766 L) (l05767 L)


theorem branch06360 {P : Nat → Prop} (L : Laws P) : AtRow P 415 13824 :=
  splitThree (r:=415) (h:=13824) (branch06357 L) (branch06358 L) (branch06359 L)


theorem branch06361 {P : Nat → Prop} (L : Laws P) : AtRow P 7327 41472 :=
  splitThree (r:=7327) (h:=41472) (l08960 L) (l08961 L) (l08962 L)


theorem branch06362 {P : Nat → Prop} (L : Laws P) : AtRow P 21151 41472 :=
  splitThree (r:=21151) (h:=41472) (l05759 L) (l05760 L) (l05761 L)


theorem branch06363 {P : Nat → Prop} (L : Laws P) : AtRow P 34975 41472 :=
  splitThree (r:=34975) (h:=41472) (l08957 L) (l08958 L) (l08959 L)


theorem branch06364 {P : Nat → Prop} (L : Laws P) : AtRow P 7327 13824 :=
  splitThree (r:=7327) (h:=13824) (branch06361 L) (branch06362 L) (branch06363 L)


theorem branch06365 {P : Nat → Prop} (L : Laws P) : AtRow P 415 6912 :=
  splitTwo (r:=415) (h:=6912) (branch06360 L) (branch06364 L)


theorem branch06366 {P : Nat → Prop} (L : Laws P) : AtRow P 2719 41472 :=
  splitThree (r:=2719) (h:=41472) (l08928 L) (l08929 L) (l08930 L)


theorem branch06367 {P : Nat → Prop} (L : Laws P) : AtRow P 16543 41472 :=
  splitThree (r:=16543) (h:=41472) (l05747 L) (l08936 L) (l08937 L)


theorem branch06368 {P : Nat → Prop} (L : Laws P) : AtRow P 30367 41472 :=
  splitThree (r:=30367) (h:=41472) (l08938 L) (l05754 L) (l08939 L)


theorem branch06369 {P : Nat → Prop} (L : Laws P) : AtRow P 2719 13824 :=
  splitThree (r:=2719) (h:=13824) (branch06366 L) (branch06367 L) (branch06368 L)


theorem branch06370 {P : Nat → Prop} (L : Laws P) : AtRow P 9631 41472 :=
  splitThree (r:=9631) (h:=41472) (l05751 L) (l05752 L) (l05753 L)


theorem branch06371 {P : Nat → Prop} (L : Laws P) : AtRow P 23455 41472 :=
  splitThree (r:=23455) (h:=41472) (l05741 L) (l05742 L) (l05743 L)


theorem branch06372 {P : Nat → Prop} (L : Laws P) : AtRow P 37279 41472 :=
  splitThree (r:=37279) (h:=41472) (l05748 L) (l05749 L) (l05750 L)


theorem branch06373 {P : Nat → Prop} (L : Laws P) : AtRow P 9631 13824 :=
  splitThree (r:=9631) (h:=13824) (branch06370 L) (branch06371 L) (branch06372 L)


theorem branch06374 {P : Nat → Prop} (L : Laws P) : AtRow P 2719 6912 :=
  splitTwo (r:=2719) (h:=6912) (branch06369 L) (branch06373 L)


theorem branch06375 {P : Nat → Prop} (L : Laws P) : AtRow P 5023 41472 :=
  splitThree (r:=5023) (h:=41472) (l05791 L) (l05792 L) (l05793 L)


theorem branch06376 {P : Nat → Prop} (L : Laws P) : AtRow P 25759 41472 :=
  splitThree (r:=25759) (h:=41472) (l09030 L) (l09031 L) (l09032 L)


theorem branch06377 {P : Nat → Prop} (L : Laws P) : AtRow P 5023 20736 :=
  splitTwo (r:=5023) (h:=20736) (branch06375 L) (branch06376 L)


theorem branch06378 {P : Nat → Prop} (L : Laws P) : AtRow P 11935 41472 :=
  splitThree (r:=11935) (h:=41472) (l09028 L) (l09029 L) (l05787 L)


theorem branch06379 {P : Nat → Prop} (L : Laws P) : AtRow P 32671 41472 :=
  splitThree (r:=32671) (h:=41472) (l05788 L) (l05789 L) (l05790 L)


theorem branch06380 {P : Nat → Prop} (L : Laws P) : AtRow P 11935 20736 :=
  splitTwo (r:=11935) (h:=20736) (branch06378 L) (branch06379 L)


theorem branch06381 {P : Nat → Prop} (L : Laws P) : AtRow P 5023 6912 :=
  splitThree (r:=5023) (h:=6912) (branch06377 L) (branch06380 L) (l00658 L)


theorem branch06382 {P : Nat → Prop} (L : Laws P) : AtRow P 415 2304 :=
  splitThree (r:=415) (h:=2304) (branch06365 L) (branch06374 L) (branch06381 L)


theorem branch06383 {P : Nat → Prop} (L : Laws P) : AtRow P 1567 41472 :=
  splitThree (r:=1567) (h:=41472) (l05785 L) (l09024 L) (l09025 L)


theorem branch06384 {P : Nat → Prop} (L : Laws P) : AtRow P 15391 41472 :=
  splitThree (r:=15391) (h:=41472) (l09033 L) (l09034 L) (l05794 L)


theorem branch06385 {P : Nat → Prop} (L : Laws P) : AtRow P 29215 41472 :=
  splitThree (r:=29215) (h:=41472) (l05798 L) (l09038 L) (l05799 L)


theorem branch06386 {P : Nat → Prop} (L : Laws P) : AtRow P 1567 13824 :=
  splitThree (r:=1567) (h:=13824) (branch06383 L) (branch06384 L) (branch06385 L)


theorem branch06387 {P : Nat → Prop} (L : Laws P) : AtRow P 89119 124416 :=
  splitTwo (r:=89119) (h:=124416) (l09825 L) (l09826 L)


theorem branch06388 {P : Nat → Prop} (L : Laws P) : AtRow P 6175 41472 :=
  splitThree (r:=6175) (h:=41472) (l05744 L) (l05745 L) (branch06387 L)


theorem branch06389 {P : Nat → Prop} (L : Laws P) : AtRow P 19999 41472 :=
  splitThree (r:=19999) (h:=41472) (l08940 L) (l08941 L) (l08942 L)


theorem branch06390 {P : Nat → Prop} (L : Laws P) : AtRow P 33823 41472 :=
  splitThree (r:=33823) (h:=41472) (l08933 L) (l08934 L) (l08935 L)


theorem branch06391 {P : Nat → Prop} (L : Laws P) : AtRow P 6175 13824 :=
  splitThree (r:=6175) (h:=13824) (branch06388 L) (branch06389 L) (branch06390 L)


theorem branch06392 {P : Nat → Prop} (L : Laws P) : AtRow P 10783 41472 :=
  splitThree (r:=10783) (h:=41472) (l08945 L) (l08946 L) (l08947 L)


theorem branch06393 {P : Nat → Prop} (L : Laws P) : AtRow P 24607 41472 :=
  splitThree (r:=24607) (h:=41472) (l08954 L) (l08955 L) (l08956 L)


theorem branch06394 {P : Nat → Prop} (L : Laws P) : AtRow P 38431 124416 :=
  splitTwo (r:=38431) (h:=124416) (l09829 L) (l09830 L)


theorem branch06395 {P : Nat → Prop} (L : Laws P) : AtRow P 38431 41472 :=
  splitThree (r:=38431) (h:=41472) (branch06394 L) (l08963 L) (l08964 L)


theorem branch06396 {P : Nat → Prop} (L : Laws P) : AtRow P 10783 13824 :=
  splitThree (r:=10783) (h:=13824) (branch06392 L) (branch06393 L) (branch06395 L)


theorem branch06397 {P : Nat → Prop} (L : Laws P) : AtRow P 1567 4608 :=
  splitThree (r:=1567) (h:=4608) (branch06386 L) (branch06391 L) (branch06396 L)


theorem branch06398 {P : Nat → Prop} (L : Laws P) : AtRow P 3871 41472 :=
  splitThree (r:=3871) (h:=41472) (l08951 L) (l08952 L) (l08953 L)


theorem branch06399 {P : Nat → Prop} (L : Laws P) : AtRow P 17695 41472 :=
  splitThree (r:=17695) (h:=41472) (l05768 L) (l05769 L) (l05770 L)


theorem branch06400 {P : Nat → Prop} (L : Laws P) : AtRow P 31519 41472 :=
  splitThree (r:=31519) (h:=41472) (l08948 L) (l08949 L) (l08950 L)


theorem branch06401 {P : Nat → Prop} (L : Laws P) : AtRow P 3871 13824 :=
  splitThree (r:=3871) (h:=13824) (branch06398 L) (branch06399 L) (branch06400 L)


theorem branch06402 {P : Nat → Prop} (L : Laws P) : AtRow P 8479 41472 :=
  splitThree (r:=8479) (h:=41472) (l05795 L) (l05796 L) (l05797 L)


theorem branch06403 {P : Nat → Prop} (L : Laws P) : AtRow P 22303 41472 :=
  splitThree (r:=22303) (h:=41472) (l09026 L) (l05786 L) (l09027 L)


theorem branch06404 {P : Nat → Prop} (L : Laws P) : AtRow P 36127 41472 :=
  splitThree (r:=36127) (h:=41472) (l09035 L) (l09036 L) (l09037 L)


theorem branch06405 {P : Nat → Prop} (L : Laws P) : AtRow P 8479 13824 :=
  splitThree (r:=8479) (h:=13824) (branch06402 L) (branch06403 L) (branch06404 L)


theorem branch06406 {P : Nat → Prop} (L : Laws P) : AtRow P 54559 124416 :=
  splitTwo (r:=54559) (h:=124416) (l09823 L) (l09824 L)


theorem branch06407 {P : Nat → Prop} (L : Laws P) : AtRow P 13087 41472 :=
  splitThree (r:=13087) (h:=41472) (l08931 L) (branch06406 L) (l08932 L)


theorem branch06408 {P : Nat → Prop} (L : Laws P) : AtRow P 648991 746496 :=
  splitTwo (r:=648991) (h:=746496) (l11466 L) (l11467 L)


theorem branch06409 {P : Nat → Prop} (L : Laws P) : AtRow P 151327 248832 :=
  splitThree (r:=151327) (h:=248832) (l10757 L) (l10758 L) (branch06408 L)


theorem branch06410 {P : Nat → Prop} (L : Laws P) : AtRow P 26911 124416 :=
  splitTwo (r:=26911) (h:=124416) (l09827 L) (branch06409 L)


theorem branch06411 {P : Nat → Prop} (L : Laws P) : AtRow P 317215 746496 :=
  splitTwo (r:=317215) (h:=746496) (l11468 L) (l11469 L)


theorem branch06412 {P : Nat → Prop} (L : Laws P) : AtRow P 566047 746496 :=
  splitTwo (r:=566047) (h:=746496) (l11470 L) (l11471 L)


theorem branch06413 {P : Nat → Prop} (L : Laws P) : AtRow P 68383 248832 :=
  splitThree (r:=68383) (h:=248832) (l11063 L) (branch06411 L) (branch06412 L)


theorem branch06414 {P : Nat → Prop} (L : Laws P) : AtRow P 68383 124416 :=
  splitTwo (r:=68383) (h:=124416) (branch06413 L) (l09828 L)


theorem branch06415 {P : Nat → Prop} (L : Laws P) : AtRow P 26911 41472 :=
  splitThree (r:=26911) (h:=41472) (branch06410 L) (branch06414 L) (l05746 L)


theorem branch06416 {P : Nat → Prop} (L : Laws P) : AtRow P 40735 41472 :=
  splitThree (r:=40735) (h:=41472) (l08943 L) (l08944 L) (l05755 L)


theorem branch06417 {P : Nat → Prop} (L : Laws P) : AtRow P 13087 13824 :=
  splitThree (r:=13087) (h:=13824) (branch06407 L) (branch06415 L) (branch06416 L)


theorem branch06418 {P : Nat → Prop} (L : Laws P) : AtRow P 3871 4608 :=
  splitThree (r:=3871) (h:=4608) (branch06401 L) (branch06405 L) (branch06417 L)


theorem branch06419 {P : Nat → Prop} (L : Laws P) : AtRow P 1567 2304 :=
  splitTwo (r:=1567) (h:=2304) (branch06397 L) (branch06418 L)


theorem branch06420 {P : Nat → Prop} (L : Laws P) : AtRow P 415 1152 :=
  splitTwo (r:=415) (h:=1152) (branch06382 L) (branch06419 L)


theorem branch06421 {P : Nat → Prop} (L : Laws P) : AtRow P 991 1152 :=
  splitThree (r:=991) (h:=1152) (l00189 L) (l00190 L) (l00191 L)


theorem branch06422 {P : Nat → Prop} (L : Laws P) : AtRow P 415 576 :=
  splitTwo (r:=415) (h:=576) (branch06420 L) (branch06421 L)


theorem branch06423 {P : Nat → Prop} (L : Laws P) : AtRow P 127 288 :=
  splitTwo (r:=127) (h:=288) (branch06356 L) (branch06422 L)


theorem branch06424 {P : Nat → Prop} (L : Laws P) : AtRow P 271 576 :=
  splitThree (r:=271) (h:=576) (l00112 L) (l00114 L) (l00113 L)


theorem branch06425 {P : Nat → Prop} (L : Laws P) : AtRow P 559 41472 :=
  splitThree (r:=559) (h:=41472) (l09057 L) (l09058 L) (l05838 L)


theorem branch06426 {P : Nat → Prop} (L : Laws P) : AtRow P 14383 41472 :=
  splitThree (r:=14383) (h:=41472) (l09071 L) (l09072 L) (l09073 L)


theorem branch06427 {P : Nat → Prop} (L : Laws P) : AtRow P 69679 248832 :=
  splitThree (r:=69679) (h:=248832) (l10761 L) (l10762 L) (l10763 L)


theorem branch06428 {P : Nat → Prop} (L : Laws P) : AtRow P 69679 124416 :=
  splitTwo (r:=69679) (h:=124416) (branch06427 L) (l09833 L)


theorem branch06429 {P : Nat → Prop} (L : Laws P) : AtRow P 28207 41472 :=
  splitThree (r:=28207) (h:=41472) (l05844 L) (branch06428 L) (l09078 L)


theorem branch06430 {P : Nat → Prop} (L : Laws P) : AtRow P 559 13824 :=
  splitThree (r:=559) (h:=13824) (branch06425 L) (branch06426 L) (branch06429 L)


theorem branch06431 {P : Nat → Prop} (L : Laws P) : AtRow P 7471 41472 :=
  splitThree (r:=7471) (h:=41472) (l05842 L) (l09077 L) (l05843 L)


theorem branch06432 {P : Nat → Prop} (L : Laws P) : AtRow P 21295 41472 :=
  splitThree (r:=21295) (h:=41472) (l05839 L) (l09059 L) (l09060 L)


theorem branch06433 {P : Nat → Prop} (L : Laws P) : AtRow P 35119 41472 :=
  splitThree (r:=35119) (h:=41472) (l09074 L) (l09075 L) (l09076 L)


theorem branch06434 {P : Nat → Prop} (L : Laws P) : AtRow P 7471 13824 :=
  splitThree (r:=7471) (h:=13824) (branch06431 L) (branch06432 L) (branch06433 L)


theorem branch06435 {P : Nat → Prop} (L : Laws P) : AtRow P 559 6912 :=
  splitTwo (r:=559) (h:=6912) (branch06430 L) (branch06434 L)


theorem branch06436 {P : Nat → Prop} (L : Laws P) : AtRow P 4015 41472 :=
  splitThree (r:=4015) (h:=41472) (l09065 L) (l09066 L) (l09067 L)


theorem branch06437 {P : Nat → Prop} (L : Laws P) : AtRow P 17839 248832 :=
  splitThree (r:=17839) (h:=248832) (l10764 L) (l10765 L) (l10766 L)


theorem branch06438 {P : Nat → Prop} (L : Laws P) : AtRow P 142255 746496 :=
  splitTwo (r:=142255) (h:=746496) (l11472 L) (l11473 L)


theorem branch06439 {P : Nat → Prop} (L : Laws P) : AtRow P 142255 248832 :=
  splitThree (r:=142255) (h:=248832) (branch06438 L) (l10767 L) (l10768 L)


theorem branch06440 {P : Nat → Prop} (L : Laws P) : AtRow P 17839 124416 :=
  splitTwo (r:=17839) (h:=124416) (branch06437 L) (branch06439 L)


theorem branch06441 {P : Nat → Prop} (L : Laws P) : AtRow P 17839 41472 :=
  splitThree (r:=17839) (h:=41472) (branch06440 L) (l05845 L) (l05846 L)


theorem branch06442 {P : Nat → Prop} (L : Laws P) : AtRow P 31663 41472 :=
  splitThree (r:=31663) (h:=41472) (l09063 L) (l09064 L) (l05841 L)


theorem branch06443 {P : Nat → Prop} (L : Laws P) : AtRow P 4015 13824 :=
  splitThree (r:=4015) (h:=13824) (branch06436 L) (branch06441 L) (branch06442 L)


theorem branch06444 {P : Nat → Prop} (L : Laws P) : AtRow P 10927 41472 :=
  splitThree (r:=10927) (h:=41472) (l09061 L) (l05840 L) (l09062 L)


theorem branch06445 {P : Nat → Prop} (L : Laws P) : AtRow P 24751 41472 :=
  splitThree (r:=24751) (h:=41472) (l09068 L) (l09069 L) (l09070 L)


theorem branch06446 {P : Nat → Prop} (L : Laws P) : AtRow P 38575 41472 :=
  splitThree (r:=38575) (h:=41472) (l05847 L) (l09079 L) (l05848 L)


theorem branch06447 {P : Nat → Prop} (L : Laws P) : AtRow P 10927 13824 :=
  splitThree (r:=10927) (h:=13824) (branch06444 L) (branch06445 L) (branch06446 L)


theorem branch06448 {P : Nat → Prop} (L : Laws P) : AtRow P 4015 6912 :=
  splitTwo (r:=4015) (h:=6912) (branch06443 L) (branch06447 L)


theorem branch06449 {P : Nat → Prop} (L : Laws P) : AtRow P 559 3456 :=
  splitTwo (r:=559) (h:=3456) (branch06435 L) (branch06448 L)


theorem branch06450 {P : Nat → Prop} (L : Laws P) : AtRow P 1711 41472 :=
  splitThree (r:=1711) (h:=41472) (l09087 L) (l09088 L) (l09089 L)


theorem branch06451 {P : Nat → Prop} (L : Laws P) : AtRow P 15535 41472 :=
  splitThree (r:=15535) (h:=41472) (l09102 L) (l05878 L) (l09103 L)


theorem branch06452 {P : Nat → Prop} (L : Laws P) : AtRow P 29359 41472 :=
  splitThree (r:=29359) (h:=41472) (l09108 L) (l09109 L) (l05880 L)


theorem branch06453 {P : Nat → Prop} (L : Laws P) : AtRow P 1711 13824 :=
  splitThree (r:=1711) (h:=13824) (branch06450 L) (branch06451 L) (branch06452 L)


theorem branch06454 {P : Nat → Prop} (L : Laws P) : AtRow P 8623 41472 :=
  splitThree (r:=8623) (h:=41472) (l09106 L) (l05879 L) (l09107 L)


theorem branch06455 {P : Nat → Prop} (L : Laws P) : AtRow P 22447 41472 :=
  splitThree (r:=22447) (h:=41472) (l09090 L) (l09091 L) (l09092 L)


theorem branch06456 {P : Nat → Prop} (L : Laws P) : AtRow P 119215 124416 :=
  splitTwo (r:=119215) (h:=124416) (l09838 L) (l09839 L)


theorem branch06457 {P : Nat → Prop} (L : Laws P) : AtRow P 36271 41472 :=
  splitThree (r:=36271) (h:=41472) (l09104 L) (l09105 L) (branch06456 L)


theorem branch06458 {P : Nat → Prop} (L : Laws P) : AtRow P 8623 13824 :=
  splitThree (r:=8623) (h:=13824) (branch06454 L) (branch06455 L) (branch06457 L)


theorem branch06459 {P : Nat → Prop} (L : Laws P) : AtRow P 1711 6912 :=
  splitTwo (r:=1711) (h:=6912) (branch06453 L) (branch06458 L)


theorem branch06460 {P : Nat → Prop} (L : Laws P) : AtRow P 88111 124416 :=
  splitTwo (r:=88111) (h:=124416) (l09834 L) (l09835 L)


theorem branch06461 {P : Nat → Prop} (L : Laws P) : AtRow P 5167 41472 :=
  splitThree (r:=5167) (h:=41472) (l09099 L) (l09100 L) (branch06460 L)


theorem branch06462 {P : Nat → Prop} (L : Laws P) : AtRow P 18991 41472 :=
  splitThree (r:=18991) (h:=41472) (l05881 L) (l09110 L) (l05882 L)


theorem branch06463 {P : Nat → Prop} (L : Laws P) : AtRow P 32815 41472 :=
  splitThree (r:=32815) (h:=41472) (l09096 L) (l09097 L) (l09098 L)


theorem branch06464 {P : Nat → Prop} (L : Laws P) : AtRow P 5167 13824 :=
  splitThree (r:=5167) (h:=13824) (branch06461 L) (branch06462 L) (branch06463 L)


theorem branch06465 {P : Nat → Prop} (L : Laws P) : AtRow P 12079 41472 :=
  splitThree (r:=12079) (h:=41472) (l09093 L) (l09094 L) (l09095 L)


theorem branch06466 {P : Nat → Prop} (L : Laws P) : AtRow P 274735 746496 :=
  splitTwo (r:=274735) (h:=746496) (l11474 L) (l11475 L)


theorem branch06467 {P : Nat → Prop} (L : Laws P) : AtRow P 523567 746496 :=
  splitTwo (r:=523567) (h:=746496) (l11476 L) (l11477 L)


theorem branch06468 {P : Nat → Prop} (L : Laws P) : AtRow P 25903 248832 :=
  splitThree (r:=25903) (h:=248832) (l10769 L) (branch06466 L) (branch06467 L)


theorem branch06469 {P : Nat → Prop} (L : Laws P) : AtRow P 25903 124416 :=
  splitTwo (r:=25903) (h:=124416) (branch06468 L) (l09836 L)


theorem branch06470 {P : Nat → Prop} (L : Laws P) : AtRow P 108847 248832 :=
  splitThree (r:=108847) (h:=248832) (l10770 L) (l10771 L) (l10772 L)


theorem branch06471 {P : Nat → Prop} (L : Laws P) : AtRow P 108847 124416 :=
  splitTwo (r:=108847) (h:=124416) (branch06470 L) (l09837 L)


theorem branch06472 {P : Nat → Prop} (L : Laws P) : AtRow P 25903 41472 :=
  splitThree (r:=25903) (h:=41472) (branch06469 L) (l09101 L) (branch06471 L)


theorem branch06473 {P : Nat → Prop} (L : Laws P) : AtRow P 39727 41472 :=
  splitThree (r:=39727) (h:=41472) (l05883 L) (l05884 L) (l09111 L)


theorem branch06474 {P : Nat → Prop} (L : Laws P) : AtRow P 12079 13824 :=
  splitThree (r:=12079) (h:=13824) (branch06465 L) (branch06472 L) (branch06473 L)


theorem branch06475 {P : Nat → Prop} (L : Laws P) : AtRow P 5167 6912 :=
  splitTwo (r:=5167) (h:=6912) (branch06464 L) (branch06474 L)


theorem branch06476 {P : Nat → Prop} (L : Laws P) : AtRow P 1711 3456 :=
  splitTwo (r:=1711) (h:=3456) (branch06459 L) (branch06475 L)


theorem branch06477 {P : Nat → Prop} (L : Laws P) : AtRow P 2863 41472 :=
  splitThree (r:=2863) (h:=41472) (l09039 L) (l09040 L) (l05832 L)


theorem branch06478 {P : Nat → Prop} (L : Laws P) : AtRow P 23599 41472 :=
  splitThree (r:=23599) (h:=41472) (l05833 L) (l09041 L) (l09042 L)


theorem branch06479 {P : Nat → Prop} (L : Laws P) : AtRow P 2863 20736 :=
  splitTwo (r:=2863) (h:=20736) (branch06477 L) (branch06478 L)


theorem branch06480 {P : Nat → Prop} (L : Laws P) : AtRow P 13231 41472 :=
  splitThree (r:=13231) (h:=41472) (l09043 L) (l05834 L) (l09044 L)


theorem branch06481 {P : Nat → Prop} (L : Laws P) : AtRow P 33967 41472 :=
  splitThree (r:=33967) (h:=41472) (l09045 L) (l09046 L) (l05835 L)


theorem branch06482 {P : Nat → Prop} (L : Laws P) : AtRow P 13231 20736 :=
  splitTwo (r:=13231) (h:=20736) (branch06480 L) (branch06481 L)


theorem branch06483 {P : Nat → Prop} (L : Laws P) : AtRow P 2863 10368 :=
  splitTwo (r:=2863) (h:=10368) (branch06479 L) (branch06482 L)


theorem branch06484 {P : Nat → Prop} (L : Laws P) : AtRow P 6319 41472 :=
  splitThree (r:=6319) (h:=41472) (l09047 L) (l09048 L) (l05836 L)


theorem branch06485 {P : Nat → Prop} (L : Laws P) : AtRow P 27055 41472 :=
  splitThree (r:=27055) (h:=41472) (l09049 L) (l09050 L) (l09051 L)


theorem branch06486 {P : Nat → Prop} (L : Laws P) : AtRow P 6319 20736 :=
  splitTwo (r:=6319) (h:=20736) (branch06484 L) (branch06485 L)


theorem branch06487 {P : Nat → Prop} (L : Laws P) : AtRow P 16687 41472 :=
  splitThree (r:=16687) (h:=41472) (l09052 L) (l09053 L) (l09054 L)


theorem branch06488 {P : Nat → Prop} (L : Laws P) : AtRow P 37423 41472 :=
  splitThree (r:=37423) (h:=41472) (l05837 L) (l09055 L) (l09056 L)


theorem branch06489 {P : Nat → Prop} (L : Laws P) : AtRow P 16687 20736 :=
  splitTwo (r:=16687) (h:=20736) (branch06487 L) (branch06488 L)


theorem branch06490 {P : Nat → Prop} (L : Laws P) : AtRow P 6319 10368 :=
  splitTwo (r:=6319) (h:=10368) (branch06486 L) (branch06489 L)


theorem branch06491 {P : Nat → Prop} (L : Laws P) : AtRow P 2863 3456 :=
  splitThree (r:=2863) (h:=3456) (branch06483 L) (branch06490 L) (l00295 L)


theorem branch06492 {P : Nat → Prop} (L : Laws P) : AtRow P 559 1152 :=
  splitThree (r:=559) (h:=1152) (branch06449 L) (branch06476 L) (branch06491 L)


theorem branch06493 {P : Nat → Prop} (L : Laws P) : AtRow P 1135 41472 :=
  splitThree (r:=1135) (h:=41472) (l05800 L) (l05801 L) (l05802 L)


theorem branch06494 {P : Nat → Prop} (L : Laws P) : AtRow P 14959 41472 :=
  splitThree (r:=14959) (h:=41472) (l05817 L) (l05818 L) (l05819 L)


theorem branch06495 {P : Nat → Prop} (L : Laws P) : AtRow P 28783 41472 :=
  splitThree (r:=28783) (h:=41472) (l05823 L) (l05824 L) (l05825 L)


theorem branch06496 {P : Nat → Prop} (L : Laws P) : AtRow P 1135 13824 :=
  splitThree (r:=1135) (h:=13824) (branch06493 L) (branch06494 L) (branch06495 L)


theorem branch06497 {P : Nat → Prop} (L : Laws P) : AtRow P 5743 41472 :=
  splitThree (r:=5743) (h:=41472) (l05860 L) (l05861 L) (l05862 L)


theorem branch06498 {P : Nat → Prop} (L : Laws P) : AtRow P 19567 41472 :=
  splitThree (r:=19567) (h:=41472) (l05872 L) (l05873 L) (l05874 L)


theorem branch06499 {P : Nat → Prop} (L : Laws P) : AtRow P 33391 41472 :=
  splitThree (r:=33391) (h:=41472) (l05857 L) (l05858 L) (l05859 L)


theorem branch06500 {P : Nat → Prop} (L : Laws P) : AtRow P 5743 13824 :=
  splitThree (r:=5743) (h:=13824) (branch06497 L) (branch06498 L) (branch06499 L)


theorem branch06501 {P : Nat → Prop} (L : Laws P) : AtRow P 10351 41472 :=
  splitThree (r:=10351) (h:=41472) (l05903 L) (l05904 L) (l05905 L)


theorem branch06502 {P : Nat → Prop} (L : Laws P) : AtRow P 24175 41472 :=
  splitThree (r:=24175) (h:=41472) (l05888 L) (l05889 L) (l05890 L)


theorem branch06503 {P : Nat → Prop} (L : Laws P) : AtRow P 37999 41472 :=
  splitThree (r:=37999) (h:=41472) (l05900 L) (l05901 L) (l05902 L)


theorem branch06504 {P : Nat → Prop} (L : Laws P) : AtRow P 10351 13824 :=
  splitThree (r:=10351) (h:=13824) (branch06501 L) (branch06502 L) (branch06503 L)


theorem branch06505 {P : Nat → Prop} (L : Laws P) : AtRow P 1135 4608 :=
  splitThree (r:=1135) (h:=4608) (branch06496 L) (branch06500 L) (branch06504 L)


theorem branch06506 {P : Nat → Prop} (L : Laws P) : AtRow P 3439 41472 :=
  splitThree (r:=3439) (h:=41472) (l05885 L) (l05886 L) (l05887 L)


theorem branch06507 {P : Nat → Prop} (L : Laws P) : AtRow P 17263 41472 :=
  splitThree (r:=17263) (h:=41472) (l05897 L) (l05898 L) (l05899 L)


theorem branch06508 {P : Nat → Prop} (L : Laws P) : AtRow P 31087 41472 :=
  splitThree (r:=31087) (h:=41472) (l05906 L) (l05907 L) (l05908 L)


theorem branch06509 {P : Nat → Prop} (L : Laws P) : AtRow P 3439 13824 :=
  splitThree (r:=3439) (h:=13824) (branch06506 L) (branch06507 L) (branch06508 L)


theorem branch06510 {P : Nat → Prop} (L : Laws P) : AtRow P 8047 41472 :=
  splitThree (r:=8047) (h:=41472) (l05820 L) (l05821 L) (l05822 L)


theorem branch06511 {P : Nat → Prop} (L : Laws P) : AtRow P 21871 41472 :=
  splitThree (r:=21871) (h:=41472) (l05803 L) (l05804 L) (l05805 L)


theorem branch06512 {P : Nat → Prop} (L : Laws P) : AtRow P 8047 13824 :=
  splitThree (r:=8047) (h:=13824) (branch06510 L) (branch06511 L) (l01181 L)


theorem branch06513 {P : Nat → Prop} (L : Laws P) : AtRow P 12655 41472 :=
  splitThree (r:=12655) (h:=41472) (l05854 L) (l05855 L) (l05856 L)


theorem branch06514 {P : Nat → Prop} (L : Laws P) : AtRow P 26479 41472 :=
  splitThree (r:=26479) (h:=41472) (l05863 L) (l05864 L) (l05865 L)


theorem branch06515 {P : Nat → Prop} (L : Laws P) : AtRow P 40303 41472 :=
  splitThree (r:=40303) (h:=41472) (l05875 L) (l05876 L) (l05877 L)


theorem branch06516 {P : Nat → Prop} (L : Laws P) : AtRow P 12655 13824 :=
  splitThree (r:=12655) (h:=13824) (branch06513 L) (branch06514 L) (branch06515 L)


theorem branch06517 {P : Nat → Prop} (L : Laws P) : AtRow P 3439 4608 :=
  splitThree (r:=3439) (h:=4608) (branch06509 L) (branch06512 L) (branch06516 L)


theorem branch06518 {P : Nat → Prop} (L : Laws P) : AtRow P 1135 2304 :=
  splitTwo (r:=1135) (h:=2304) (branch06505 L) (branch06517 L)


theorem branch06519 {P : Nat → Prop} (L : Laws P) : AtRow P 2287 41472 :=
  splitThree (r:=2287) (h:=41472) (l05849 L) (l05850 L) (l05851 L)


theorem branch06520 {P : Nat → Prop} (L : Laws P) : AtRow P 16111 41472 :=
  splitThree (r:=16111) (h:=41472) (l05866 L) (l05867 L) (l05868 L)


theorem branch06521 {P : Nat → Prop} (L : Laws P) : AtRow P 29935 41472 :=
  splitThree (r:=29935) (h:=41472) (l05869 L) (l05870 L) (l05871 L)


theorem branch06522 {P : Nat → Prop} (L : Laws P) : AtRow P 2287 13824 :=
  splitThree (r:=2287) (h:=13824) (branch06519 L) (branch06520 L) (branch06521 L)


theorem branch06523 {P : Nat → Prop} (L : Laws P) : AtRow P 6895 41472 :=
  splitThree (r:=6895) (h:=41472) (l05894 L) (l05895 L) (l05896 L)


theorem branch06524 {P : Nat → Prop} (L : Laws P) : AtRow P 20719 41472 :=
  splitThree (r:=20719) (h:=41472) (l05909 L) (l05910 L) (l05911 L)


theorem branch06525 {P : Nat → Prop} (L : Laws P) : AtRow P 34543 41472 :=
  splitThree (r:=34543) (h:=41472) (l05891 L) (l05892 L) (l05893 L)


theorem branch06526 {P : Nat → Prop} (L : Laws P) : AtRow P 6895 13824 :=
  splitThree (r:=6895) (h:=13824) (branch06523 L) (branch06524 L) (branch06525 L)


theorem branch06527 {P : Nat → Prop} (L : Laws P) : AtRow P 11503 41472 :=
  splitThree (r:=11503) (h:=41472) (l05806 L) (l05807 L) (l05808 L)


theorem branch06528 {P : Nat → Prop} (L : Laws P) : AtRow P 25327 41472 :=
  splitThree (r:=25327) (h:=41472) (l05814 L) (l05815 L) (l05816 L)


theorem branch06529 {P : Nat → Prop} (L : Laws P) : AtRow P 39151 41472 :=
  splitThree (r:=39151) (h:=41472) (l05829 L) (l05830 L) (l05831 L)


theorem branch06530 {P : Nat → Prop} (L : Laws P) : AtRow P 11503 13824 :=
  splitThree (r:=11503) (h:=13824) (branch06527 L) (branch06528 L) (branch06529 L)


theorem branch06531 {P : Nat → Prop} (L : Laws P) : AtRow P 2287 4608 :=
  splitThree (r:=2287) (h:=4608) (branch06522 L) (branch06526 L) (branch06530 L)


theorem branch06532 {P : Nat → Prop} (L : Laws P) : AtRow P 4591 41472 :=
  splitThree (r:=4591) (h:=41472) (l05812 L) (l01526 L) (l05813 L)


theorem branch06533 {P : Nat → Prop} (L : Laws P) : AtRow P 18415 41472 :=
  splitThree (r:=18415) (h:=41472) (l05826 L) (l05827 L) (l05828 L)


theorem branch06534 {P : Nat → Prop} (L : Laws P) : AtRow P 32239 41472 :=
  splitThree (r:=32239) (h:=41472) (l05809 L) (l05810 L) (l05811 L)


theorem branch06535 {P : Nat → Prop} (L : Laws P) : AtRow P 4591 13824 :=
  splitThree (r:=4591) (h:=13824) (branch06532 L) (branch06533 L) (branch06534 L)


theorem branch06536 {P : Nat → Prop} (L : Laws P) : AtRow P 9199 41472 :=
  splitThree (r:=9199) (h:=41472) (l09084 L) (l09085 L) (l09086 L)


theorem branch06537 {P : Nat → Prop} (L : Laws P) : AtRow P 23023 41472 :=
  splitThree (r:=23023) (h:=41472) (l05852 L) (l09080 L) (l05853 L)


theorem branch06538 {P : Nat → Prop} (L : Laws P) : AtRow P 36847 41472 :=
  splitThree (r:=36847) (h:=41472) (l09081 L) (l09082 L) (l09083 L)


theorem branch06539 {P : Nat → Prop} (L : Laws P) : AtRow P 9199 13824 :=
  splitThree (r:=9199) (h:=13824) (branch06536 L) (branch06537 L) (branch06538 L)


theorem branch06540 {P : Nat → Prop} (L : Laws P) : AtRow P 13807 41472 :=
  splitThree (r:=13807) (h:=41472) (l09112 L) (l09113 L) (l09114 L)


theorem branch06541 {P : Nat → Prop} (L : Laws P) : AtRow P 27631 41472 :=
  splitThree (r:=27631) (h:=41472) (l09115 L) (l09116 L) (l09117 L)


theorem branch06542 {P : Nat → Prop} (L : Laws P) : AtRow P 41455 746496 :=
  splitTwo (r:=41455) (h:=746496) (l11478 L) (l11479 L)


theorem branch06543 {P : Nat → Prop} (L : Laws P) : AtRow P 290287 746496 :=
  splitTwo (r:=290287) (h:=746496) (l11480 L) (l11481 L)


theorem branch06544 {P : Nat → Prop} (L : Laws P) : AtRow P 41455 248832 :=
  splitThree (r:=41455) (h:=248832) (branch06542 L) (branch06543 L) (l10773 L)


theorem branch06545 {P : Nat → Prop} (L : Laws P) : AtRow P 1161199 1492992 :=
  splitThree (r:=1161199) (h:=1492992) (l11788 L) (l11789 L) (l11790 L)


theorem branch06546 {P : Nat → Prop} (L : Laws P) : AtRow P 414703 746496 :=
  splitTwo (r:=414703) (h:=746496) (l11482 L) (branch06545 L)


theorem branch06547 {P : Nat → Prop} (L : Laws P) : AtRow P 663535 1492992 :=
  splitThree (r:=663535) (h:=1492992) (l11791 L) (l11792 L) (l11793 L)


theorem branch06548 {P : Nat → Prop} (L : Laws P) : AtRow P 663535 746496 :=
  splitTwo (r:=663535) (h:=746496) (branch06547 L) (l11483 L)


theorem branch06549 {P : Nat → Prop} (L : Laws P) : AtRow P 165871 248832 :=
  splitThree (r:=165871) (h:=248832) (l11068 L) (branch06546 L) (branch06548 L)


theorem branch06550 {P : Nat → Prop} (L : Laws P) : AtRow P 41455 124416 :=
  splitTwo (r:=41455) (h:=124416) (branch06544 L) (branch06549 L)


theorem branch06551 {P : Nat → Prop} (L : Laws P) : AtRow P 248815 248832 :=
  splitThree (r:=248815) (h:=248832) (l10774 L) (l10775 L) (l10776 L)


theorem branch06552 {P : Nat → Prop} (L : Laws P) : AtRow P 124399 124416 :=
  splitTwo (r:=124399) (h:=124416) (l09840 L) (branch06551 L)


theorem branch06553 {P : Nat → Prop} (L : Laws P) : AtRow P 41455 41472 :=
  splitThree (r:=41455) (h:=41472) (branch06550 L) (l09118 L) (branch06552 L)


theorem branch06554 {P : Nat → Prop} (L : Laws P) : AtRow P 13807 13824 :=
  splitThree (r:=13807) (h:=13824) (branch06540 L) (branch06541 L) (branch06553 L)


theorem branch06555 {P : Nat → Prop} (L : Laws P) : AtRow P 4591 4608 :=
  splitThree (r:=4591) (h:=4608) (branch06535 L) (branch06539 L) (branch06554 L)


theorem branch06556 {P : Nat → Prop} (L : Laws P) : AtRow P 2287 2304 :=
  splitTwo (r:=2287) (h:=2304) (branch06531 L) (branch06555 L)


theorem branch06557 {P : Nat → Prop} (L : Laws P) : AtRow P 1135 1152 :=
  splitTwo (r:=1135) (h:=1152) (branch06518 L) (branch06556 L)


theorem branch06558 {P : Nat → Prop} (L : Laws P) : AtRow P 559 576 :=
  splitTwo (r:=559) (h:=576) (branch06492 L) (branch06557 L)


theorem branch06559 {P : Nat → Prop} (L : Laws P) : AtRow P 271 288 :=
  splitTwo (r:=271) (h:=288) (branch06424 L) (branch06558 L)


theorem branch06560 {P : Nat → Prop} (L : Laws P) : AtRow P 127 144 :=
  splitTwo (r:=127) (h:=144) (branch06423 L) (branch06559 L)


theorem branch06561 {P : Nat → Prop} (L : Laws P) : AtRow P 55 72 :=
  splitTwo (r:=55) (h:=72) (branch06258 L) (branch06560 L)


theorem branch06562 {P : Nat → Prop} (L : Laws P) : AtRow P 7 24 :=
  splitThree (r:=7) (h:=24) (l00010 L) (branch06085 L) (branch06561 L)


theorem branch06563 {P : Nat → Prop} (L : Laws P) : AtRow P 91 1152 :=
  splitThree (r:=91) (h:=1152) (l00192 L) (l00193 L) (l00194 L)


theorem branch06564 {P : Nat → Prop} (L : Laws P) : AtRow P 667 41472 :=
  splitThree (r:=667) (h:=41472) (l06041 L) (l06042 L) (l06043 L)


theorem branch06565 {P : Nat → Prop} (L : Laws P) : AtRow P 14491 41472 :=
  splitThree (r:=14491) (h:=41472) (l06056 L) (l06057 L) (l06058 L)


theorem branch06566 {P : Nat → Prop} (L : Laws P) : AtRow P 28315 41472 :=
  splitThree (r:=28315) (h:=41472) (l06059 L) (l06060 L) (l06061 L)


theorem branch06567 {P : Nat → Prop} (L : Laws P) : AtRow P 667 13824 :=
  splitThree (r:=667) (h:=13824) (branch06564 L) (branch06565 L) (branch06566 L)


theorem branch06568 {P : Nat → Prop} (L : Laws P) : AtRow P 7579 13824 :=
  splitThree (r:=7579) (h:=13824) (l01190 L) (l01188 L) (l01189 L)


theorem branch06569 {P : Nat → Prop} (L : Laws P) : AtRow P 667 6912 :=
  splitTwo (r:=667) (h:=6912) (branch06567 L) (branch06568 L)


theorem branch06570 {P : Nat → Prop} (L : Laws P) : AtRow P 4123 41472 :=
  splitThree (r:=4123) (h:=41472) (l06050 L) (l06051 L) (l06052 L)


theorem branch06571 {P : Nat → Prop} (L : Laws P) : AtRow P 17947 41472 :=
  splitThree (r:=17947) (h:=41472) (l06062 L) (l06063 L) (l06064 L)


theorem branch06572 {P : Nat → Prop} (L : Laws P) : AtRow P 31771 41472 :=
  splitThree (r:=31771) (h:=41472) (l06047 L) (l06048 L) (l06049 L)


theorem branch06573 {P : Nat → Prop} (L : Laws P) : AtRow P 4123 13824 :=
  splitThree (r:=4123) (h:=13824) (branch06570 L) (branch06571 L) (branch06572 L)


theorem branch06574 {P : Nat → Prop} (L : Laws P) : AtRow P 11035 41472 :=
  splitThree (r:=11035) (h:=41472) (l06044 L) (l06045 L) (l06046 L)


theorem branch06575 {P : Nat → Prop} (L : Laws P) : AtRow P 24859 41472 :=
  splitThree (r:=24859) (h:=41472) (l06053 L) (l06054 L) (l06055 L)


theorem branch06576 {P : Nat → Prop} (L : Laws P) : AtRow P 38683 41472 :=
  splitThree (r:=38683) (h:=41472) (l06065 L) (l06066 L) (l06067 L)


theorem branch06577 {P : Nat → Prop} (L : Laws P) : AtRow P 11035 13824 :=
  splitThree (r:=11035) (h:=13824) (branch06574 L) (branch06575 L) (branch06576 L)


theorem branch06578 {P : Nat → Prop} (L : Laws P) : AtRow P 4123 6912 :=
  splitTwo (r:=4123) (h:=6912) (branch06573 L) (branch06577 L)


theorem branch06579 {P : Nat → Prop} (L : Laws P) : AtRow P 667 3456 :=
  splitTwo (r:=667) (h:=3456) (branch06569 L) (branch06578 L)


theorem branch06580 {P : Nat → Prop} (L : Laws P) : AtRow P 1819 41472 :=
  splitThree (r:=1819) (h:=41472) (l05912 L) (l05913 L) (l05914 L)


theorem branch06581 {P : Nat → Prop} (L : Laws P) : AtRow P 15643 41472 :=
  splitThree (r:=15643) (h:=41472) (l05921 L) (l05922 L) (l05923 L)


theorem branch06582 {P : Nat → Prop} (L : Laws P) : AtRow P 29467 41472 :=
  splitThree (r:=29467) (h:=41472) (l05930 L) (l05931 L) (l05932 L)


theorem branch06583 {P : Nat → Prop} (L : Laws P) : AtRow P 1819 13824 :=
  splitThree (r:=1819) (h:=13824) (branch06580 L) (branch06581 L) (branch06582 L)


theorem branch06584 {P : Nat → Prop} (L : Laws P) : AtRow P 8731 41472 :=
  splitThree (r:=8731) (h:=41472) (l05927 L) (l05928 L) (l05929 L)


theorem branch06585 {P : Nat → Prop} (L : Laws P) : AtRow P 22555 41472 :=
  splitThree (r:=22555) (h:=41472) (l05915 L) (l05916 L) (l05917 L)


theorem branch06586 {P : Nat → Prop} (L : Laws P) : AtRow P 36379 41472 :=
  splitThree (r:=36379) (h:=41472) (l05924 L) (l05925 L) (l05926 L)


theorem branch06587 {P : Nat → Prop} (L : Laws P) : AtRow P 8731 13824 :=
  splitThree (r:=8731) (h:=13824) (branch06584 L) (branch06585 L) (branch06586 L)


theorem branch06588 {P : Nat → Prop} (L : Laws P) : AtRow P 1819 6912 :=
  splitTwo (r:=1819) (h:=6912) (branch06583 L) (branch06587 L)


theorem branch06589 {P : Nat → Prop} (L : Laws P) : AtRow P 5275 41472 :=
  splitThree (r:=5275) (h:=41472) (l05918 L) (l05919 L) (l05920 L)


theorem branch06590 {P : Nat → Prop} (L : Laws P) : AtRow P 19099 41472 :=
  splitThree (r:=19099) (h:=41472) (l05933 L) (l05934 L) (l05935 L)


theorem branch06591 {P : Nat → Prop} (L : Laws P) : AtRow P 5275 13824 :=
  splitThree (r:=5275) (h:=13824) (branch06589 L) (branch06590 L) (l01183 L)


theorem branch06592 {P : Nat → Prop} (L : Laws P) : AtRow P 12187 13824 :=
  splitThree (r:=12187) (h:=13824) (l01182 L) (l01184 L) (l01185 L)


theorem branch06593 {P : Nat → Prop} (L : Laws P) : AtRow P 5275 6912 :=
  splitTwo (r:=5275) (h:=6912) (branch06591 L) (branch06592 L)


theorem branch06594 {P : Nat → Prop} (L : Laws P) : AtRow P 1819 3456 :=
  splitTwo (r:=1819) (h:=3456) (branch06588 L) (branch06593 L)


theorem branch06595 {P : Nat → Prop} (L : Laws P) : AtRow P 6427 41472 :=
  splitThree (r:=6427) (h:=41472) (l06023 L) (l06024 L) (l06025 L)


theorem branch06596 {P : Nat → Prop} (L : Laws P) : AtRow P 27163 41472 :=
  splitThree (r:=27163) (h:=41472) (l06026 L) (l06027 L) (l06028 L)


theorem branch06597 {P : Nat → Prop} (L : Laws P) : AtRow P 6427 20736 :=
  splitTwo (r:=6427) (h:=20736) (branch06595 L) (branch06596 L)


theorem branch06598 {P : Nat → Prop} (L : Laws P) : AtRow P 37531 41472 :=
  splitThree (r:=37531) (h:=41472) (l06029 L) (l06030 L) (l06031 L)


theorem branch06599 {P : Nat → Prop} (L : Laws P) : AtRow P 16795 20736 :=
  splitTwo (r:=16795) (h:=20736) (l01186 L) (branch06598 L)


theorem branch06600 {P : Nat → Prop} (L : Laws P) : AtRow P 6427 10368 :=
  splitTwo (r:=6427) (h:=10368) (branch06597 L) (branch06599 L)


theorem branch06601 {P : Nat → Prop} (L : Laws P) : AtRow P 9883 41472 :=
  splitThree (r:=9883) (h:=41472) (l06032 L) (l06033 L) (l06034 L)


theorem branch06602 {P : Nat → Prop} (L : Laws P) : AtRow P 9883 20736 :=
  splitTwo (r:=9883) (h:=20736) (branch06601 L) (l01187 L)


theorem branch06603 {P : Nat → Prop} (L : Laws P) : AtRow P 20251 41472 :=
  splitThree (r:=20251) (h:=41472) (l06035 L) (l06036 L) (l06037 L)


theorem branch06604 {P : Nat → Prop} (L : Laws P) : AtRow P 40987 41472 :=
  splitThree (r:=40987) (h:=41472) (l06038 L) (l06039 L) (l06040 L)


theorem branch06605 {P : Nat → Prop} (L : Laws P) : AtRow P 20251 20736 :=
  splitTwo (r:=20251) (h:=20736) (branch06603 L) (branch06604 L)


theorem branch06606 {P : Nat → Prop} (L : Laws P) : AtRow P 9883 10368 :=
  splitTwo (r:=9883) (h:=10368) (branch06602 L) (branch06605 L)


theorem branch06607 {P : Nat → Prop} (L : Laws P) : AtRow P 2971 3456 :=
  splitThree (r:=2971) (h:=3456) (l00296 L) (branch06600 L) (branch06606 L)


theorem branch06608 {P : Nat → Prop} (L : Laws P) : AtRow P 667 1152 :=
  splitThree (r:=667) (h:=1152) (branch06579 L) (branch06594 L) (branch06607 L)


theorem branch06609 {P : Nat → Prop} (L : Laws P) : AtRow P 91 576 :=
  splitTwo (r:=91) (h:=576) (branch06563 L) (branch06608 L)


theorem branch06610 {P : Nat → Prop} (L : Laws P) : AtRow P 379 41472 :=
  splitThree (r:=379) (h:=41472) (l05983 L) (l05984 L) (l05985 L)


theorem branch06611 {P : Nat → Prop} (L : Laws P) : AtRow P 14203 41472 :=
  splitThree (r:=14203) (h:=41472) (l05989 L) (l05990 L) (l05991 L)


theorem branch06612 {P : Nat → Prop} (L : Laws P) : AtRow P 28027 41472 :=
  splitThree (r:=28027) (h:=41472) (l05998 L) (l05999 L) (l06000 L)


theorem branch06613 {P : Nat → Prop} (L : Laws P) : AtRow P 379 13824 :=
  splitThree (r:=379) (h:=13824) (branch06610 L) (branch06611 L) (branch06612 L)


theorem branch06614 {P : Nat → Prop} (L : Laws P) : AtRow P 4987 41472 :=
  splitThree (r:=4987) (h:=41472) (l06074 L) (l06075 L) (l06076 L)


theorem branch06615 {P : Nat → Prop} (L : Laws P) : AtRow P 18811 41472 :=
  splitThree (r:=18811) (h:=41472) (l06085 L) (l06086 L) (l06087 L)


theorem branch06616 {P : Nat → Prop} (L : Laws P) : AtRow P 32635 41472 :=
  splitThree (r:=32635) (h:=41472) (l06071 L) (l06072 L) (l06073 L)


theorem branch06617 {P : Nat → Prop} (L : Laws P) : AtRow P 4987 13824 :=
  splitThree (r:=4987) (h:=13824) (branch06614 L) (branch06615 L) (branch06616 L)


theorem branch06618 {P : Nat → Prop} (L : Laws P) : AtRow P 9595 41472 :=
  splitThree (r:=9595) (h:=41472) (l05975 L) (l05976 L) (l05977 L)


theorem branch06619 {P : Nat → Prop} (L : Laws P) : AtRow P 23419 41472 :=
  splitThree (r:=23419) (h:=41472) (l05965 L) (l05966 L) (l05967 L)


theorem branch06620 {P : Nat → Prop} (L : Laws P) : AtRow P 37243 41472 :=
  splitThree (r:=37243) (h:=41472) (l05972 L) (l05973 L) (l05974 L)


theorem branch06621 {P : Nat → Prop} (L : Laws P) : AtRow P 9595 13824 :=
  splitThree (r:=9595) (h:=13824) (branch06618 L) (branch06619 L) (branch06620 L)


theorem branch06622 {P : Nat → Prop} (L : Laws P) : AtRow P 379 4608 :=
  splitThree (r:=379) (h:=4608) (branch06613 L) (branch06617 L) (branch06621 L)


theorem branch06623 {P : Nat → Prop} (L : Laws P) : AtRow P 2683 41472 :=
  splitThree (r:=2683) (h:=41472) (l05962 L) (l05963 L) (l05964 L)


theorem branch06624 {P : Nat → Prop} (L : Laws P) : AtRow P 16507 41472 :=
  splitThree (r:=16507) (h:=41472) (l05969 L) (l05970 L) (l05971 L)


theorem branch06625 {P : Nat → Prop} (L : Laws P) : AtRow P 30331 41472 :=
  splitThree (r:=30331) (h:=41472) (l05978 L) (l05979 L) (l05980 L)


theorem branch06626 {P : Nat → Prop} (L : Laws P) : AtRow P 2683 13824 :=
  splitThree (r:=2683) (h:=13824) (branch06623 L) (branch06624 L) (branch06625 L)


theorem branch06627 {P : Nat → Prop} (L : Laws P) : AtRow P 7291 41472 :=
  splitThree (r:=7291) (h:=41472) (l05995 L) (l05996 L) (l05997 L)


theorem branch06628 {P : Nat → Prop} (L : Laws P) : AtRow P 21115 41472 :=
  splitThree (r:=21115) (h:=41472) (l05986 L) (l05987 L) (l05988 L)


theorem branch06629 {P : Nat → Prop} (L : Laws P) : AtRow P 34939 41472 :=
  splitThree (r:=34939) (h:=41472) (l05992 L) (l05993 L) (l05994 L)


theorem branch06630 {P : Nat → Prop} (L : Laws P) : AtRow P 7291 13824 :=
  splitThree (r:=7291) (h:=13824) (branch06627 L) (branch06628 L) (branch06629 L)


theorem branch06631 {P : Nat → Prop} (L : Laws P) : AtRow P 11899 41472 :=
  splitThree (r:=11899) (h:=41472) (l06068 L) (l06069 L) (l06070 L)


theorem branch06632 {P : Nat → Prop} (L : Laws P) : AtRow P 25723 41472 :=
  splitThree (r:=25723) (h:=41472) (l06077 L) (l06078 L) (l06079 L)


theorem branch06633 {P : Nat → Prop} (L : Laws P) : AtRow P 39547 41472 :=
  splitThree (r:=39547) (h:=41472) (l06088 L) (l06089 L) (l06090 L)


theorem branch06634 {P : Nat → Prop} (L : Laws P) : AtRow P 11899 13824 :=
  splitThree (r:=11899) (h:=13824) (branch06631 L) (branch06632 L) (branch06633 L)


theorem branch06635 {P : Nat → Prop} (L : Laws P) : AtRow P 2683 4608 :=
  splitThree (r:=2683) (h:=4608) (branch06626 L) (branch06630 L) (branch06634 L)


theorem branch06636 {P : Nat → Prop} (L : Laws P) : AtRow P 379 2304 :=
  splitTwo (r:=379) (h:=2304) (branch06622 L) (branch06635 L)


theorem branch06637 {P : Nat → Prop} (L : Laws P) : AtRow P 1531 41472 :=
  splitThree (r:=1531) (h:=41472) (l09164 L) (l09165 L) (l09166 L)


theorem branch06638 {P : Nat → Prop} (L : Laws P) : AtRow P 56827 124416 :=
  splitTwo (r:=56827) (h:=124416) (l09850 L) (l09851 L)


theorem branch06639 {P : Nat → Prop} (L : Laws P) : AtRow P 98299 124416 :=
  splitTwo (r:=98299) (h:=124416) (l09852 L) (l09853 L)


theorem branch06640 {P : Nat → Prop} (L : Laws P) : AtRow P 15355 41472 :=
  splitThree (r:=15355) (h:=41472) (l06080 L) (branch06638 L) (branch06639 L)


theorem branch06641 {P : Nat → Prop} (L : Laws P) : AtRow P 29179 41472 :=
  splitThree (r:=29179) (h:=41472) (l06084 L) (l09173 L) (l09174 L)


theorem branch06642 {P : Nat → Prop} (L : Laws P) : AtRow P 1531 13824 :=
  splitThree (r:=1531) (h:=13824) (branch06637 L) (branch06640 L) (branch06641 L)


theorem branch06643 {P : Nat → Prop} (L : Laws P) : AtRow P 6139 41472 :=
  splitThree (r:=6139) (h:=41472) (l09134 L) (l09135 L) (l09136 L)


theorem branch06644 {P : Nat → Prop} (L : Laws P) : AtRow P 61435 124416 :=
  splitTwo (r:=61435) (h:=124416) (l09841 L) (l09842 L)


theorem branch06645 {P : Nat → Prop} (L : Laws P) : AtRow P 102907 124416 :=
  splitTwo (r:=102907) (h:=124416) (l09843 L) (l09844 L)


theorem branch06646 {P : Nat → Prop} (L : Laws P) : AtRow P 19963 41472 :=
  splitThree (r:=19963) (h:=41472) (l05981 L) (branch06644 L) (branch06645 L)


theorem branch06647 {P : Nat → Prop} (L : Laws P) : AtRow P 33787 41472 :=
  splitThree (r:=33787) (h:=41472) (l09131 L) (l09132 L) (l09133 L)


theorem branch06648 {P : Nat → Prop} (L : Laws P) : AtRow P 6139 13824 :=
  splitThree (r:=6139) (h:=13824) (branch06643 L) (branch06646 L) (branch06647 L)


theorem branch06649 {P : Nat → Prop} (L : Laws P) : AtRow P 52219 248832 :=
  splitThree (r:=52219) (h:=248832) (l11069 L) (l10777 L) (l10778 L)


theorem branch06650 {P : Nat → Prop} (L : Laws P) : AtRow P 52219 124416 :=
  splitTwo (r:=52219) (h:=124416) (branch06649 L) (l09845 L)


theorem branch06651 {P : Nat → Prop} (L : Laws P) : AtRow P 10747 41472 :=
  splitThree (r:=10747) (h:=41472) (l09142 L) (branch06650 L) (l01527 L)


theorem branch06652 {P : Nat → Prop} (L : Laws P) : AtRow P 24571 41472 :=
  splitThree (r:=24571) (h:=41472) (l09147 L) (l09148 L) (l09149 L)


theorem branch06653 {P : Nat → Prop} (L : Laws P) : AtRow P 79867 248832 :=
  splitThree (r:=79867) (h:=248832) (l10784 L) (l10785 L) (l10786 L)


theorem branch06654 {P : Nat → Prop} (L : Laws P) : AtRow P 79867 124416 :=
  splitTwo (r:=79867) (h:=124416) (branch06653 L) (l09848 L)


theorem branch06655 {P : Nat → Prop} (L : Laws P) : AtRow P 38395 41472 :=
  splitThree (r:=38395) (h:=41472) (l09151 L) (branch06654 L) (l01530 L)


theorem branch06656 {P : Nat → Prop} (L : Laws P) : AtRow P 10747 13824 :=
  splitThree (r:=10747) (h:=13824) (branch06651 L) (branch06652 L) (branch06655 L)


theorem branch06657 {P : Nat → Prop} (L : Laws P) : AtRow P 1531 4608 :=
  splitThree (r:=1531) (h:=4608) (branch06642 L) (branch06648 L) (branch06656 L)


theorem branch06658 {P : Nat → Prop} (L : Laws P) : AtRow P 3835 41472 :=
  splitThree (r:=3835) (h:=41472) (l09144 L) (l09145 L) (l09146 L)


theorem branch06659 {P : Nat → Prop} (L : Laws P) : AtRow P 225019 248832 :=
  splitThree (r:=225019) (h:=248832) (l10781 L) (l10782 L) (l10783 L)


theorem branch06660 {P : Nat → Prop} (L : Laws P) : AtRow P 100603 124416 :=
  splitTwo (r:=100603) (h:=124416) (l09847 L) (branch06659 L)


theorem branch06661 {P : Nat → Prop} (L : Laws P) : AtRow P 17659 41472 :=
  splitThree (r:=17659) (h:=41472) (l09150 L) (l01529 L) (branch06660 L)


theorem branch06662 {P : Nat → Prop} (L : Laws P) : AtRow P 114427 248832 :=
  splitThree (r:=114427) (h:=248832) (l10779 L) (l11070 L) (l10780 L)


theorem branch06663 {P : Nat → Prop} (L : Laws P) : AtRow P 114427 124416 :=
  splitTwo (r:=114427) (h:=124416) (branch06662 L) (l09846 L)


theorem branch06664 {P : Nat → Prop} (L : Laws P) : AtRow P 31483 41472 :=
  splitThree (r:=31483) (h:=41472) (l01528 L) (l09143 L) (branch06663 L)


theorem branch06665 {P : Nat → Prop} (L : Laws P) : AtRow P 3835 13824 :=
  splitThree (r:=3835) (h:=13824) (branch06658 L) (branch06661 L) (branch06664 L)


theorem branch06666 {P : Nat → Prop} (L : Laws P) : AtRow P 8443 41472 :=
  splitThree (r:=8443) (h:=41472) (l09171 L) (l09172 L) (l06083 L)


theorem branch06667 {P : Nat → Prop} (L : Laws P) : AtRow P 22267 41472 :=
  splitThree (r:=22267) (h:=41472) (l09167 L) (l09168 L) (l09169 L)


theorem branch06668 {P : Nat → Prop} (L : Laws P) : AtRow P 36091 41472 :=
  splitThree (r:=36091) (h:=41472) (l09170 L) (l06081 L) (l06082 L)


theorem branch06669 {P : Nat → Prop} (L : Laws P) : AtRow P 8443 13824 :=
  splitThree (r:=8443) (h:=13824) (branch06666 L) (branch06667 L) (branch06668 L)


theorem branch06670 {P : Nat → Prop} (L : Laws P) : AtRow P 13051 41472 :=
  splitThree (r:=13051) (h:=41472) (l05968 L) (l09129 L) (l09130 L)


theorem branch06671 {P : Nat → Prop} (L : Laws P) : AtRow P 26875 41472 :=
  splitThree (r:=26875) (h:=41472) (l09137 L) (l09138 L) (l09139 L)


theorem branch06672 {P : Nat → Prop} (L : Laws P) : AtRow P 40699 41472 :=
  splitThree (r:=40699) (h:=41472) (l09140 L) (l05982 L) (l09141 L)


theorem branch06673 {P : Nat → Prop} (L : Laws P) : AtRow P 13051 13824 :=
  splitThree (r:=13051) (h:=13824) (branch06670 L) (branch06671 L) (branch06672 L)


theorem branch06674 {P : Nat → Prop} (L : Laws P) : AtRow P 3835 4608 :=
  splitThree (r:=3835) (h:=4608) (branch06665 L) (branch06669 L) (branch06673 L)


theorem branch06675 {P : Nat → Prop} (L : Laws P) : AtRow P 1531 2304 :=
  splitTwo (r:=1531) (h:=2304) (branch06657 L) (branch06674 L)


theorem branch06676 {P : Nat → Prop} (L : Laws P) : AtRow P 379 1152 :=
  splitTwo (r:=379) (h:=1152) (branch06636 L) (branch06675 L)


theorem branch06677 {P : Nat → Prop} (L : Laws P) : AtRow P 955 41472 :=
  splitThree (r:=955) (h:=41472) (l05936 L) (l09119 L) (l05937 L)


theorem branch06678 {P : Nat → Prop} (L : Laws P) : AtRow P 14779 41472 :=
  splitThree (r:=14779) (h:=41472) (l05953 L) (l05954 L) (l05955 L)


theorem branch06679 {P : Nat → Prop} (L : Laws P) : AtRow P 28603 41472 :=
  splitThree (r:=28603) (h:=41472) (l09120 L) (l09121 L) (l09122 L)


theorem branch06680 {P : Nat → Prop} (L : Laws P) : AtRow P 955 13824 :=
  splitThree (r:=955) (h:=13824) (branch06677 L) (branch06678 L) (branch06679 L)


theorem branch06681 {P : Nat → Prop} (L : Laws P) : AtRow P 876475 1492992 :=
  splitThree (r:=876475) (h:=1492992) (l11794 L) (l11795 L) (l11796 L)


theorem branch06682 {P : Nat → Prop} (L : Laws P) : AtRow P 129979 746496 :=
  splitTwo (r:=129979) (h:=746496) (l11484 L) (branch06681 L)


theorem branch06683 {P : Nat → Prop} (L : Laws P) : AtRow P 129979 248832 :=
  splitThree (r:=129979) (h:=248832) (branch06682 L) (l10787 L) (l10788 L)


theorem branch06684 {P : Nat → Prop} (L : Laws P) : AtRow P 5563 124416 :=
  splitTwo (r:=5563) (h:=124416) (l09849 L) (branch06683 L)


theorem branch06685 {P : Nat → Prop} (L : Laws P) : AtRow P 5563 41472 :=
  splitThree (r:=5563) (h:=41472) (branch06684 L) (l01531 L) (l09152 L)


theorem branch06686 {P : Nat → Prop} (L : Laws P) : AtRow P 19387 41472 :=
  splitThree (r:=19387) (h:=41472) (l09161 L) (l09162 L) (l09163 L)


theorem branch06687 {P : Nat → Prop} (L : Laws P) : AtRow P 33211 41472 :=
  splitThree (r:=33211) (h:=41472) (l06010 L) (l06011 L) (l06012 L)


theorem branch06688 {P : Nat → Prop} (L : Laws P) : AtRow P 5563 13824 :=
  splitThree (r:=5563) (h:=13824) (branch06685 L) (branch06686 L) (branch06687 L)


theorem branch06689 {P : Nat → Prop} (L : Laws P) : AtRow P 10171 41472 :=
  splitThree (r:=10171) (h:=41472) (l06102 L) (l09188 L) (l06103 L)


theorem branch06690 {P : Nat → Prop} (L : Laws P) : AtRow P 23995 41472 :=
  splitThree (r:=23995) (h:=41472) (l09175 L) (l09176 L) (l06094 L)


theorem branch06691 {P : Nat → Prop} (L : Laws P) : AtRow P 37819 41472 :=
  splitThree (r:=37819) (h:=41472) (l09185 L) (l09186 L) (l09187 L)


theorem branch06692 {P : Nat → Prop} (L : Laws P) : AtRow P 10171 13824 :=
  splitThree (r:=10171) (h:=13824) (branch06689 L) (branch06690 L) (branch06691 L)


theorem branch06693 {P : Nat → Prop} (L : Laws P) : AtRow P 955 4608 :=
  splitThree (r:=955) (h:=4608) (branch06680 L) (branch06688 L) (branch06692 L)


theorem branch06694 {P : Nat → Prop} (L : Laws P) : AtRow P 3259 41472 :=
  splitThree (r:=3259) (h:=41472) (l06091 L) (l06092 L) (l06093 L)


theorem branch06695 {P : Nat → Prop} (L : Laws P) : AtRow P 17083 41472 :=
  splitThree (r:=17083) (h:=41472) (l06099 L) (l06100 L) (l06101 L)


theorem branch06696 {P : Nat → Prop} (L : Laws P) : AtRow P 30907 41472 :=
  splitThree (r:=30907) (h:=41472) (l06104 L) (l06105 L) (l06106 L)


theorem branch06697 {P : Nat → Prop} (L : Laws P) : AtRow P 3259 13824 :=
  splitThree (r:=3259) (h:=13824) (branch06694 L) (branch06695 L) (branch06696 L)


theorem branch06698 {P : Nat → Prop} (L : Laws P) : AtRow P 7867 41472 :=
  splitThree (r:=7867) (h:=41472) (l05959 L) (l05960 L) (l05961 L)


theorem branch06699 {P : Nat → Prop} (L : Laws P) : AtRow P 21691 41472 :=
  splitThree (r:=21691) (h:=41472) (l05938 L) (l05939 L) (l05940 L)


theorem branch06700 {P : Nat → Prop} (L : Laws P) : AtRow P 35515 41472 :=
  splitThree (r:=35515) (h:=41472) (l05956 L) (l05957 L) (l05958 L)


theorem branch06701 {P : Nat → Prop} (L : Laws P) : AtRow P 7867 13824 :=
  splitThree (r:=7867) (h:=13824) (branch06698 L) (branch06699 L) (branch06700 L)


theorem branch06702 {P : Nat → Prop} (L : Laws P) : AtRow P 12475 41472 :=
  splitThree (r:=12475) (h:=41472) (l06007 L) (l06008 L) (l06009 L)


theorem branch06703 {P : Nat → Prop} (L : Laws P) : AtRow P 26299 41472 :=
  splitThree (r:=26299) (h:=41472) (l06013 L) (l06014 L) (l06015 L)


theorem branch06704 {P : Nat → Prop} (L : Laws P) : AtRow P 40123 41472 :=
  splitThree (r:=40123) (h:=41472) (l06020 L) (l06021 L) (l06022 L)


theorem branch06705 {P : Nat → Prop} (L : Laws P) : AtRow P 12475 13824 :=
  splitThree (r:=12475) (h:=13824) (branch06702 L) (branch06703 L) (branch06704 L)


theorem branch06706 {P : Nat → Prop} (L : Laws P) : AtRow P 3259 4608 :=
  splitThree (r:=3259) (h:=4608) (branch06697 L) (branch06701 L) (branch06705 L)


theorem branch06707 {P : Nat → Prop} (L : Laws P) : AtRow P 955 2304 :=
  splitTwo (r:=955) (h:=2304) (branch06693 L) (branch06706 L)


theorem branch06708 {P : Nat → Prop} (L : Laws P) : AtRow P 2107 41472 :=
  splitThree (r:=2107) (h:=41472) (l06001 L) (l06002 L) (l06003 L)


theorem branch06709 {P : Nat → Prop} (L : Laws P) : AtRow P 15931 41472 :=
  splitThree (r:=15931) (h:=41472) (l06016 L) (l09153 L) (l09154 L)


theorem branch06710 {P : Nat → Prop} (L : Laws P) : AtRow P 29755 41472 :=
  splitThree (r:=29755) (h:=41472) (l09159 L) (l09160 L) (l06019 L)


theorem branch06711 {P : Nat → Prop} (L : Laws P) : AtRow P 2107 13824 :=
  splitThree (r:=2107) (h:=13824) (branch06708 L) (branch06709 L) (branch06710 L)


theorem branch06712 {P : Nat → Prop} (L : Laws P) : AtRow P 6715 41472 :=
  splitThree (r:=6715) (h:=41472) (l09179 L) (l09180 L) (l09181 L)


theorem branch06713 {P : Nat → Prop} (L : Laws P) : AtRow P 20539 41472 :=
  splitThree (r:=20539) (h:=41472) (l09189 L) (l06107 L) (l06108 L)


theorem branch06714 {P : Nat → Prop} (L : Laws P) : AtRow P 34363 41472 :=
  splitThree (r:=34363) (h:=41472) (l06097 L) (l06098 L) (l09178 L)


theorem branch06715 {P : Nat → Prop} (L : Laws P) : AtRow P 6715 13824 :=
  splitThree (r:=6715) (h:=13824) (branch06712 L) (branch06713 L) (branch06714 L)


theorem branch06716 {P : Nat → Prop} (L : Laws P) : AtRow P 11323 41472 :=
  splitThree (r:=11323) (h:=41472) (l05941 L) (l05942 L) (l05943 L)


theorem branch06717 {P : Nat → Prop} (L : Laws P) : AtRow P 25147 41472 :=
  splitThree (r:=25147) (h:=41472) (l05950 L) (l05951 L) (l05952 L)


theorem branch06718 {P : Nat → Prop} (L : Laws P) : AtRow P 38971 41472 :=
  splitThree (r:=38971) (h:=41472) (l09126 L) (l09127 L) (l09128 L)


theorem branch06719 {P : Nat → Prop} (L : Laws P) : AtRow P 11323 13824 :=
  splitThree (r:=11323) (h:=13824) (branch06716 L) (branch06717 L) (branch06718 L)


theorem branch06720 {P : Nat → Prop} (L : Laws P) : AtRow P 2107 4608 :=
  splitThree (r:=2107) (h:=4608) (branch06711 L) (branch06715 L) (branch06719 L)


theorem branch06721 {P : Nat → Prop} (L : Laws P) : AtRow P 4411 41472 :=
  splitThree (r:=4411) (h:=41472) (l05947 L) (l05948 L) (l05949 L)


theorem branch06722 {P : Nat → Prop} (L : Laws P) : AtRow P 18235 41472 :=
  splitThree (r:=18235) (h:=41472) (l09123 L) (l09124 L) (l09125 L)


theorem branch06723 {P : Nat → Prop} (L : Laws P) : AtRow P 32059 41472 :=
  splitThree (r:=32059) (h:=41472) (l05944 L) (l05945 L) (l05946 L)


theorem branch06724 {P : Nat → Prop} (L : Laws P) : AtRow P 4411 13824 :=
  splitThree (r:=4411) (h:=13824) (branch06721 L) (branch06722 L) (branch06723 L)


theorem branch06725 {P : Nat → Prop} (L : Laws P) : AtRow P 9019 41472 :=
  splitThree (r:=9019) (h:=41472) (l09157 L) (l06018 L) (l09158 L)


theorem branch06726 {P : Nat → Prop} (L : Laws P) : AtRow P 22843 41472 :=
  splitThree (r:=22843) (h:=41472) (l06004 L) (l06005 L) (l06006 L)


theorem branch06727 {P : Nat → Prop} (L : Laws P) : AtRow P 36667 41472 :=
  splitThree (r:=36667) (h:=41472) (l09155 L) (l06017 L) (l09156 L)


theorem branch06728 {P : Nat → Prop} (L : Laws P) : AtRow P 9019 13824 :=
  splitThree (r:=9019) (h:=13824) (branch06725 L) (branch06726 L) (branch06727 L)


theorem branch06729 {P : Nat → Prop} (L : Laws P) : AtRow P 13627 41472 :=
  splitThree (r:=13627) (h:=41472) (l06095 L) (l06096 L) (l09177 L)


theorem branch06730 {P : Nat → Prop} (L : Laws P) : AtRow P 27451 41472 :=
  splitThree (r:=27451) (h:=41472) (l09182 L) (l09183 L) (l09184 L)


theorem branch06731 {P : Nat → Prop} (L : Laws P) : AtRow P 41275 41472 :=
  splitThree (r:=41275) (h:=41472) (l06109 L) (l09190 L) (l06110 L)


theorem branch06732 {P : Nat → Prop} (L : Laws P) : AtRow P 13627 13824 :=
  splitThree (r:=13627) (h:=13824) (branch06729 L) (branch06730 L) (branch06731 L)


theorem branch06733 {P : Nat → Prop} (L : Laws P) : AtRow P 4411 4608 :=
  splitThree (r:=4411) (h:=4608) (branch06724 L) (branch06728 L) (branch06732 L)


theorem branch06734 {P : Nat → Prop} (L : Laws P) : AtRow P 2107 2304 :=
  splitTwo (r:=2107) (h:=2304) (branch06720 L) (branch06733 L)


theorem branch06735 {P : Nat → Prop} (L : Laws P) : AtRow P 955 1152 :=
  splitTwo (r:=955) (h:=1152) (branch06707 L) (branch06734 L)


theorem branch06736 {P : Nat → Prop} (L : Laws P) : AtRow P 379 576 :=
  splitTwo (r:=379) (h:=576) (branch06676 L) (branch06735 L)


theorem branch06737 {P : Nat → Prop} (L : Laws P) : AtRow P 91 288 :=
  splitTwo (r:=91) (h:=288) (branch06609 L) (branch06736 L)


theorem branch06738 {P : Nat → Prop} (L : Laws P) : AtRow P 235 576 :=
  splitThree (r:=235) (h:=576) (l00115 L) (l00117 L) (l00116 L)


theorem branch06739 {P : Nat → Prop} (L : Laws P) : AtRow P 3979 41472 :=
  splitThree (r:=3979) (h:=41472) (l09203 L) (l06118 L) (l09204 L)


theorem branch06740 {P : Nat → Prop} (L : Laws P) : AtRow P 24715 41472 :=
  splitThree (r:=24715) (h:=41472) (l09205 L) (l09206 L) (l06119 L)


theorem branch06741 {P : Nat → Prop} (L : Laws P) : AtRow P 3979 20736 :=
  splitTwo (r:=3979) (h:=20736) (branch06739 L) (branch06740 L)


theorem branch06742 {P : Nat → Prop} (L : Laws P) : AtRow P 14347 41472 :=
  splitThree (r:=14347) (h:=41472) (l06120 L) (l06121 L) (l06122 L)


theorem branch06743 {P : Nat → Prop} (L : Laws P) : AtRow P 14347 20736 :=
  splitTwo (r:=14347) (h:=20736) (branch06742 L) (l01194 L)


theorem branch06744 {P : Nat → Prop} (L : Laws P) : AtRow P 3979 10368 :=
  splitTwo (r:=3979) (h:=10368) (branch06741 L) (branch06743 L)


theorem branch06745 {P : Nat → Prop} (L : Laws P) : AtRow P 28171 41472 :=
  splitThree (r:=28171) (h:=41472) (l06123 L) (l06124 L) (l06125 L)


theorem branch06746 {P : Nat → Prop} (L : Laws P) : AtRow P 7435 20736 :=
  splitTwo (r:=7435) (h:=20736) (l01195 L) (branch06745 L)


theorem branch06747 {P : Nat → Prop} (L : Laws P) : AtRow P 17803 41472 :=
  splitThree (r:=17803) (h:=41472) (l06126 L) (l06127 L) (l06128 L)


theorem branch06748 {P : Nat → Prop} (L : Laws P) : AtRow P 38539 41472 :=
  splitThree (r:=38539) (h:=41472) (l06129 L) (l06130 L) (l06131 L)


theorem branch06749 {P : Nat → Prop} (L : Laws P) : AtRow P 17803 20736 :=
  splitTwo (r:=17803) (h:=20736) (branch06747 L) (branch06748 L)


theorem branch06750 {P : Nat → Prop} (L : Laws P) : AtRow P 7435 10368 :=
  splitTwo (r:=7435) (h:=10368) (branch06746 L) (branch06749 L)


theorem branch06751 {P : Nat → Prop} (L : Laws P) : AtRow P 523 3456 :=
  splitThree (r:=523) (h:=3456) (l00297 L) (branch06744 L) (branch06750 L)


theorem branch06752 {P : Nat → Prop} (L : Laws P) : AtRow P 1675 41472 :=
  splitThree (r:=1675) (h:=41472) (l09207 L) (l09208 L) (l06132 L)


theorem branch06753 {P : Nat → Prop} (L : Laws P) : AtRow P 15499 248832 :=
  splitThree (r:=15499) (h:=248832) (l10803 L) (l11079 L) (l10804 L)


theorem branch06754 {P : Nat → Prop} (L : Laws P) : AtRow P 15499 124416 :=
  splitTwo (r:=15499) (h:=124416) (branch06753 L) (l09867 L)


theorem branch06755 {P : Nat → Prop} (L : Laws P) : AtRow P 98443 124416 :=
  splitTwo (r:=98443) (h:=124416) (l09868 L) (l09869 L)


theorem branch06756 {P : Nat → Prop} (L : Laws P) : AtRow P 15499 41472 :=
  splitThree (r:=15499) (h:=41472) (branch06754 L) (l09213 L) (branch06755 L)


theorem branch06757 {P : Nat → Prop} (L : Laws P) : AtRow P 29323 41472 :=
  splitThree (r:=29323) (h:=41472) (l06138 L) (l06139 L) (l06140 L)


theorem branch06758 {P : Nat → Prop} (L : Laws P) : AtRow P 1675 13824 :=
  splitThree (r:=1675) (h:=13824) (branch06752 L) (branch06756 L) (branch06757 L)


theorem branch06759 {P : Nat → Prop} (L : Laws P) : AtRow P 8587 41472 :=
  splitThree (r:=8587) (h:=41472) (l06135 L) (l06136 L) (l06137 L)


theorem branch06760 {P : Nat → Prop} (L : Laws P) : AtRow P 22411 41472 :=
  splitThree (r:=22411) (h:=41472) (l06133 L) (l09209 L) (l09210 L)


theorem branch06761 {P : Nat → Prop} (L : Laws P) : AtRow P 202123 248832 :=
  splitThree (r:=202123) (h:=248832) (l10805 L) (l11080 L) (l10806 L)


theorem branch06762 {P : Nat → Prop} (L : Laws P) : AtRow P 77707 124416 :=
  splitTwo (r:=77707) (h:=124416) (l09870 L) (branch06761 L)


theorem branch06763 {P : Nat → Prop} (L : Laws P) : AtRow P 36235 41472 :=
  splitThree (r:=36235) (h:=41472) (l09214 L) (branch06762 L) (l09215 L)


theorem branch06764 {P : Nat → Prop} (L : Laws P) : AtRow P 8587 13824 :=
  splitThree (r:=8587) (h:=13824) (branch06759 L) (branch06760 L) (branch06763 L)


theorem branch06765 {P : Nat → Prop} (L : Laws P) : AtRow P 1675 6912 :=
  splitTwo (r:=1675) (h:=6912) (branch06758 L) (branch06764 L)


theorem branch06766 {P : Nat → Prop} (L : Laws P) : AtRow P 171019 248832 :=
  splitThree (r:=171019) (h:=248832) (l11077 L) (l11078 L) (l10802 L)


theorem branch06767 {P : Nat → Prop} (L : Laws P) : AtRow P 5131 82944 :=
  splitThree (r:=5131) (h:=82944) (l09862 L) (l09865 L) (branch06766 L)


theorem branch06768 {P : Nat → Prop} (L : Laws P) : AtRow P 46603 82944 :=
  splitThree (r:=46603) (h:=82944) (l09864 L) (l09863 L) (l09866 L)


theorem branch06769 {P : Nat → Prop} (L : Laws P) : AtRow P 5131 41472 :=
  splitTwo (r:=5131) (h:=41472) (branch06767 L) (branch06768 L)


theorem branch06770 {P : Nat → Prop} (L : Laws P) : AtRow P 18955 41472 :=
  splitThree (r:=18955) (h:=41472) (l06141 L) (l06142 L) (l06143 L)


theorem branch06771 {P : Nat → Prop} (L : Laws P) : AtRow P 32779 41472 :=
  splitThree (r:=32779) (h:=41472) (l09211 L) (l09212 L) (l06134 L)


theorem branch06772 {P : Nat → Prop} (L : Laws P) : AtRow P 5131 13824 :=
  splitThree (r:=5131) (h:=13824) (branch06769 L) (branch06770 L) (branch06771 L)


theorem branch06773 {P : Nat → Prop} (L : Laws P) : AtRow P 12043 13824 :=
  splitThree (r:=12043) (h:=13824) (l01196 L) (l01197 L) (l01198 L)


theorem branch06774 {P : Nat → Prop} (L : Laws P) : AtRow P 5131 6912 :=
  splitTwo (r:=5131) (h:=6912) (branch06772 L) (branch06773 L)


theorem branch06775 {P : Nat → Prop} (L : Laws P) : AtRow P 1675 3456 :=
  splitTwo (r:=1675) (h:=3456) (branch06765 L) (branch06774 L)


theorem branch06776 {P : Nat → Prop} (L : Laws P) : AtRow P 2827 13824 :=
  splitThree (r:=2827) (h:=13824) (l01191 L) (l01192 L) (l01193 L)


theorem branch06777 {P : Nat → Prop} (L : Laws P) : AtRow P 9739 41472 :=
  splitThree (r:=9739) (h:=41472) (l06115 L) (l09199 L) (l09200 L)


theorem branch06778 {P : Nat → Prop} (L : Laws P) : AtRow P 1101835 1492992 :=
  splitThree (r:=1101835) (h:=1492992) (l11797 L) (l11798 L) (l11799 L)


theorem branch06779 {P : Nat → Prop} (L : Laws P) : AtRow P 355339 746496 :=
  splitTwo (r:=355339) (h:=746496) (l11485 L) (branch06778 L)


theorem branch06780 {P : Nat → Prop} (L : Laws P) : AtRow P 106507 248832 :=
  splitThree (r:=106507) (h:=248832) (l10789 L) (branch06779 L) (l11071 L)


theorem branch06781 {P : Nat → Prop} (L : Laws P) : AtRow P 106507 124416 :=
  splitTwo (r:=106507) (h:=124416) (branch06780 L) (l09854 L)


theorem branch06782 {P : Nat → Prop} (L : Laws P) : AtRow P 23563 41472 :=
  splitThree (r:=23563) (h:=41472) (l09191 L) (l09192 L) (branch06781 L)


theorem branch06783 {P : Nat → Prop} (L : Laws P) : AtRow P 37387 41472 :=
  splitThree (r:=37387) (h:=41472) (l06112 L) (l06113 L) (l06114 L)


theorem branch06784 {P : Nat → Prop} (L : Laws P) : AtRow P 9739 13824 :=
  splitThree (r:=9739) (h:=13824) (branch06777 L) (branch06782 L) (branch06783 L)


theorem branch06785 {P : Nat → Prop} (L : Laws P) : AtRow P 2827 6912 :=
  splitTwo (r:=2827) (h:=6912) (branch06776 L) (branch06784 L)


theorem branch06786 {P : Nat → Prop} (L : Laws P) : AtRow P 6283 41472 :=
  splitThree (r:=6283) (h:=41472) (l06111 L) (l09194 L) (l09195 L)


theorem branch06787 {P : Nat → Prop} (L : Laws P) : AtRow P 61579 248832 :=
  splitThree (r:=61579) (h:=248832) (l11074 L) (l10799 L) (l10800 L)


theorem branch06788 {P : Nat → Prop} (L : Laws P) : AtRow P 61579 124416 :=
  splitTwo (r:=61579) (h:=124416) (branch06787 L) (l09860 L)


theorem branch06789 {P : Nat → Prop} (L : Laws P) : AtRow P 20107 41472 :=
  splitThree (r:=20107) (h:=41472) (l09201 L) (branch06788 L) (l06116 L)


theorem branch06790 {P : Nat → Prop} (L : Laws P) : AtRow P 33931 124416 :=
  splitTwo (r:=33931) (h:=124416) (l09856 L) (l09857 L)


theorem branch06791 {P : Nat → Prop} (L : Laws P) : AtRow P 75403 124416 :=
  splitTwo (r:=75403) (h:=124416) (l09858 L) (l09859 L)


theorem branch06792 {P : Nat → Prop} (L : Laws P) : AtRow P 33931 41472 :=
  splitThree (r:=33931) (h:=41472) (branch06790 L) (branch06791 L) (l09193 L)


theorem branch06793 {P : Nat → Prop} (L : Laws P) : AtRow P 6283 13824 :=
  splitThree (r:=6283) (h:=13824) (branch06786 L) (branch06789 L) (branch06792 L)


theorem branch06794 {P : Nat → Prop} (L : Laws P) : AtRow P 13195 248832 :=
  splitThree (r:=13195) (h:=248832) (l11072 L) (l10790 L) (l10791 L)


theorem branch06795 {P : Nat → Prop} (L : Laws P) : AtRow P 344971 746496 :=
  splitTwo (r:=344971) (h:=746496) (l11487 L) (l11488 L)


theorem branch06796 {P : Nat → Prop} (L : Laws P) : AtRow P 593803 746496 :=
  splitTwo (r:=593803) (h:=746496) (l11489 L) (l11490 L)


theorem branch06797 {P : Nat → Prop} (L : Laws P) : AtRow P 96139 248832 :=
  splitThree (r:=96139) (h:=248832) (l10797 L) (branch06795 L) (branch06796 L)


theorem branch06798 {P : Nat → Prop} (L : Laws P) : AtRow P 676747 1492992 :=
  splitThree (r:=676747) (h:=1492992) (l11800 L) (l11801 L) (l11802 L)


theorem branch06799 {P : Nat → Prop} (L : Laws P) : AtRow P 676747 746496 :=
  splitTwo (r:=676747) (h:=746496) (branch06798 L) (l11486 L)


theorem branch06800 {P : Nat → Prop} (L : Laws P) : AtRow P 179083 248832 :=
  splitThree (r:=179083) (h:=248832) (l10795 L) (l10796 L) (branch06799 L)


theorem branch06801 {P : Nat → Prop} (L : Laws P) : AtRow P 13195 82944 :=
  splitThree (r:=13195) (h:=82944) (branch06794 L) (branch06797 L) (branch06800 L)


theorem branch06802 {P : Nat → Prop} (L : Laws P) : AtRow P 137611 248832 :=
  splitThree (r:=137611) (h:=248832) (l10792 L) (l10793 L) (l10794 L)


theorem branch06803 {P : Nat → Prop} (L : Laws P) : AtRow P 220555 1492992 :=
  splitThree (r:=220555) (h:=1492992) (l11882 L) (l11803 L) (l11883 L)


theorem branch06804 {P : Nat → Prop} (L : Laws P) : AtRow P 220555 746496 :=
  splitTwo (r:=220555) (h:=746496) (branch06803 L) (l11491 L)


theorem branch06805 {P : Nat → Prop} (L : Laws P) : AtRow P 220555 248832 :=
  splitThree (r:=220555) (h:=248832) (branch06804 L) (l10798 L) (l11073 L)


theorem branch06806 {P : Nat → Prop} (L : Laws P) : AtRow P 54667 82944 :=
  splitThree (r:=54667) (h:=82944) (l09855 L) (branch06802 L) (branch06805 L)


theorem branch06807 {P : Nat → Prop} (L : Laws P) : AtRow P 13195 41472 :=
  splitTwo (r:=13195) (h:=41472) (branch06801 L) (branch06806 L)


theorem branch06808 {P : Nat → Prop} (L : Laws P) : AtRow P 27019 41472 :=
  splitThree (r:=27019) (h:=41472) (l09196 L) (l09197 L) (l09198 L)


theorem branch06809 {P : Nat → Prop} (L : Laws P) : AtRow P 123787 248832 :=
  splitThree (r:=123787) (h:=248832) (l10801 L) (l11075 L) (l11076 L)


theorem branch06810 {P : Nat → Prop} (L : Laws P) : AtRow P 123787 124416 :=
  splitTwo (r:=123787) (h:=124416) (branch06809 L) (l09861 L)


theorem branch06811 {P : Nat → Prop} (L : Laws P) : AtRow P 40843 41472 :=
  splitThree (r:=40843) (h:=41472) (l06117 L) (l09202 L) (branch06810 L)


theorem branch06812 {P : Nat → Prop} (L : Laws P) : AtRow P 13195 13824 :=
  splitThree (r:=13195) (h:=13824) (branch06807 L) (branch06808 L) (branch06811 L)


theorem branch06813 {P : Nat → Prop} (L : Laws P) : AtRow P 6283 6912 :=
  splitTwo (r:=6283) (h:=6912) (branch06793 L) (branch06812 L)


theorem branch06814 {P : Nat → Prop} (L : Laws P) : AtRow P 2827 3456 :=
  splitTwo (r:=2827) (h:=3456) (branch06785 L) (branch06813 L)


theorem branch06815 {P : Nat → Prop} (L : Laws P) : AtRow P 523 1152 :=
  splitThree (r:=523) (h:=1152) (branch06751 L) (branch06775 L) (branch06814 L)


theorem branch06816 {P : Nat → Prop} (L : Laws P) : AtRow P 1099 6912 :=
  splitThree (r:=1099) (h:=6912) (l00659 L) (l00663 L) (l00662 L)


theorem branch06817 {P : Nat → Prop} (L : Laws P) : AtRow P 4555 6912 :=
  splitThree (r:=4555) (h:=6912) (l00661 L) (l00660 L) (l00664 L)


theorem branch06818 {P : Nat → Prop} (L : Laws P) : AtRow P 1099 3456 :=
  splitTwo (r:=1099) (h:=3456) (branch06816 L) (branch06817 L)


theorem branch06819 {P : Nat → Prop} (L : Laws P) : AtRow P 2251 10368 :=
  splitTwo (r:=2251) (h:=10368) (l00665 L) (l00666 L)


theorem branch06820 {P : Nat → Prop} (L : Laws P) : AtRow P 9163 10368 :=
  splitTwo (r:=9163) (h:=10368) (l00667 L) (l00668 L)


theorem branch06821 {P : Nat → Prop} (L : Laws P) : AtRow P 2251 3456 :=
  splitThree (r:=2251) (h:=3456) (branch06819 L) (l00298 L) (branch06820 L)


theorem branch06822 {P : Nat → Prop} (L : Laws P) : AtRow P 3403 6912 :=
  splitThree (r:=3403) (h:=6912) (l00669 L) (l00673 L) (l00672 L)


theorem branch06823 {P : Nat → Prop} (L : Laws P) : AtRow P 6859 6912 :=
  splitThree (r:=6859) (h:=6912) (l00671 L) (l00670 L) (l00674 L)


theorem branch06824 {P : Nat → Prop} (L : Laws P) : AtRow P 3403 3456 :=
  splitTwo (r:=3403) (h:=3456) (branch06822 L) (branch06823 L)


theorem branch06825 {P : Nat → Prop} (L : Laws P) : AtRow P 1099 1152 :=
  splitThree (r:=1099) (h:=1152) (branch06818 L) (branch06821 L) (branch06824 L)


theorem branch06826 {P : Nat → Prop} (L : Laws P) : AtRow P 523 576 :=
  splitTwo (r:=523) (h:=576) (branch06815 L) (branch06825 L)


theorem branch06827 {P : Nat → Prop} (L : Laws P) : AtRow P 235 288 :=
  splitTwo (r:=235) (h:=288) (branch06738 L) (branch06826 L)


theorem branch06828 {P : Nat → Prop} (L : Laws P) : AtRow P 91 144 :=
  splitTwo (r:=91) (h:=144) (branch06737 L) (branch06827 L)


theorem branch06829 {P : Nat → Prop} (L : Laws P) : AtRow P 19 72 :=
  splitTwo (r:=19) (h:=72) (l00016 L) (branch06828 L)


theorem branch06830 {P : Nat → Prop} (L : Laws P) : AtRow P 139 41472 :=
  splitThree (r:=139) (h:=41472) (l06144 L) (l06145 L) (l06146 L)


theorem branch06831 {P : Nat → Prop} (L : Laws P) : AtRow P 13963 124416 :=
  splitTwo (r:=13963) (h:=124416) (l09871 L) (l09872 L)


theorem branch06832 {P : Nat → Prop} (L : Laws P) : AtRow P 96907 124416 :=
  splitTwo (r:=96907) (h:=124416) (l09873 L) (l09874 L)


theorem branch06833 {P : Nat → Prop} (L : Laws P) : AtRow P 13963 41472 :=
  splitThree (r:=13963) (h:=41472) (branch06831 L) (l09218 L) (branch06832 L)


theorem branch06834 {P : Nat → Prop} (L : Laws P) : AtRow P 27787 41472 :=
  splitThree (r:=27787) (h:=41472) (l09224 L) (l09225 L) (l09226 L)


theorem branch06835 {P : Nat → Prop} (L : Laws P) : AtRow P 139 13824 :=
  splitThree (r:=139) (h:=13824) (branch06830 L) (branch06833 L) (branch06834 L)


theorem branch06836 {P : Nat → Prop} (L : Laws P) : AtRow P 7051 41472 :=
  splitThree (r:=7051) (h:=41472) (l09221 L) (l09222 L) (l09223 L)


theorem branch06837 {P : Nat → Prop} (L : Laws P) : AtRow P 20875 41472 :=
  splitThree (r:=20875) (h:=41472) (l06147 L) (l06148 L) (l06149 L)


theorem branch06838 {P : Nat → Prop} (L : Laws P) : AtRow P 200587 248832 :=
  splitThree (r:=200587) (h:=248832) (l10807 L) (l10808 L) (l10809 L)


theorem branch06839 {P : Nat → Prop} (L : Laws P) : AtRow P 76171 124416 :=
  splitTwo (r:=76171) (h:=124416) (l09875 L) (branch06838 L)


theorem branch06840 {P : Nat → Prop} (L : Laws P) : AtRow P 34699 41472 :=
  splitThree (r:=34699) (h:=41472) (l09219 L) (branch06839 L) (l09220 L)


theorem branch06841 {P : Nat → Prop} (L : Laws P) : AtRow P 7051 13824 :=
  splitThree (r:=7051) (h:=13824) (branch06836 L) (branch06837 L) (branch06840 L)


theorem branch06842 {P : Nat → Prop} (L : Laws P) : AtRow P 139 6912 :=
  splitTwo (r:=139) (h:=6912) (branch06835 L) (branch06841 L)


theorem branch06843 {P : Nat → Prop} (L : Laws P) : AtRow P 3595 41472 :=
  splitThree (r:=3595) (h:=41472) (l06153 L) (l09216 L) (l09217 L)


theorem branch06844 {P : Nat → Prop} (L : Laws P) : AtRow P 17419 41472 :=
  splitThree (r:=17419) (h:=41472) (l06154 L) (l06155 L) (l06156 L)


theorem branch06845 {P : Nat → Prop} (L : Laws P) : AtRow P 31243 41472 :=
  splitThree (r:=31243) (h:=41472) (l06150 L) (l06151 L) (l06152 L)


theorem branch06846 {P : Nat → Prop} (L : Laws P) : AtRow P 3595 13824 :=
  splitThree (r:=3595) (h:=13824) (branch06843 L) (branch06844 L) (branch06845 L)


theorem branch06847 {P : Nat → Prop} (L : Laws P) : AtRow P 10507 13824 :=
  splitThree (r:=10507) (h:=13824) (l01199 L) (l01200 L) (l01201 L)


theorem branch06848 {P : Nat → Prop} (L : Laws P) : AtRow P 3595 6912 :=
  splitTwo (r:=3595) (h:=6912) (branch06846 L) (branch06847 L)


theorem branch06849 {P : Nat → Prop} (L : Laws P) : AtRow P 139 3456 :=
  splitTwo (r:=139) (h:=3456) (branch06842 L) (branch06848 L)


theorem branch06850 {P : Nat → Prop} (L : Laws P) : AtRow P 104971 248832 :=
  splitThree (r:=104971) (h:=248832) (l11081 L) (l11082 L) (l11083 L)


theorem branch06851 {P : Nat → Prop} (L : Laws P) : AtRow P 229387 248832 :=
  splitThree (r:=229387) (h:=248832) (l11084 L) (l11085 L) (l11086 L)


theorem branch06852 {P : Nat → Prop} (L : Laws P) : AtRow P 104971 124416 :=
  splitTwo (r:=104971) (h:=124416) (branch06850 L) (branch06851 L)


theorem branch06853 {P : Nat → Prop} (L : Laws P) : AtRow P 22027 41472 :=
  splitThree (r:=22027) (h:=41472) (l06157 L) (l06158 L) (branch06852 L)


theorem branch06854 {P : Nat → Prop} (L : Laws P) : AtRow P 1291 20736 :=
  splitTwo (r:=1291) (h:=20736) (l01202 L) (branch06853 L)


theorem branch06855 {P : Nat → Prop} (L : Laws P) : AtRow P 11659 41472 :=
  splitThree (r:=11659) (h:=41472) (l06159 L) (l06160 L) (l06161 L)


theorem branch06856 {P : Nat → Prop} (L : Laws P) : AtRow P 32395 41472 :=
  splitThree (r:=32395) (h:=41472) (l06162 L) (l06163 L) (l06164 L)


theorem branch06857 {P : Nat → Prop} (L : Laws P) : AtRow P 11659 20736 :=
  splitTwo (r:=11659) (h:=20736) (branch06855 L) (branch06856 L)


theorem branch06858 {P : Nat → Prop} (L : Laws P) : AtRow P 1291 10368 :=
  splitTwo (r:=1291) (h:=10368) (branch06854 L) (branch06857 L)


theorem branch06859 {P : Nat → Prop} (L : Laws P) : AtRow P 4747 41472 :=
  splitThree (r:=4747) (h:=41472) (l06165 L) (l06166 L) (l06167 L)


theorem branch06860 {P : Nat → Prop} (L : Laws P) : AtRow P 25483 41472 :=
  splitThree (r:=25483) (h:=41472) (l06168 L) (l06169 L) (l06170 L)


theorem branch06861 {P : Nat → Prop} (L : Laws P) : AtRow P 4747 20736 :=
  splitTwo (r:=4747) (h:=20736) (branch06859 L) (branch06860 L)


theorem branch06862 {P : Nat → Prop} (L : Laws P) : AtRow P 35851 41472 :=
  splitThree (r:=35851) (h:=41472) (l06171 L) (l06172 L) (l06173 L)


theorem branch06863 {P : Nat → Prop} (L : Laws P) : AtRow P 15115 20736 :=
  splitTwo (r:=15115) (h:=20736) (l01203 L) (branch06862 L)


theorem branch06864 {P : Nat → Prop} (L : Laws P) : AtRow P 4747 10368 :=
  splitTwo (r:=4747) (h:=10368) (branch06861 L) (branch06863 L)


theorem branch06865 {P : Nat → Prop} (L : Laws P) : AtRow P 1291 3456 :=
  splitThree (r:=1291) (h:=3456) (branch06858 L) (branch06864 L) (l00279 L)


theorem branch06866 {P : Nat → Prop} (L : Laws P) : AtRow P 43915 248832 :=
  splitThree (r:=43915) (h:=248832) (l10810 L) (l10811 L) (l11087 L)


theorem branch06867 {P : Nat → Prop} (L : Laws P) : AtRow P 43915 124416 :=
  splitTwo (r:=43915) (h:=124416) (branch06866 L) (l09876 L)


theorem branch06868 {P : Nat → Prop} (L : Laws P) : AtRow P 85387 124416 :=
  splitTwo (r:=85387) (h:=124416) (l09877 L) (l09878 L)


theorem branch06869 {P : Nat → Prop} (L : Laws P) : AtRow P 2443 41472 :=
  splitThree (r:=2443) (h:=41472) (l06174 L) (branch06867 L) (branch06868 L)


theorem branch06870 {P : Nat → Prop} (L : Laws P) : AtRow P 16267 41472 :=
  splitThree (r:=16267) (h:=41472) (l06181 L) (l09228 L) (l09229 L)


theorem branch06871 {P : Nat → Prop} (L : Laws P) : AtRow P 30091 41472 :=
  splitThree (r:=30091) (h:=41472) (l09234 L) (l01533 L) (l09235 L)


theorem branch06872 {P : Nat → Prop} (L : Laws P) : AtRow P 2443 13824 :=
  splitThree (r:=2443) (h:=13824) (branch06869 L) (branch06870 L) (branch06871 L)


theorem branch06873 {P : Nat → Prop} (L : Laws P) : AtRow P 9355 41472 :=
  splitThree (r:=9355) (h:=41472) (l01532 L) (l09232 L) (l09233 L)


theorem branch06874 {P : Nat → Prop} (L : Laws P) : AtRow P 23179 124416 :=
  splitTwo (r:=23179) (h:=124416) (l09879 L) (l09880 L)


theorem branch06875 {P : Nat → Prop} (L : Laws P) : AtRow P 106123 124416 :=
  splitTwo (r:=106123) (h:=124416) (l09881 L) (l09882 L)


theorem branch06876 {P : Nat → Prop} (L : Laws P) : AtRow P 23179 41472 :=
  splitThree (r:=23179) (h:=41472) (branch06874 L) (l06175 L) (branch06875 L)


theorem branch06877 {P : Nat → Prop} (L : Laws P) : AtRow P 37003 41472 :=
  splitThree (r:=37003) (h:=41472) (l09230 L) (l06182 L) (l09231 L)


theorem branch06878 {P : Nat → Prop} (L : Laws P) : AtRow P 9355 13824 :=
  splitThree (r:=9355) (h:=13824) (branch06873 L) (branch06876 L) (branch06877 L)


theorem branch06879 {P : Nat → Prop} (L : Laws P) : AtRow P 2443 6912 :=
  splitTwo (r:=2443) (h:=6912) (branch06872 L) (branch06878 L)


theorem branch06880 {P : Nat → Prop} (L : Laws P) : AtRow P 5899 13824 :=
  splitThree (r:=5899) (h:=13824) (l01205 L) (l01206 L) (l01204 L)


theorem branch06881 {P : Nat → Prop} (L : Laws P) : AtRow P 12811 41472 :=
  splitThree (r:=12811) (h:=41472) (l06176 L) (l09227 L) (l06177 L)


theorem branch06882 {P : Nat → Prop} (L : Laws P) : AtRow P 26635 41472 :=
  splitThree (r:=26635) (h:=41472) (l06178 L) (l06179 L) (l06180 L)


theorem branch06883 {P : Nat → Prop} (L : Laws P) : AtRow P 12811 13824 :=
  splitThree (r:=12811) (h:=13824) (branch06881 L) (branch06882 L) (l01207 L)


theorem branch06884 {P : Nat → Prop} (L : Laws P) : AtRow P 5899 6912 :=
  splitTwo (r:=5899) (h:=6912) (branch06880 L) (branch06883 L)


theorem branch06885 {P : Nat → Prop} (L : Laws P) : AtRow P 2443 3456 :=
  splitTwo (r:=2443) (h:=3456) (branch06879 L) (branch06884 L)


theorem branch06886 {P : Nat → Prop} (L : Laws P) : AtRow P 139 1152 :=
  splitThree (r:=139) (h:=1152) (branch06849 L) (branch06865 L) (branch06885 L)


theorem branch06887 {P : Nat → Prop} (L : Laws P) : AtRow P 715 6912 :=
  splitThree (r:=715) (h:=6912) (l00685 L) (l00689 L) (l00688 L)


theorem branch06888 {P : Nat → Prop} (L : Laws P) : AtRow P 4171 6912 :=
  splitThree (r:=4171) (h:=6912) (l00687 L) (l00686 L) (l00690 L)


theorem branch06889 {P : Nat → Prop} (L : Laws P) : AtRow P 715 3456 :=
  splitTwo (r:=715) (h:=3456) (branch06887 L) (branch06888 L)


theorem branch06890 {P : Nat → Prop} (L : Laws P) : AtRow P 1867 6912 :=
  splitThree (r:=1867) (h:=6912) (l00675 L) (l00679 L) (l00678 L)


theorem branch06891 {P : Nat → Prop} (L : Laws P) : AtRow P 5323 6912 :=
  splitThree (r:=5323) (h:=6912) (l00677 L) (l00676 L) (l00680 L)


theorem branch06892 {P : Nat → Prop} (L : Laws P) : AtRow P 1867 3456 :=
  splitTwo (r:=1867) (h:=3456) (branch06890 L) (branch06891 L)


theorem branch06893 {P : Nat → Prop} (L : Laws P) : AtRow P 6475 10368 :=
  splitTwo (r:=6475) (h:=10368) (l00681 L) (l00682 L)


theorem branch06894 {P : Nat → Prop} (L : Laws P) : AtRow P 9931 10368 :=
  splitTwo (r:=9931) (h:=10368) (l00683 L) (l00684 L)


theorem branch06895 {P : Nat → Prop} (L : Laws P) : AtRow P 3019 3456 :=
  splitThree (r:=3019) (h:=3456) (l00280 L) (branch06893 L) (branch06894 L)


theorem branch06896 {P : Nat → Prop} (L : Laws P) : AtRow P 715 1152 :=
  splitThree (r:=715) (h:=1152) (branch06889 L) (branch06892 L) (branch06895 L)


theorem branch06897 {P : Nat → Prop} (L : Laws P) : AtRow P 139 576 :=
  splitTwo (r:=139) (h:=576) (branch06886 L) (branch06896 L)


theorem branch06898 {P : Nat → Prop} (L : Laws P) : AtRow P 427 576 :=
  splitThree (r:=427) (h:=576) (l00119 L) (l00118 L) (l00120 L)


theorem branch06899 {P : Nat → Prop} (L : Laws P) : AtRow P 139 288 :=
  splitTwo (r:=139) (h:=288) (branch06897 L) (branch06898 L)


theorem branch06900 {P : Nat → Prop} (L : Laws P) : AtRow P 1435 13824 :=
  splitThree (r:=1435) (h:=13824) (l01214 L) (l01215 L) (l01216 L)


theorem branch06901 {P : Nat → Prop} (L : Laws P) : AtRow P 8347 41472 :=
  splitThree (r:=8347) (h:=41472) (l06288 L) (l06289 L) (l06290 L)


theorem branch06902 {P : Nat → Prop} (L : Laws P) : AtRow P 22171 41472 :=
  splitThree (r:=22171) (h:=41472) (l06270 L) (l06271 L) (l06272 L)


theorem branch06903 {P : Nat → Prop} (L : Laws P) : AtRow P 35995 41472 :=
  splitThree (r:=35995) (h:=41472) (l06285 L) (l06286 L) (l06287 L)


theorem branch06904 {P : Nat → Prop} (L : Laws P) : AtRow P 8347 13824 :=
  splitThree (r:=8347) (h:=13824) (branch06901 L) (branch06902 L) (branch06903 L)


theorem branch06905 {P : Nat → Prop} (L : Laws P) : AtRow P 1435 6912 :=
  splitTwo (r:=1435) (h:=6912) (branch06900 L) (branch06904 L)


theorem branch06906 {P : Nat → Prop} (L : Laws P) : AtRow P 4891 41472 :=
  splitThree (r:=4891) (h:=41472) (l06279 L) (l06280 L) (l06281 L)


theorem branch06907 {P : Nat → Prop} (L : Laws P) : AtRow P 18715 41472 :=
  splitThree (r:=18715) (h:=41472) (l06291 L) (l06292 L) (l06293 L)


theorem branch06908 {P : Nat → Prop} (L : Laws P) : AtRow P 32539 41472 :=
  splitThree (r:=32539) (h:=41472) (l06276 L) (l06277 L) (l06278 L)


theorem branch06909 {P : Nat → Prop} (L : Laws P) : AtRow P 4891 13824 :=
  splitThree (r:=4891) (h:=13824) (branch06906 L) (branch06907 L) (branch06908 L)


theorem branch06910 {P : Nat → Prop} (L : Laws P) : AtRow P 11803 41472 :=
  splitThree (r:=11803) (h:=41472) (l06273 L) (l06274 L) (l06275 L)


theorem branch06911 {P : Nat → Prop} (L : Laws P) : AtRow P 25627 41472 :=
  splitThree (r:=25627) (h:=41472) (l06282 L) (l06283 L) (l06284 L)


theorem branch06912 {P : Nat → Prop} (L : Laws P) : AtRow P 39451 41472 :=
  splitThree (r:=39451) (h:=41472) (l06294 L) (l06295 L) (l06296 L)


theorem branch06913 {P : Nat → Prop} (L : Laws P) : AtRow P 11803 13824 :=
  splitThree (r:=11803) (h:=13824) (branch06910 L) (branch06911 L) (branch06912 L)


theorem branch06914 {P : Nat → Prop} (L : Laws P) : AtRow P 4891 6912 :=
  splitTwo (r:=4891) (h:=6912) (branch06909 L) (branch06913 L)


theorem branch06915 {P : Nat → Prop} (L : Laws P) : AtRow P 1435 3456 :=
  splitTwo (r:=1435) (h:=3456) (branch06905 L) (branch06914 L)


theorem branch06916 {P : Nat → Prop} (L : Laws P) : AtRow P 2587 41472 :=
  splitThree (r:=2587) (h:=41472) (l06297 L) (l06298 L) (l06299 L)


theorem branch06917 {P : Nat → Prop} (L : Laws P) : AtRow P 23323 41472 :=
  splitThree (r:=23323) (h:=41472) (l06300 L) (l06301 L) (l06302 L)


theorem branch06918 {P : Nat → Prop} (L : Laws P) : AtRow P 2587 20736 :=
  splitTwo (r:=2587) (h:=20736) (branch06916 L) (branch06917 L)


theorem branch06919 {P : Nat → Prop} (L : Laws P) : AtRow P 12955 41472 :=
  splitThree (r:=12955) (h:=41472) (l06303 L) (l06304 L) (l06305 L)


theorem branch06920 {P : Nat → Prop} (L : Laws P) : AtRow P 12955 20736 :=
  splitTwo (r:=12955) (h:=20736) (branch06919 L) (l01217 L)


theorem branch06921 {P : Nat → Prop} (L : Laws P) : AtRow P 2587 10368 :=
  splitTwo (r:=2587) (h:=10368) (branch06918 L) (branch06920 L)


theorem branch06922 {P : Nat → Prop} (L : Laws P) : AtRow P 26779 41472 :=
  splitThree (r:=26779) (h:=41472) (l06306 L) (l06307 L) (l01537 L)


theorem branch06923 {P : Nat → Prop} (L : Laws P) : AtRow P 6043 20736 :=
  splitTwo (r:=6043) (h:=20736) (l01218 L) (branch06922 L)


theorem branch06924 {P : Nat → Prop} (L : Laws P) : AtRow P 16411 41472 :=
  splitThree (r:=16411) (h:=41472) (l06308 L) (l01538 L) (l06309 L)


theorem branch06925 {P : Nat → Prop} (L : Laws P) : AtRow P 37147 41472 :=
  splitThree (r:=37147) (h:=41472) (l06310 L) (l06311 L) (l01539 L)


theorem branch06926 {P : Nat → Prop} (L : Laws P) : AtRow P 16411 20736 :=
  splitTwo (r:=16411) (h:=20736) (branch06924 L) (branch06925 L)


theorem branch06927 {P : Nat → Prop} (L : Laws P) : AtRow P 6043 10368 :=
  splitTwo (r:=6043) (h:=10368) (branch06923 L) (branch06926 L)


theorem branch06928 {P : Nat → Prop} (L : Laws P) : AtRow P 2587 3456 :=
  splitThree (r:=2587) (h:=3456) (branch06921 L) (branch06927 L) (l00281 L)


theorem branch06929 {P : Nat → Prop} (L : Laws P) : AtRow P 283 1152 :=
  splitThree (r:=283) (h:=1152) (l00195 L) (branch06915 L) (branch06928 L)


theorem branch06930 {P : Nat → Prop} (L : Laws P) : AtRow P 859 1152 :=
  splitThree (r:=859) (h:=1152) (l00198 L) (l00196 L) (l00197 L)


theorem branch06931 {P : Nat → Prop} (L : Laws P) : AtRow P 283 576 :=
  splitTwo (r:=283) (h:=576) (branch06929 L) (branch06930 L)


theorem branch06932 {P : Nat → Prop} (L : Laws P) : AtRow P 124987 248832 :=
  splitThree (r:=124987) (h:=248832) (l10815 L) (l10816 L) (l10817 L)


theorem branch06933 {P : Nat → Prop} (L : Laws P) : AtRow P 571 124416 :=
  splitTwo (r:=571) (h:=124416) (l09886 L) (branch06932 L)


theorem branch06934 {P : Nat → Prop} (L : Laws P) : AtRow P 207931 1492992 :=
  splitThree (r:=207931) (h:=1492992) (l11807 L) (l11884 L) (l11808 L)


theorem branch06935 {P : Nat → Prop} (L : Laws P) : AtRow P 705595 1492992 :=
  splitThree (r:=705595) (h:=1492992) (l11814 L) (l11815 L) (l11816 L)


theorem branch06936 {P : Nat → Prop} (L : Laws P) : AtRow P 207931 497664 :=
  splitThree (r:=207931) (h:=497664) (branch06934 L) (branch06935 L) (l11501 L)


theorem branch06937 {P : Nat → Prop} (L : Laws P) : AtRow P 456763 1492992 :=
  splitThree (r:=456763) (h:=1492992) (l11811 L) (l11812 L) (l11813 L)


theorem branch06938 {P : Nat → Prop} (L : Laws P) : AtRow P 3940411 4478976 :=
  splitTwo (r:=3940411) (h:=4478976) (l11953 L) (l11954 L)


theorem branch06939 {P : Nat → Prop} (L : Laws P) : AtRow P 954427 1492992 :=
  splitThree (r:=954427) (h:=1492992) (l11809 L) (l11810 L) (branch06938 L)


theorem branch06940 {P : Nat → Prop} (L : Laws P) : AtRow P 1452091 1492992 :=
  splitThree (r:=1452091) (h:=1492992) (l11817 L) (l11818 L) (l11819 L)


theorem branch06941 {P : Nat → Prop} (L : Laws P) : AtRow P 456763 497664 :=
  splitThree (r:=456763) (h:=497664) (branch06937 L) (branch06939 L) (branch06940 L)


theorem branch06942 {P : Nat → Prop} (L : Laws P) : AtRow P 207931 248832 :=
  splitTwo (r:=207931) (h:=248832) (branch06936 L) (branch06941 L)


theorem branch06943 {P : Nat → Prop} (L : Laws P) : AtRow P 83515 124416 :=
  splitTwo (r:=83515) (h:=124416) (l09887 L) (branch06942 L)


theorem branch06944 {P : Nat → Prop} (L : Laws P) : AtRow P 571 41472 :=
  splitThree (r:=571) (h:=41472) (branch06933 L) (l06229 L) (branch06943 L)


theorem branch06945 {P : Nat → Prop} (L : Laws P) : AtRow P 10880059 53747712 :=
  splitTwo (r:=10880059) (h:=53747712) (l12160 L) (l12161 L)


theorem branch06946 {P : Nat → Prop} (L : Laws P) : AtRow P 10880059 26873856 :=
  splitTwo (r:=10880059) (h:=26873856) (branch06945 L) (l12101 L)


theorem branch06947 {P : Nat → Prop} (L : Laws P) : AtRow P 46711867 53747712 :=
  splitTwo (r:=46711867) (h:=53747712) (l12162 L) (l12163 L)


theorem branch06948 {P : Nat → Prop} (L : Laws P) : AtRow P 19838011 26873856 :=
  splitTwo (r:=19838011) (h:=26873856) (l12102 L) (branch06947 L)


theorem branch06949 {P : Nat → Prop} (L : Laws P) : AtRow P 1922107 8957952 :=
  splitThree (r:=1922107) (h:=8957952) (l12055 L) (branch06946 L) (branch06948 L)


theorem branch06950 {P : Nat → Prop} (L : Laws P) : AtRow P 1922107 4478976 :=
  splitTwo (r:=1922107) (h:=4478976) (branch06949 L) (l11955 L)


theorem branch06951 {P : Nat → Prop} (L : Laws P) : AtRow P 429115 1492992 :=
  splitThree (r:=429115) (h:=1492992) (l11832 L) (branch06950 L) (l11833 L)


theorem branch06952 {P : Nat → Prop} (L : Laws P) : AtRow P 4161595 4478976 :=
  splitTwo (r:=4161595) (h:=4478976) (l11956 L) (l11957 L)


theorem branch06953 {P : Nat → Prop} (L : Laws P) : AtRow P 1175611 1492992 :=
  splitThree (r:=1175611) (h:=1492992) (l11834 L) (l11835 L) (branch06952 L)


theorem branch06954 {P : Nat → Prop} (L : Laws P) : AtRow P 429115 746496 :=
  splitTwo (r:=429115) (h:=746496) (branch06951 L) (branch06953 L)


theorem branch06955 {P : Nat → Prop} (L : Laws P) : AtRow P 677947 1492992 :=
  splitThree (r:=677947) (h:=1492992) (l11836 L) (l11837 L) (l11838 L)


theorem branch06956 {P : Nat → Prop} (L : Laws P) : AtRow P 1424443 1492992 :=
  splitThree (r:=1424443) (h:=1492992) (l11839 L) (l11840 L) (l11841 L)


theorem branch06957 {P : Nat → Prop} (L : Laws P) : AtRow P 677947 746496 :=
  splitTwo (r:=677947) (h:=746496) (branch06955 L) (branch06956 L)


theorem branch06958 {P : Nat → Prop} (L : Laws P) : AtRow P 180283 248832 :=
  splitThree (r:=180283) (h:=248832) (l10821 L) (branch06954 L) (branch06957 L)


theorem branch06959 {P : Nat → Prop} (L : Laws P) : AtRow P 55867 124416 :=
  splitTwo (r:=55867) (h:=124416) (l09890 L) (branch06958 L)


theorem branch06960 {P : Nat → Prop} (L : Laws P) : AtRow P 1092667 2985984 :=
  splitThree (r:=1092667) (h:=2985984) (l11958 L) (l11960 L) (l11959 L)


theorem branch06961 {P : Nat → Prop} (L : Laws P) : AtRow P 2585659 8957952 :=
  splitThree (r:=2585659) (h:=8957952) (l12058 L) (l12059 L) (l12060 L)


theorem branch06962 {P : Nat → Prop} (L : Laws P) : AtRow P 41403451 53747712 :=
  splitTwo (r:=41403451) (h:=53747712) (l12164 L) (l12165 L)


theorem branch06963 {P : Nat → Prop} (L : Laws P) : AtRow P 14529595 26873856 :=
  splitTwo (r:=14529595) (h:=26873856) (l12103 L) (branch06962 L)


theorem branch06964 {P : Nat → Prop} (L : Laws P) : AtRow P 5571643 8957952 :=
  splitThree (r:=5571643) (h:=8957952) (l12056 L) (branch06963 L) (l12057 L)


theorem branch06965 {P : Nat → Prop} (L : Laws P) : AtRow P 17515579 53747712 :=
  splitTwo (r:=17515579) (h:=53747712) (l12166 L) (l12167 L)


theorem branch06966 {P : Nat → Prop} (L : Laws P) : AtRow P 17515579 26873856 :=
  splitTwo (r:=17515579) (h:=26873856) (branch06965 L) (l12104 L)


theorem branch06967 {P : Nat → Prop} (L : Laws P) : AtRow P 8557627 8957952 :=
  splitThree (r:=8557627) (h:=8957952) (l12061 L) (branch06966 L) (l12062 L)


theorem branch06968 {P : Nat → Prop} (L : Laws P) : AtRow P 2585659 2985984 :=
  splitThree (r:=2585659) (h:=2985984) (branch06961 L) (branch06964 L) (branch06967 L)


theorem branch06969 {P : Nat → Prop} (L : Laws P) : AtRow P 1092667 1492992 :=
  splitTwo (r:=1092667) (h:=1492992) (branch06960 L) (branch06968 L)


theorem branch06970 {P : Nat → Prop} (L : Laws P) : AtRow P 346171 746496 :=
  splitTwo (r:=346171) (h:=746496) (l11504 L) (branch06969 L)


theorem branch06971 {P : Nat → Prop} (L : Laws P) : AtRow P 97339 248832 :=
  splitThree (r:=97339) (h:=248832) (l10822 L) (branch06970 L) (l10823 L)


theorem branch06972 {P : Nat → Prop} (L : Laws P) : AtRow P 97339 124416 :=
  splitTwo (r:=97339) (h:=124416) (branch06971 L) (l09891 L)


theorem branch06973 {P : Nat → Prop} (L : Laws P) : AtRow P 14395 41472 :=
  splitThree (r:=14395) (h:=41472) (l06237 L) (branch06959 L) (branch06972 L)


theorem branch06974 {P : Nat → Prop} (L : Laws P) : AtRow P 28219 41472 :=
  splitThree (r:=28219) (h:=41472) (l09244 L) (l06238 L) (l09245 L)


theorem branch06975 {P : Nat → Prop} (L : Laws P) : AtRow P 571 13824 :=
  splitThree (r:=571) (h:=13824) (branch06944 L) (branch06973 L) (branch06974 L)


theorem branch06976 {P : Nat → Prop} (L : Laws P) : AtRow P 7483 13824 :=
  splitThree (r:=7483) (h:=13824) (l01213 L) (l01211 L) (l01212 L)


theorem branch06977 {P : Nat → Prop} (L : Laws P) : AtRow P 571 6912 :=
  splitTwo (r:=571) (h:=6912) (branch06975 L) (branch06976 L)


theorem branch06978 {P : Nat → Prop} (L : Laws P) : AtRow P 4027 41472 :=
  splitThree (r:=4027) (h:=41472) (l09242 L) (l06233 L) (l09243 L)


theorem branch06979 {P : Nat → Prop} (L : Laws P) : AtRow P 556987 746496 :=
  splitTwo (r:=556987) (h:=746496) (l11505 L) (l11506 L)


theorem branch06980 {P : Nat → Prop} (L : Laws P) : AtRow P 59323 248832 :=
  splitThree (r:=59323) (h:=248832) (l10824 L) (l10825 L) (branch06979 L)


theorem branch06981 {P : Nat → Prop} (L : Laws P) : AtRow P 59323 124416 :=
  splitTwo (r:=59323) (h:=124416) (branch06980 L) (l09892 L)


theorem branch06982 {P : Nat → Prop} (L : Laws P) : AtRow P 17851 41472 :=
  splitThree (r:=17851) (h:=41472) (l06239 L) (branch06981 L) (l06240 L)


theorem branch06983 {P : Nat → Prop} (L : Laws P) : AtRow P 197563 248832 :=
  splitThree (r:=197563) (h:=248832) (l10818 L) (l10819 L) (l10820 L)


theorem branch06984 {P : Nat → Prop} (L : Laws P) : AtRow P 73147 124416 :=
  splitTwo (r:=73147) (h:=124416) (l09888 L) (branch06983 L)


theorem branch06985 {P : Nat → Prop} (L : Laws P) : AtRow P 114619 1492992 :=
  splitThree (r:=114619) (h:=1492992) (l11820 L) (l11821 L) (l11822 L)


theorem branch06986 {P : Nat → Prop} (L : Laws P) : AtRow P 1109947 1492992 :=
  splitThree (r:=1109947) (h:=1492992) (l11826 L) (l11827 L) (l11828 L)


theorem branch06987 {P : Nat → Prop} (L : Laws P) : AtRow P 114619 497664 :=
  splitThree (r:=114619) (h:=497664) (branch06985 L) (l11503 L) (branch06986 L)


theorem branch06988 {P : Nat → Prop} (L : Laws P) : AtRow P 861115 1492992 :=
  splitThree (r:=861115) (h:=1492992) (l11823 L) (l11824 L) (l11825 L)


theorem branch06989 {P : Nat → Prop} (L : Laws P) : AtRow P 1358779 1492992 :=
  splitThree (r:=1358779) (h:=1492992) (l11829 L) (l11830 L) (l11831 L)


theorem branch06990 {P : Nat → Prop} (L : Laws P) : AtRow P 363451 497664 :=
  splitThree (r:=363451) (h:=497664) (l11502 L) (branch06988 L) (branch06989 L)


theorem branch06991 {P : Nat → Prop} (L : Laws P) : AtRow P 114619 248832 :=
  splitTwo (r:=114619) (h:=248832) (branch06987 L) (branch06990 L)


theorem branch06992 {P : Nat → Prop} (L : Laws P) : AtRow P 114619 124416 :=
  splitTwo (r:=114619) (h:=124416) (branch06991 L) (l09889 L)


theorem branch06993 {P : Nat → Prop} (L : Laws P) : AtRow P 31675 41472 :=
  splitThree (r:=31675) (h:=41472) (l09241 L) (branch06984 L) (branch06992 L)


theorem branch06994 {P : Nat → Prop} (L : Laws P) : AtRow P 4027 13824 :=
  splitThree (r:=4027) (h:=13824) (branch06978 L) (branch06982 L) (branch06993 L)


theorem branch06995 {P : Nat → Prop} (L : Laws P) : AtRow P 10939 41472 :=
  splitThree (r:=10939) (h:=41472) (l06230 L) (l06231 L) (l06232 L)


theorem branch06996 {P : Nat → Prop} (L : Laws P) : AtRow P 24763 41472 :=
  splitThree (r:=24763) (h:=41472) (l06234 L) (l06235 L) (l06236 L)


theorem branch06997 {P : Nat → Prop} (L : Laws P) : AtRow P 38587 41472 :=
  splitThree (r:=38587) (h:=41472) (l06241 L) (l06242 L) (l06243 L)


theorem branch06998 {P : Nat → Prop} (L : Laws P) : AtRow P 10939 13824 :=
  splitThree (r:=10939) (h:=13824) (branch06995 L) (branch06996 L) (branch06997 L)


theorem branch06999 {P : Nat → Prop} (L : Laws P) : AtRow P 4027 6912 :=
  splitTwo (r:=4027) (h:=6912) (branch06994 L) (branch06998 L)


theorem branch07000 {P : Nat → Prop} (L : Laws P) : AtRow P 571 3456 :=
  splitTwo (r:=571) (h:=3456) (branch06977 L) (branch06999 L)


theorem branch07001 {P : Nat → Prop} (L : Laws P) : AtRow P 585787 4478976 :=
  splitTwo (r:=585787) (h:=4478976) (l11961 L) (l11962 L)


theorem branch07002 {P : Nat → Prop} (L : Laws P) : AtRow P 585787 1492992 :=
  splitThree (r:=585787) (h:=1492992) (branch07001 L) (l11846 L) (l11847 L)


theorem branch07003 {P : Nat → Prop} (L : Laws P) : AtRow P 25220155 26873856 :=
  splitTwo (r:=25220155) (h:=26873856) (l12105 L) (l12106 L)


theorem branch07004 {P : Nat → Prop} (L : Laws P) : AtRow P 7304251 8957952 :=
  splitThree (r:=7304251) (h:=8957952) (l12063 L) (l12064 L) (branch07003 L)


theorem branch07005 {P : Nat → Prop} (L : Laws P) : AtRow P 2825275 4478976 :=
  splitTwo (r:=2825275) (h:=4478976) (l11963 L) (branch07004 L)


theorem branch07006 {P : Nat → Prop} (L : Laws P) : AtRow P 1332283 1492992 :=
  splitThree (r:=1332283) (h:=1492992) (l11848 L) (branch07005 L) (l11849 L)


theorem branch07007 {P : Nat → Prop} (L : Laws P) : AtRow P 585787 746496 :=
  splitTwo (r:=585787) (h:=746496) (branch07002 L) (branch07006 L)


theorem branch07008 {P : Nat → Prop} (L : Laws P) : AtRow P 88123 248832 :=
  splitThree (r:=88123) (h:=248832) (l10833 L) (l10834 L) (branch07007 L)


theorem branch07009 {P : Nat → Prop} (L : Laws P) : AtRow P 88123 124416 :=
  splitTwo (r:=88123) (h:=124416) (branch07008 L) (l09897 L)


theorem branch07010 {P : Nat → Prop} (L : Laws P) : AtRow P 5179 41472 :=
  splitThree (r:=5179) (h:=41472) (l09252 L) (l06312 L) (branch07009 L)


theorem branch07011 {P : Nat → Prop} (L : Laws P) : AtRow P 5179 20736 :=
  splitTwo (r:=5179) (h:=20736) (branch07010 L) (l01219 L)


theorem branch07012 {P : Nat → Prop} (L : Laws P) : AtRow P 15547 41472 :=
  splitThree (r:=15547) (h:=41472) (l06313 L) (l06314 L) (l06315 L)


theorem branch07013 {P : Nat → Prop} (L : Laws P) : AtRow P 36283 82944 :=
  splitThree (r:=36283) (h:=82944) (l09898 L) (l09900 L) (l09899 L)


theorem branch07014 {P : Nat → Prop} (L : Laws P) : AtRow P 326587 746496 :=
  splitTwo (r:=326587) (h:=746496) (l11515 L) (l11516 L)


theorem branch07015 {P : Nat → Prop} (L : Laws P) : AtRow P 77755 248832 :=
  splitThree (r:=77755) (h:=248832) (l11090 L) (branch07014 L) (l10837 L)


theorem branch07016 {P : Nat → Prop} (L : Laws P) : AtRow P 409531 746496 :=
  splitTwo (r:=409531) (h:=746496) (l11513 L) (l11514 L)


theorem branch07017 {P : Nat → Prop} (L : Laws P) : AtRow P 160699 248832 :=
  splitThree (r:=160699) (h:=248832) (l10835 L) (branch07016 L) (l10836 L)


theorem branch07018 {P : Nat → Prop} (L : Laws P) : AtRow P 492475 746496 :=
  splitTwo (r:=492475) (h:=746496) (l11517 L) (l11518 L)


theorem branch07019 {P : Nat → Prop} (L : Laws P) : AtRow P 741307 746496 :=
  splitTwo (r:=741307) (h:=746496) (l11519 L) (l11520 L)


theorem branch07020 {P : Nat → Prop} (L : Laws P) : AtRow P 243643 248832 :=
  splitThree (r:=243643) (h:=248832) (l10838 L) (branch07018 L) (branch07019 L)


theorem branch07021 {P : Nat → Prop} (L : Laws P) : AtRow P 77755 82944 :=
  splitThree (r:=77755) (h:=82944) (branch07015 L) (branch07017 L) (branch07020 L)


theorem branch07022 {P : Nat → Prop} (L : Laws P) : AtRow P 36283 41472 :=
  splitTwo (r:=36283) (h:=41472) (branch07013 L) (branch07021 L)


theorem branch07023 {P : Nat → Prop} (L : Laws P) : AtRow P 15547 20736 :=
  splitTwo (r:=15547) (h:=20736) (branch07012 L) (branch07022 L)


theorem branch07024 {P : Nat → Prop} (L : Laws P) : AtRow P 5179 10368 :=
  splitTwo (r:=5179) (h:=10368) (branch07011 L) (branch07023 L)


theorem branch07025 {P : Nat → Prop} (L : Laws P) : AtRow P 215995 746496 :=
  splitTwo (r:=215995) (h:=746496) (l11521 L) (l11522 L)


theorem branch07026 {P : Nat → Prop} (L : Laws P) : AtRow P 215995 248832 :=
  splitThree (r:=215995) (h:=248832) (branch07025 L) (l10839 L) (l10840 L)


theorem branch07027 {P : Nat → Prop} (L : Laws P) : AtRow P 91579 124416 :=
  splitTwo (r:=91579) (h:=124416) (l09901 L) (branch07026 L)


theorem branch07028 {P : Nat → Prop} (L : Laws P) : AtRow P 8635 41472 :=
  splitThree (r:=8635) (h:=41472) (l09253 L) (l06316 L) (branch07027 L)


theorem branch07029 {P : Nat → Prop} (L : Laws P) : AtRow P 29371 41472 :=
  splitThree (r:=29371) (h:=41472) (l06317 L) (l06318 L) (l06319 L)


theorem branch07030 {P : Nat → Prop} (L : Laws P) : AtRow P 8635 20736 :=
  splitTwo (r:=8635) (h:=20736) (branch07028 L) (branch07029 L)


theorem branch07031 {P : Nat → Prop} (L : Laws P) : AtRow P 19003 41472 :=
  splitThree (r:=19003) (h:=41472) (l09254 L) (l06320 L) (l09255 L)


theorem branch07032 {P : Nat → Prop} (L : Laws P) : AtRow P 19003 20736 :=
  splitTwo (r:=19003) (h:=20736) (branch07031 L) (l01220 L)


theorem branch07033 {P : Nat → Prop} (L : Laws P) : AtRow P 8635 10368 :=
  splitTwo (r:=8635) (h:=10368) (branch07030 L) (branch07032 L)


theorem branch07034 {P : Nat → Prop} (L : Laws P) : AtRow P 1723 3456 :=
  splitThree (r:=1723) (h:=3456) (l00282 L) (branch07024 L) (branch07033 L)


theorem branch07035 {P : Nat → Prop} (L : Laws P) : AtRow P 9787 41472 :=
  splitThree (r:=9787) (h:=41472) (l06220 L) (l06221 L) (l06222 L)


theorem branch07036 {P : Nat → Prop} (L : Laws P) : AtRow P 9787 20736 :=
  splitTwo (r:=9787) (h:=20736) (branch07035 L) (l01210 L)


theorem branch07037 {P : Nat → Prop} (L : Laws P) : AtRow P 37435 41472 :=
  splitThree (r:=37435) (h:=41472) (l06217 L) (l06218 L) (l06219 L)


theorem branch07038 {P : Nat → Prop} (L : Laws P) : AtRow P 16699 20736 :=
  splitTwo (r:=16699) (h:=20736) (l01209 L) (branch07037 L)


theorem branch07039 {P : Nat → Prop} (L : Laws P) : AtRow P 2875 6912 :=
  splitThree (r:=2875) (h:=6912) (l00691 L) (branch07036 L) (branch07038 L)


theorem branch07040 {P : Nat → Prop} (L : Laws P) : AtRow P 6331 41472 :=
  splitThree (r:=6331) (h:=41472) (l06213 L) (l06214 L) (l06215 L)


theorem branch07041 {P : Nat → Prop} (L : Laws P) : AtRow P 20155 41472 :=
  splitThree (r:=20155) (h:=41472) (l06223 L) (l06224 L) (l06225 L)


theorem branch07042 {P : Nat → Prop} (L : Laws P) : AtRow P 33979 41472 :=
  splitThree (r:=33979) (h:=41472) (l06210 L) (l06211 L) (l06212 L)


theorem branch07043 {P : Nat → Prop} (L : Laws P) : AtRow P 6331 13824 :=
  splitThree (r:=6331) (h:=13824) (branch07040 L) (branch07041 L) (branch07042 L)


theorem branch07044 {P : Nat → Prop} (L : Laws P) : AtRow P 13243 41472 :=
  splitThree (r:=13243) (h:=41472) (l09238 L) (l09239 L) (l06209 L)


theorem branch07045 {P : Nat → Prop} (L : Laws P) : AtRow P 815035 1492992 :=
  splitThree (r:=815035) (h:=1492992) (l11804 L) (l11805 L) (l11806 L)


theorem branch07046 {P : Nat → Prop} (L : Laws P) : AtRow P 68539 746496 :=
  splitTwo (r:=68539) (h:=746496) (l11500 L) (branch07045 L)


theorem branch07047 {P : Nat → Prop} (L : Laws P) : AtRow P 68539 248832 :=
  splitThree (r:=68539) (h:=248832) (branch07046 L) (l10813 L) (l10814 L)


theorem branch07048 {P : Nat → Prop} (L : Laws P) : AtRow P 68539 124416 :=
  splitTwo (r:=68539) (h:=124416) (branch07047 L) (l09885 L)


theorem branch07049 {P : Nat → Prop} (L : Laws P) : AtRow P 27067 41472 :=
  splitThree (r:=27067) (h:=41472) (l06216 L) (branch07048 L) (l09240 L)


theorem branch07050 {P : Nat → Prop} (L : Laws P) : AtRow P 40891 41472 :=
  splitThree (r:=40891) (h:=41472) (l06226 L) (l06227 L) (l06228 L)


theorem branch07051 {P : Nat → Prop} (L : Laws P) : AtRow P 13243 13824 :=
  splitThree (r:=13243) (h:=13824) (branch07044 L) (branch07049 L) (branch07050 L)


theorem branch07052 {P : Nat → Prop} (L : Laws P) : AtRow P 6331 6912 :=
  splitTwo (r:=6331) (h:=6912) (branch07043 L) (branch07051 L)


theorem branch07053 {P : Nat → Prop} (L : Laws P) : AtRow P 2875 3456 :=
  splitTwo (r:=2875) (h:=3456) (branch07039 L) (branch07052 L)


theorem branch07054 {P : Nat → Prop} (L : Laws P) : AtRow P 571 1152 :=
  splitThree (r:=571) (h:=1152) (branch07000 L) (branch07034 L) (branch07053 L)


theorem branch07055 {P : Nat → Prop} (L : Laws P) : AtRow P 1147 41472 :=
  splitThree (r:=1147) (h:=41472) (l06183 L) (l06184 L) (l06185 L)


theorem branch07056 {P : Nat → Prop} (L : Laws P) : AtRow P 14971 41472 :=
  splitThree (r:=14971) (h:=41472) (l06197 L) (l06198 L) (l06199 L)


theorem branch07057 {P : Nat → Prop} (L : Laws P) : AtRow P 28795 41472 :=
  splitThree (r:=28795) (h:=41472) (l01534 L) (l06203 L) (l06204 L)


theorem branch07058 {P : Nat → Prop} (L : Laws P) : AtRow P 1147 13824 :=
  splitThree (r:=1147) (h:=13824) (branch07055 L) (branch07056 L) (branch07057 L)


theorem branch07059 {P : Nat → Prop} (L : Laws P) : AtRow P 21883 41472 :=
  splitThree (r:=21883) (h:=41472) (l06186 L) (l06187 L) (l06188 L)


theorem branch07060 {P : Nat → Prop} (L : Laws P) : AtRow P 35707 41472 :=
  splitThree (r:=35707) (h:=41472) (l06200 L) (l06201 L) (l06202 L)


theorem branch07061 {P : Nat → Prop} (L : Laws P) : AtRow P 8059 13824 :=
  splitThree (r:=8059) (h:=13824) (l01208 L) (branch07059 L) (branch07060 L)


theorem branch07062 {P : Nat → Prop} (L : Laws P) : AtRow P 1147 6912 :=
  splitTwo (r:=1147) (h:=6912) (branch07058 L) (branch07061 L)


theorem branch07063 {P : Nat → Prop} (L : Laws P) : AtRow P 4603 41472 :=
  splitThree (r:=4603) (h:=41472) (l06191 L) (l06192 L) (l06193 L)


theorem branch07064 {P : Nat → Prop} (L : Laws P) : AtRow P 18427 41472 :=
  splitThree (r:=18427) (h:=41472) (l06205 L) (l01535 L) (l06206 L)


theorem branch07065 {P : Nat → Prop} (L : Laws P) : AtRow P 156667 746496 :=
  splitTwo (r:=156667) (h:=746496) (l11492 L) (l11493 L)


theorem branch07066 {P : Nat → Prop} (L : Laws P) : AtRow P 156667 248832 :=
  splitThree (r:=156667) (h:=248832) (branch07065 L) (l11088 L) (l10812 L)


theorem branch07067 {P : Nat → Prop} (L : Laws P) : AtRow P 32251 124416 :=
  splitTwo (r:=32251) (h:=124416) (l09883 L) (branch07066 L)


theorem branch07068 {P : Nat → Prop} (L : Laws P) : AtRow P 239611 497664 :=
  splitThree (r:=239611) (h:=497664) (l11494 L) (l11498 L) (l11497 L)


theorem branch07069 {P : Nat → Prop} (L : Laws P) : AtRow P 488443 497664 :=
  splitThree (r:=488443) (h:=497664) (l11496 L) (l11495 L) (l11499 L)


theorem branch07070 {P : Nat → Prop} (L : Laws P) : AtRow P 239611 248832 :=
  splitTwo (r:=239611) (h:=248832) (branch07068 L) (branch07069 L)


theorem branch07071 {P : Nat → Prop} (L : Laws P) : AtRow P 115195 124416 :=
  splitTwo (r:=115195) (h:=124416) (l09884 L) (branch07070 L)


theorem branch07072 {P : Nat → Prop} (L : Laws P) : AtRow P 32251 41472 :=
  splitThree (r:=32251) (h:=41472) (branch07067 L) (l06190 L) (branch07071 L)


theorem branch07073 {P : Nat → Prop} (L : Laws P) : AtRow P 4603 13824 :=
  splitThree (r:=4603) (h:=13824) (branch07063 L) (branch07064 L) (branch07072 L)


theorem branch07074 {P : Nat → Prop} (L : Laws P) : AtRow P 11515 41472 :=
  splitThree (r:=11515) (h:=41472) (l06189 L) (l09236 L) (l09237 L)


theorem branch07075 {P : Nat → Prop} (L : Laws P) : AtRow P 25339 41472 :=
  splitThree (r:=25339) (h:=41472) (l06194 L) (l06195 L) (l06196 L)


theorem branch07076 {P : Nat → Prop} (L : Laws P) : AtRow P 39163 41472 :=
  splitThree (r:=39163) (h:=41472) (l06207 L) (l06208 L) (l01536 L)


theorem branch07077 {P : Nat → Prop} (L : Laws P) : AtRow P 11515 13824 :=
  splitThree (r:=11515) (h:=13824) (branch07074 L) (branch07075 L) (branch07076 L)


theorem branch07078 {P : Nat → Prop} (L : Laws P) : AtRow P 4603 6912 :=
  splitTwo (r:=4603) (h:=6912) (branch07073 L) (branch07077 L)


theorem branch07079 {P : Nat → Prop} (L : Laws P) : AtRow P 1147 3456 :=
  splitTwo (r:=1147) (h:=3456) (branch07062 L) (branch07078 L)


theorem branch07080 {P : Nat → Prop} (L : Laws P) : AtRow P 1163515 1492992 :=
  splitThree (r:=1163515) (h:=1492992) (l11842 L) (l11885 L) (l11843 L)


theorem branch07081 {P : Nat → Prop} (L : Laws P) : AtRow P 417019 746496 :=
  splitTwo (r:=417019) (h:=746496) (l11507 L) (branch07080 L)


theorem branch07082 {P : Nat → Prop} (L : Laws P) : AtRow P 168187 248832 :=
  splitThree (r:=168187) (h:=248832) (l10826 L) (branch07081 L) (l10827 L)


theorem branch07083 {P : Nat → Prop} (L : Laws P) : AtRow P 43771 124416 :=
  splitTwo (r:=43771) (h:=124416) (l09893 L) (branch07082 L)


theorem branch07084 {P : Nat → Prop} (L : Laws P) : AtRow P 2299 41472 :=
  splitThree (r:=2299) (h:=41472) (l09246 L) (branch07083 L) (l06244 L)


theorem branch07085 {P : Nat → Prop} (L : Laws P) : AtRow P 16123 41472 :=
  splitThree (r:=16123) (h:=41472) (l09248 L) (l09249 L) (l09250 L)


theorem branch07086 {P : Nat → Prop} (L : Laws P) : AtRow P 29947 41472 :=
  splitThree (r:=29947) (h:=41472) (l06261 L) (l06262 L) (l06263 L)


theorem branch07087 {P : Nat → Prop} (L : Laws P) : AtRow P 2299 13824 :=
  splitThree (r:=2299) (h:=13824) (branch07084 L) (branch07085 L) (branch07086 L)


theorem branch07088 {P : Nat → Prop} (L : Laws P) : AtRow P 9211 41472 :=
  splitThree (r:=9211) (h:=41472) (l06258 L) (l06259 L) (l06260 L)


theorem branch07089 {P : Nat → Prop} (L : Laws P) : AtRow P 976891 1492992 :=
  splitThree (r:=976891) (h:=1492992) (l11886 L) (l11844 L) (l11845 L)


theorem branch07090 {P : Nat → Prop} (L : Laws P) : AtRow P 230395 746496 :=
  splitTwo (r:=230395) (h:=746496) (l11508 L) (branch07089 L)


theorem branch07091 {P : Nat → Prop} (L : Laws P) : AtRow P 230395 248832 :=
  splitThree (r:=230395) (h:=248832) (branch07090 L) (l10828 L) (l10829 L)


theorem branch07092 {P : Nat → Prop} (L : Laws P) : AtRow P 105979 124416 :=
  splitTwo (r:=105979) (h:=124416) (l09894 L) (branch07091 L)


theorem branch07093 {P : Nat → Prop} (L : Laws P) : AtRow P 23035 41472 :=
  splitThree (r:=23035) (h:=41472) (l06245 L) (l09247 L) (branch07092 L)


theorem branch07094 {P : Nat → Prop} (L : Laws P) : AtRow P 285691 746496 :=
  splitTwo (r:=285691) (h:=746496) (l11509 L) (l11510 L)


theorem branch07095 {P : Nat → Prop} (L : Laws P) : AtRow P 534523 746496 :=
  splitTwo (r:=534523) (h:=746496) (l11511 L) (l11512 L)


theorem branch07096 {P : Nat → Prop} (L : Laws P) : AtRow P 36859 248832 :=
  splitThree (r:=36859) (h:=248832) (l11089 L) (branch07094 L) (branch07095 L)


theorem branch07097 {P : Nat → Prop} (L : Laws P) : AtRow P 36859 124416 :=
  splitTwo (r:=36859) (h:=124416) (branch07096 L) (l09895 L)


theorem branch07098 {P : Nat → Prop} (L : Laws P) : AtRow P 119803 248832 :=
  splitThree (r:=119803) (h:=248832) (l10830 L) (l10831 L) (l10832 L)


theorem branch07099 {P : Nat → Prop} (L : Laws P) : AtRow P 119803 124416 :=
  splitTwo (r:=119803) (h:=124416) (branch07098 L) (l09896 L)


theorem branch07100 {P : Nat → Prop} (L : Laws P) : AtRow P 36859 41472 :=
  splitThree (r:=36859) (h:=41472) (branch07097 L) (l09251 L) (branch07099 L)


theorem branch07101 {P : Nat → Prop} (L : Laws P) : AtRow P 9211 13824 :=
  splitThree (r:=9211) (h:=13824) (branch07088 L) (branch07093 L) (branch07100 L)


theorem branch07102 {P : Nat → Prop} (L : Laws P) : AtRow P 2299 6912 :=
  splitTwo (r:=2299) (h:=6912) (branch07087 L) (branch07101 L)


theorem branch07103 {P : Nat → Prop} (L : Laws P) : AtRow P 5755 41472 :=
  splitThree (r:=5755) (h:=41472) (l06252 L) (l06253 L) (l06254 L)


theorem branch07104 {P : Nat → Prop} (L : Laws P) : AtRow P 19579 41472 :=
  splitThree (r:=19579) (h:=41472) (l06264 L) (l06265 L) (l06266 L)


theorem branch07105 {P : Nat → Prop} (L : Laws P) : AtRow P 33403 41472 :=
  splitThree (r:=33403) (h:=41472) (l06249 L) (l06250 L) (l06251 L)


theorem branch07106 {P : Nat → Prop} (L : Laws P) : AtRow P 5755 13824 :=
  splitThree (r:=5755) (h:=13824) (branch07103 L) (branch07104 L) (branch07105 L)


theorem branch07107 {P : Nat → Prop} (L : Laws P) : AtRow P 12667 41472 :=
  splitThree (r:=12667) (h:=41472) (l06246 L) (l06247 L) (l06248 L)


theorem branch07108 {P : Nat → Prop} (L : Laws P) : AtRow P 26491 41472 :=
  splitThree (r:=26491) (h:=41472) (l06255 L) (l06256 L) (l06257 L)


theorem branch07109 {P : Nat → Prop} (L : Laws P) : AtRow P 40315 41472 :=
  splitThree (r:=40315) (h:=41472) (l06267 L) (l06268 L) (l06269 L)


theorem branch07110 {P : Nat → Prop} (L : Laws P) : AtRow P 12667 13824 :=
  splitThree (r:=12667) (h:=13824) (branch07107 L) (branch07108 L) (branch07109 L)


theorem branch07111 {P : Nat → Prop} (L : Laws P) : AtRow P 5755 6912 :=
  splitTwo (r:=5755) (h:=6912) (branch07106 L) (branch07110 L)


theorem branch07112 {P : Nat → Prop} (L : Laws P) : AtRow P 2299 3456 :=
  splitTwo (r:=2299) (h:=3456) (branch07102 L) (branch07111 L)


theorem branch07113 {P : Nat → Prop} (L : Laws P) : AtRow P 3451 41472 :=
  splitThree (r:=3451) (h:=41472) (l06321 L) (l06322 L) (l06323 L)


theorem branch07114 {P : Nat → Prop} (L : Laws P) : AtRow P 24187 41472 :=
  splitThree (r:=24187) (h:=41472) (l06324 L) (l06325 L) (l06326 L)


theorem branch07115 {P : Nat → Prop} (L : Laws P) : AtRow P 3451 20736 :=
  splitTwo (r:=3451) (h:=20736) (branch07113 L) (branch07114 L)


theorem branch07116 {P : Nat → Prop} (L : Laws P) : AtRow P 55291 124416 :=
  splitTwo (r:=55291) (h:=124416) (l09902 L) (l09903 L)


theorem branch07117 {P : Nat → Prop} (L : Laws P) : AtRow P 13819 41472 :=
  splitThree (r:=13819) (h:=41472) (l09256 L) (branch07116 L) (l06327 L)


theorem branch07118 {P : Nat → Prop} (L : Laws P) : AtRow P 34555 41472 :=
  splitThree (r:=34555) (h:=41472) (l06328 L) (l09257 L) (l06329 L)


theorem branch07119 {P : Nat → Prop} (L : Laws P) : AtRow P 13819 20736 :=
  splitTwo (r:=13819) (h:=20736) (branch07117 L) (branch07118 L)


theorem branch07120 {P : Nat → Prop} (L : Laws P) : AtRow P 3451 10368 :=
  splitTwo (r:=3451) (h:=10368) (branch07115 L) (branch07119 L)


theorem branch07121 {P : Nat → Prop} (L : Laws P) : AtRow P 10363 41472 :=
  splitThree (r:=10363) (h:=41472) (l01540 L) (l06330 L) (l06331 L)


theorem branch07122 {P : Nat → Prop} (L : Laws P) : AtRow P 31099 41472 :=
  splitThree (r:=31099) (h:=41472) (l06332 L) (l06333 L) (l06334 L)


theorem branch07123 {P : Nat → Prop} (L : Laws P) : AtRow P 10363 20736 :=
  splitTwo (r:=10363) (h:=20736) (branch07121 L) (branch07122 L)


theorem branch07124 {P : Nat → Prop} (L : Laws P) : AtRow P 20731 41472 :=
  splitThree (r:=20731) (h:=41472) (l06335 L) (l06336 L) (l06337 L)


theorem branch07125 {P : Nat → Prop} (L : Laws P) : AtRow P 82939 124416 :=
  splitTwo (r:=82939) (h:=124416) (l09904 L) (l09905 L)


theorem branch07126 {P : Nat → Prop} (L : Laws P) : AtRow P 124411 124416 :=
  splitTwo (r:=124411) (h:=124416) (l09906 L) (l09907 L)


theorem branch07127 {P : Nat → Prop} (L : Laws P) : AtRow P 41467 41472 :=
  splitThree (r:=41467) (h:=41472) (l06338 L) (branch07125 L) (branch07126 L)


theorem branch07128 {P : Nat → Prop} (L : Laws P) : AtRow P 20731 20736 :=
  splitTwo (r:=20731) (h:=20736) (branch07124 L) (branch07127 L)


theorem branch07129 {P : Nat → Prop} (L : Laws P) : AtRow P 10363 10368 :=
  splitTwo (r:=10363) (h:=10368) (branch07123 L) (branch07128 L)


theorem branch07130 {P : Nat → Prop} (L : Laws P) : AtRow P 3451 3456 :=
  splitThree (r:=3451) (h:=3456) (branch07120 L) (l00283 L) (branch07129 L)


theorem branch07131 {P : Nat → Prop} (L : Laws P) : AtRow P 1147 1152 :=
  splitThree (r:=1147) (h:=1152) (branch07079 L) (branch07112 L) (branch07130 L)


theorem branch07132 {P : Nat → Prop} (L : Laws P) : AtRow P 571 576 :=
  splitTwo (r:=571) (h:=576) (branch07054 L) (branch07131 L)


theorem branch07133 {P : Nat → Prop} (L : Laws P) : AtRow P 283 288 :=
  splitTwo (r:=283) (h:=288) (branch06931 L) (branch07132 L)


theorem branch07134 {P : Nat → Prop} (L : Laws P) : AtRow P 139 144 :=
  splitTwo (r:=139) (h:=144) (branch06899 L) (branch07133 L)


theorem branch07135 {P : Nat → Prop} (L : Laws P) : AtRow P 67 72 :=
  splitTwo (r:=67) (h:=72) (l00017 L) (branch07134 L)


theorem branch07136 {P : Nat → Prop} (L : Laws P) : AtRow P 19 24 :=
  splitThree (r:=19) (h:=24) (branch06829 L) (l00011 L) (branch07135 L)


theorem branch07137 {P : Nat → Prop} (L : Laws P) : AtRow P 7 12 :=
  splitTwo (r:=7) (h:=12) (branch06562 L) (branch07136 L)


theorem branch07138 {P : Nat → Prop} (L : Laws P) : AtRow P 3 4 :=
  splitThree (r:=3) (h:=4) (branch05547 L) (branch07137 L) (l00003 L)


theorem branch07139 {P : Nat → Prop} (L : Laws P) : AtRow P 1 2 :=
  splitTwo (r:=1) (h:=2) (branch03277 L) (branch07138 L)


theorem certificateRoot {P : Nat → Prop} (L : Laws P) : AtRow P 0 1 :=
  splitTwo (r:=0) (h:=1) (branch01856 L) (branch07139 L)

end PrincipiaOneFamily
