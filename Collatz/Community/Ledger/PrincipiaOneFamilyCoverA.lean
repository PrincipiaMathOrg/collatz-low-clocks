import Collatz.Community.Ledger.PrincipiaOneFamilyShard000
import Collatz.Community.Ledger.PrincipiaOneFamilyShard001
import Collatz.Community.Ledger.PrincipiaOneFamilyShard002
import Collatz.Community.Ledger.PrincipiaOneFamilyShard003
import Collatz.Community.Ledger.PrincipiaOneFamilyShard004
import Collatz.Community.Ledger.PrincipiaOneFamilyShard005
import Collatz.Community.Ledger.PrincipiaOneFamilyShard006
import Collatz.Community.Ledger.PrincipiaOneFamilyShard007
import Collatz.Community.Ledger.PrincipiaOneFamilyShard008
import Collatz.Community.Ledger.PrincipiaOneFamilyShard009
import Collatz.Community.Ledger.PrincipiaOneFamilyShard010
import Collatz.Community.Ledger.PrincipiaOneFamilyShard011
import Collatz.Community.Ledger.PrincipiaOneFamilyShard012
import Collatz.Community.Ledger.PrincipiaOneFamilyShard013
import Collatz.Community.Ledger.PrincipiaOneFamilyShard014
import Collatz.Community.Ledger.PrincipiaOneFamilyShard015
import Collatz.Community.Ledger.PrincipiaOneFamilyShard016
import Collatz.Community.Ledger.PrincipiaOneFamilyShards017to026
import Collatz.Community.Ledger.PrincipiaOneFamilyShards027to036
import Collatz.Community.Ledger.PrincipiaOneFamilyShards037to046
import Collatz.Community.Ledger.PrincipiaOneFamilyShards047to056
import Collatz.Community.Ledger.PrincipiaOneFamilyShards057to066
import Collatz.Community.Ledger.PrincipiaOneFamilyShards067to076
import Collatz.Community.Ledger.PrincipiaOneFamilyShards077to086
import Collatz.Community.Ledger.PrincipiaOneFamilyShards087to096
import Collatz.Community.Ledger.PrincipiaOneFamilyShards097to106
import Collatz.Community.Ledger.PrincipiaOneFamilyShards107to116
import Collatz.Community.Ledger.PrincipiaOneFamilyShards117to126

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem branch00000 {P : Nat → Prop} (L : Laws P) : AtRow P 6 41472 :=
  splitThree (r:=6) (h:=41472) (l06339 L) (l06340 L) (l06341 L)


theorem branch00001 {P : Nat → Prop} (L : Laws P) : AtRow P 20742 41472 :=
  splitThree (r:=20742) (h:=41472) (l06342 L) (l06343 L) (l06344 L)


theorem branch00002 {P : Nat → Prop} (L : Laws P) : AtRow P 6 20736 :=
  splitTwo (r:=6) (h:=20736) (branch00000 L) (branch00001 L)


theorem branch00003 {P : Nat → Prop} (L : Laws P) : AtRow P 6 10368 :=
  splitTwo (r:=6) (h:=10368) (branch00002 L) (l00299 L)


theorem branch00004 {P : Nat → Prop} (L : Laws P) : AtRow P 6918 41472 :=
  splitThree (r:=6918) (h:=41472) (l06345 L) (l06346 L) (l06347 L)


theorem branch00005 {P : Nat → Prop} (L : Laws P) : AtRow P 27654 41472 :=
  splitThree (r:=27654) (h:=41472) (l06348 L) (l06349 L) (l06350 L)


theorem branch00006 {P : Nat → Prop} (L : Laws P) : AtRow P 6918 20736 :=
  splitTwo (r:=6918) (h:=20736) (branch00004 L) (branch00005 L)


theorem branch00007 {P : Nat → Prop} (L : Laws P) : AtRow P 6918 10368 :=
  splitTwo (r:=6918) (h:=10368) (branch00006 L) (l00300 L)


theorem branch00008 {P : Nat → Prop} (L : Laws P) : AtRow P 6 3456 :=
  splitThree (r:=6) (h:=3456) (branch00003 L) (l00284 L) (branch00007 L)


theorem branch00009 {P : Nat → Prop} (L : Laws P) : AtRow P 1158 6912 :=
  splitThree (r:=1158) (h:=6912) (l00301 L) (l00303 L) (l00302 L)


theorem branch00010 {P : Nat → Prop} (L : Laws P) : AtRow P 4614 41472 :=
  splitThree (r:=4614) (h:=41472) (l06378 L) (l06379 L) (l01580 L)


theorem branch00011 {P : Nat → Prop} (L : Laws P) : AtRow P 18438 41472 :=
  splitThree (r:=18438) (h:=41472) (l01582 L) (l06382 L) (l06383 L)


theorem branch00012 {P : Nat → Prop} (L : Laws P) : AtRow P 115206 248832 :=
  splitThree (r:=115206) (h:=248832) (l09910 L) (l09911 L) (l09912 L)


theorem branch00013 {P : Nat → Prop} (L : Laws P) : AtRow P 239622 248832 :=
  splitThree (r:=239622) (h:=248832) (l09913 L) (l09914 L) (l09915 L)


theorem branch00014 {P : Nat → Prop} (L : Laws P) : AtRow P 115206 124416 :=
  splitTwo (r:=115206) (h:=124416) (branch00012 L) (branch00013 L)


theorem branch00015 {P : Nat → Prop} (L : Laws P) : AtRow P 32262 41472 :=
  splitThree (r:=32262) (h:=41472) (l06377 L) (l01579 L) (branch00014 L)


theorem branch00016 {P : Nat → Prop} (L : Laws P) : AtRow P 4614 13824 :=
  splitThree (r:=4614) (h:=13824) (branch00010 L) (branch00011 L) (branch00015 L)


theorem branch00017 {P : Nat → Prop} (L : Laws P) : AtRow P 11526 41472 :=
  splitThree (r:=11526) (h:=41472) (l01578 L) (l06375 L) (l06376 L)


theorem branch00018 {P : Nat → Prop} (L : Laws P) : AtRow P 25350 41472 :=
  splitThree (r:=25350) (h:=41472) (l01581 L) (l06380 L) (l06381 L)


theorem branch00019 {P : Nat → Prop} (L : Laws P) : AtRow P 39174 41472 :=
  splitThree (r:=39174) (h:=41472) (l06384 L) (l01583 L) (l06385 L)


theorem branch00020 {P : Nat → Prop} (L : Laws P) : AtRow P 11526 13824 :=
  splitThree (r:=11526) (h:=13824) (branch00017 L) (branch00018 L) (branch00019 L)


theorem branch00021 {P : Nat → Prop} (L : Laws P) : AtRow P 4614 6912 :=
  splitTwo (r:=4614) (h:=6912) (branch00016 L) (branch00020 L)


theorem branch00022 {P : Nat → Prop} (L : Laws P) : AtRow P 1158 3456 :=
  splitTwo (r:=1158) (h:=3456) (branch00009 L) (branch00021 L)


theorem branch00023 {P : Nat → Prop} (L : Laws P) : AtRow P 2310 41472 :=
  splitThree (r:=2310) (h:=41472) (l01598 L) (l01599 L) (l01600 L)


theorem branch00024 {P : Nat → Prop} (L : Laws P) : AtRow P 16134 41472 :=
  splitThree (r:=16134) (h:=41472) (l01604 L) (l01605 L) (l01606 L)


theorem branch00025 {P : Nat → Prop} (L : Laws P) : AtRow P 29958 41472 :=
  splitThree (r:=29958) (h:=41472) (l01613 L) (l01614 L) (l01615 L)


theorem branch00026 {P : Nat → Prop} (L : Laws P) : AtRow P 2310 13824 :=
  splitThree (r:=2310) (h:=13824) (branch00023 L) (branch00024 L) (branch00025 L)


theorem branch00027 {P : Nat → Prop} (L : Laws P) : AtRow P 9222 41472 :=
  splitThree (r:=9222) (h:=41472) (l01610 L) (l01611 L) (l01612 L)


theorem branch00028 {P : Nat → Prop} (L : Laws P) : AtRow P 23046 41472 :=
  splitThree (r:=23046) (h:=41472) (l01601 L) (l01602 L) (l01603 L)


theorem branch00029 {P : Nat → Prop} (L : Laws P) : AtRow P 36870 41472 :=
  splitThree (r:=36870) (h:=41472) (l01607 L) (l01608 L) (l01609 L)


theorem branch00030 {P : Nat → Prop} (L : Laws P) : AtRow P 9222 13824 :=
  splitThree (r:=9222) (h:=13824) (branch00027 L) (branch00028 L) (branch00029 L)


theorem branch00031 {P : Nat → Prop} (L : Laws P) : AtRow P 2310 6912 :=
  splitTwo (r:=2310) (h:=6912) (branch00026 L) (branch00030 L)


theorem branch00032 {P : Nat → Prop} (L : Laws P) : AtRow P 5766 6912 :=
  splitThree (r:=5766) (h:=6912) (l00305 L) (l00304 L) (l00306 L)


theorem branch00033 {P : Nat → Prop} (L : Laws P) : AtRow P 2310 3456 :=
  splitTwo (r:=2310) (h:=3456) (branch00031 L) (branch00032 L)


theorem branch00034 {P : Nat → Prop} (L : Laws P) : AtRow P 6 1152 :=
  splitThree (r:=6) (h:=1152) (branch00008 L) (branch00022 L) (branch00033 L)


theorem branch00035 {P : Nat → Prop} (L : Laws P) : AtRow P 390 6912 :=
  splitThree (r:=390) (h:=6912) (l00347 L) (l00349 L) (l00348 L)


theorem branch00036 {P : Nat → Prop} (L : Laws P) : AtRow P 128262 248832 :=
  splitThree (r:=128262) (h:=248832) (l10027 L) (l10028 L) (l10029 L)


theorem branch00037 {P : Nat → Prop} (L : Laws P) : AtRow P 3846 124416 :=
  splitTwo (r:=3846) (h:=124416) (l09314 L) (branch00036 L)


theorem branch00038 {P : Nat → Prop} (L : Laws P) : AtRow P 542982 746496 :=
  splitTwo (r:=542982) (h:=746496) (l11136 L) (l11137 L)


theorem branch00039 {P : Nat → Prop} (L : Laws P) : AtRow P 45318 248832 :=
  splitThree (r:=45318) (h:=248832) (l10030 L) (l10031 L) (branch00038 L)


theorem branch00040 {P : Nat → Prop} (L : Laws P) : AtRow P 45318 124416 :=
  splitTwo (r:=45318) (h:=124416) (branch00039 L) (l09315 L)


theorem branch00041 {P : Nat → Prop} (L : Laws P) : AtRow P 3846 41472 :=
  splitThree (r:=3846) (h:=41472) (branch00037 L) (branch00040 L) (l01827 L)


theorem branch00042 {P : Nat → Prop} (L : Laws P) : AtRow P 17670 41472 :=
  splitThree (r:=17670) (h:=41472) (l01251 L) (l01828 L) (l06537 L)


theorem branch00043 {P : Nat → Prop} (L : Laws P) : AtRow P 72966 248832 :=
  splitThree (r:=72966) (h:=248832) (l10856 L) (l10857 L) (l10022 L)


theorem branch00044 {P : Nat → Prop} (L : Laws P) : AtRow P 72966 124416 :=
  splitTwo (r:=72966) (h:=124416) (branch00043 L) (l09313 L)


theorem branch00045 {P : Nat → Prop} (L : Laws P) : AtRow P 114438 248832 :=
  splitThree (r:=114438) (h:=248832) (l10858 L) (l10023 L) (l10024 L)


theorem branch00046 {P : Nat → Prop} (L : Laws P) : AtRow P 238854 248832 :=
  splitThree (r:=238854) (h:=248832) (l10025 L) (l10859 L) (l10026 L)


theorem branch00047 {P : Nat → Prop} (L : Laws P) : AtRow P 114438 124416 :=
  splitTwo (r:=114438) (h:=124416) (branch00045 L) (branch00046 L)


theorem branch00048 {P : Nat → Prop} (L : Laws P) : AtRow P 31494 41472 :=
  splitThree (r:=31494) (h:=41472) (l06533 L) (branch00044 L) (branch00047 L)


theorem branch00049 {P : Nat → Prop} (L : Laws P) : AtRow P 3846 13824 :=
  splitThree (r:=3846) (h:=13824) (branch00041 L) (branch00042 L) (branch00048 L)


theorem branch00050 {P : Nat → Prop} (L : Laws P) : AtRow P 508422 746496 :=
  splitTwo (r:=508422) (h:=746496) (l11133 L) (l11134 L)


theorem branch00051 {P : Nat → Prop} (L : Laws P) : AtRow P 10758 248832 :=
  splitThree (r:=10758) (h:=248832) (l10018 L) (l10019 L) (branch00050 L)


theorem branch00052 {P : Nat → Prop} (L : Laws P) : AtRow P 881670 1492992 :=
  splitThree (r:=881670) (h:=1492992) (l11557 L) (l11851 L) (l11558 L)


theorem branch00053 {P : Nat → Prop} (L : Laws P) : AtRow P 135174 746496 :=
  splitTwo (r:=135174) (h:=746496) (l11135 L) (branch00052 L)


theorem branch00054 {P : Nat → Prop} (L : Laws P) : AtRow P 135174 248832 :=
  splitThree (r:=135174) (h:=248832) (branch00053 L) (l10020 L) (l10021 L)


theorem branch00055 {P : Nat → Prop} (L : Laws P) : AtRow P 10758 124416 :=
  splitTwo (r:=10758) (h:=124416) (branch00051 L) (branch00054 L)


theorem branch00056 {P : Nat → Prop} (L : Laws P) : AtRow P 10758 41472 :=
  splitThree (r:=10758) (h:=41472) (branch00055 L) (l01826 L) (l06532 L)


theorem branch00057 {P : Nat → Prop} (L : Laws P) : AtRow P 24582 41472 :=
  splitThree (r:=24582) (h:=41472) (l06534 L) (l06535 L) (l06536 L)


theorem branch00058 {P : Nat → Prop} (L : Laws P) : AtRow P 38406 41472 :=
  splitThree (r:=38406) (h:=41472) (l01829 L) (l01252 L) (l01830 L)


theorem branch00059 {P : Nat → Prop} (L : Laws P) : AtRow P 10758 13824 :=
  splitThree (r:=10758) (h:=13824) (branch00056 L) (branch00057 L) (branch00058 L)


theorem branch00060 {P : Nat → Prop} (L : Laws P) : AtRow P 3846 6912 :=
  splitTwo (r:=3846) (h:=6912) (branch00049 L) (branch00059 L)


theorem branch00061 {P : Nat → Prop} (L : Laws P) : AtRow P 390 3456 :=
  splitTwo (r:=390) (h:=3456) (branch00035 L) (branch00060 L)


theorem branch00062 {P : Nat → Prop} (L : Laws P) : AtRow P 1542 41472 :=
  splitThree (r:=1542) (h:=41472) (l01866 L) (l01262 L) (l01867 L)


theorem branch00063 {P : Nat → Prop} (L : Laws P) : AtRow P 15366 41472 :=
  splitThree (r:=15366) (h:=41472) (l06561 L) (l06562 L) (l01870 L)


theorem branch00064 {P : Nat → Prop} (L : Laws P) : AtRow P 70662 248832 :=
  splitThree (r:=70662) (h:=248832) (l10070 L) (l10868 L) (l10071 L)


theorem branch00065 {P : Nat → Prop} (L : Laws P) : AtRow P 195078 248832 :=
  splitThree (r:=195078) (h:=248832) (l10072 L) (l10073 L) (l10074 L)


theorem branch00066 {P : Nat → Prop} (L : Laws P) : AtRow P 70662 124416 :=
  splitTwo (r:=70662) (h:=124416) (branch00064 L) (branch00065 L)


theorem branch00067 {P : Nat → Prop} (L : Laws P) : AtRow P 29190 41472 :=
  splitThree (r:=29190) (h:=41472) (l06566 L) (branch00066 L) (l01873 L)


theorem branch00068 {P : Nat → Prop} (L : Laws P) : AtRow P 1542 13824 :=
  splitThree (r:=1542) (h:=13824) (branch00062 L) (branch00063 L) (branch00067 L)


theorem branch00069 {P : Nat → Prop} (L : Laws P) : AtRow P 8454 248832 :=
  splitThree (r:=8454) (h:=248832) (l10068 L) (l10069 L) (l10867 L)


theorem branch00070 {P : Nat → Prop} (L : Laws P) : AtRow P 8454 124416 :=
  splitTwo (r:=8454) (h:=124416) (branch00069 L) (l09324 L)


theorem branch00071 {P : Nat → Prop} (L : Laws P) : AtRow P 8454 41472 :=
  splitThree (r:=8454) (h:=41472) (branch00070 L) (l01872 L) (l06565 L)


theorem branch00072 {P : Nat → Prop} (L : Laws P) : AtRow P 22278 41472 :=
  splitThree (r:=22278) (h:=41472) (l01868 L) (l01869 L) (l01263 L)


theorem branch00073 {P : Nat → Prop} (L : Laws P) : AtRow P 36102 41472 :=
  splitThree (r:=36102) (h:=41472) (l01871 L) (l06563 L) (l06564 L)


theorem branch00074 {P : Nat → Prop} (L : Laws P) : AtRow P 8454 13824 :=
  splitThree (r:=8454) (h:=13824) (branch00071 L) (branch00072 L) (branch00073 L)


theorem branch00075 {P : Nat → Prop} (L : Laws P) : AtRow P 1542 6912 :=
  splitTwo (r:=1542) (h:=6912) (branch00068 L) (branch00074 L)


theorem branch00076 {P : Nat → Prop} (L : Laws P) : AtRow P 4998 6912 :=
  splitThree (r:=4998) (h:=6912) (l00351 L) (l00350 L) (l00352 L)


theorem branch00077 {P : Nat → Prop} (L : Laws P) : AtRow P 1542 3456 :=
  splitTwo (r:=1542) (h:=3456) (branch00075 L) (branch00076 L)


theorem branch00078 {P : Nat → Prop} (L : Laws P) : AtRow P 13062 41472 :=
  splitThree (r:=13062) (h:=41472) (l01820 L) (l01821 L) (l01822 L)


theorem branch00079 {P : Nat → Prop} (L : Laws P) : AtRow P 33798 41472 :=
  splitThree (r:=33798) (h:=41472) (l01823 L) (l01824 L) (l01825 L)


theorem branch00080 {P : Nat → Prop} (L : Laws P) : AtRow P 13062 20736 :=
  splitTwo (r:=13062) (h:=20736) (branch00078 L) (branch00079 L)


theorem branch00081 {P : Nat → Prop} (L : Laws P) : AtRow P 2694 10368 :=
  splitTwo (r:=2694) (h:=10368) (l00345 L) (branch00080 L)


theorem branch00082 {P : Nat → Prop} (L : Laws P) : AtRow P 19974 746496 :=
  splitTwo (r:=19974) (h:=746496) (l11126 L) (l11127 L)


theorem branch00083 {P : Nat → Prop} (L : Laws P) : AtRow P 517638 746496 :=
  splitTwo (r:=517638) (h:=746496) (l11128 L) (l11129 L)


theorem branch00084 {P : Nat → Prop} (L : Laws P) : AtRow P 19974 248832 :=
  splitThree (r:=19974) (h:=248832) (branch00082 L) (l10013 L) (branch00083 L)


theorem branch00085 {P : Nat → Prop} (L : Laws P) : AtRow P 393222 4478976 :=
  splitTwo (r:=393222) (h:=4478976) (l11895 L) (l11896 L)


theorem branch00086 {P : Nat → Prop} (L : Laws P) : AtRow P 393222 1492992 :=
  splitThree (r:=393222) (h:=1492992) (branch00085 L) (l11555 L) (l11556 L)


theorem branch00087 {P : Nat → Prop} (L : Laws P) : AtRow P 393222 746496 :=
  splitTwo (r:=393222) (h:=746496) (branch00086 L) (l11130 L)


theorem branch00088 {P : Nat → Prop} (L : Laws P) : AtRow P 144390 248832 :=
  splitThree (r:=144390) (h:=248832) (l10014 L) (branch00087 L) (l10015 L)


theorem branch00089 {P : Nat → Prop} (L : Laws P) : AtRow P 19974 124416 :=
  splitTwo (r:=19974) (h:=124416) (branch00084 L) (branch00088 L)


theorem branch00090 {P : Nat → Prop} (L : Laws P) : AtRow P 683526 746496 :=
  splitTwo (r:=683526) (h:=746496) (l11131 L) (l11132 L)


theorem branch00091 {P : Nat → Prop} (L : Laws P) : AtRow P 185862 248832 :=
  splitThree (r:=185862) (h:=248832) (l10016 L) (l10017 L) (branch00090 L)


theorem branch00092 {P : Nat → Prop} (L : Laws P) : AtRow P 61446 124416 :=
  splitTwo (r:=61446) (h:=124416) (l09312 L) (branch00091 L)


theorem branch00093 {P : Nat → Prop} (L : Laws P) : AtRow P 19974 41472 :=
  splitThree (r:=19974) (h:=41472) (branch00089 L) (branch00092 L) (l01249 L)


theorem branch00094 {P : Nat → Prop} (L : Laws P) : AtRow P 40710 41472 :=
  splitThree (r:=40710) (h:=41472) (l01250 L) (l06530 L) (l06531 L)


theorem branch00095 {P : Nat → Prop} (L : Laws P) : AtRow P 19974 20736 :=
  splitTwo (r:=19974) (h:=20736) (branch00093 L) (branch00094 L)


theorem branch00096 {P : Nat → Prop} (L : Laws P) : AtRow P 9606 10368 :=
  splitTwo (r:=9606) (h:=10368) (l00346 L) (branch00095 L)


theorem branch00097 {P : Nat → Prop} (L : Laws P) : AtRow P 2694 3456 :=
  splitThree (r:=2694) (h:=3456) (branch00081 L) (l00203 L) (branch00096 L)


theorem branch00098 {P : Nat → Prop} (L : Laws P) : AtRow P 390 1152 :=
  splitThree (r:=390) (h:=1152) (branch00061 L) (branch00077 L) (branch00097 L)


theorem branch00099 {P : Nat → Prop} (L : Laws P) : AtRow P 774 41472 :=
  splitThree (r:=774) (h:=41472) (l02094 L) (l06702 L) (l06703 L)


theorem branch00100 {P : Nat → Prop} (L : Laws P) : AtRow P 14598 41472 :=
  splitThree (r:=14598) (h:=41472) (l06706 L) (l06707 L) (l06708 L)


theorem branch00101 {P : Nat → Prop} (L : Laws P) : AtRow P 28422 41472 :=
  splitThree (r:=28422) (h:=41472) (l02099 L) (l02100 L) (l02101 L)


theorem branch00102 {P : Nat → Prop} (L : Laws P) : AtRow P 774 13824 :=
  splitThree (r:=774) (h:=13824) (branch00099 L) (branch00100 L) (branch00101 L)


theorem branch00103 {P : Nat → Prop} (L : Laws P) : AtRow P 5382 41472 :=
  splitThree (r:=5382) (h:=41472) (l02040 L) (l06662 L) (l06663 L)


theorem branch00104 {P : Nat → Prop} (L : Laws P) : AtRow P 19206 41472 :=
  splitThree (r:=19206) (h:=41472) (l06666 L) (l06667 L) (l06668 L)


theorem branch00105 {P : Nat → Prop} (L : Laws P) : AtRow P 33030 41472 :=
  splitThree (r:=33030) (h:=41472) (l06660 L) (l06661 L) (l02039 L)


theorem branch00106 {P : Nat → Prop} (L : Laws P) : AtRow P 5382 13824 :=
  splitThree (r:=5382) (h:=13824) (branch00103 L) (branch00104 L) (branch00105 L)


theorem branch00107 {P : Nat → Prop} (L : Laws P) : AtRow P 9990 124416 :=
  splitTwo (r:=9990) (h:=124416) (l09368 L) (l09369 L)


theorem branch00108 {P : Nat → Prop} (L : Laws P) : AtRow P 9990 41472 :=
  splitThree (r:=9990) (h:=41472) (branch00107 L) (l06698 L) (l06699 L)


theorem branch00109 {P : Nat → Prop} (L : Laws P) : AtRow P 23814 124416 :=
  splitTwo (r:=23814) (h:=124416) (l09366 L) (l09367 L)


theorem branch00110 {P : Nat → Prop} (L : Laws P) : AtRow P 23814 41472 :=
  splitThree (r:=23814) (h:=41472) (branch00109 L) (l06697 L) (l02087 L)


theorem branch00111 {P : Nat → Prop} (L : Laws P) : AtRow P 37638 41472 :=
  splitThree (r:=37638) (h:=41472) (l02091 L) (l02092 L) (l02093 L)


theorem branch00112 {P : Nat → Prop} (L : Laws P) : AtRow P 9990 13824 :=
  splitThree (r:=9990) (h:=13824) (branch00108 L) (branch00110 L) (branch00111 L)


theorem branch00113 {P : Nat → Prop} (L : Laws P) : AtRow P 774 4608 :=
  splitThree (r:=774) (h:=4608) (branch00102 L) (branch00106 L) (branch00112 L)


theorem branch00114 {P : Nat → Prop} (L : Laws P) : AtRow P 459270 746496 :=
  splitTwo (r:=459270) (h:=746496) (l11174 L) (l11175 L)


theorem branch00115 {P : Nat → Prop} (L : Laws P) : AtRow P 708102 746496 :=
  splitTwo (r:=708102) (h:=746496) (l11176 L) (l11177 L)


theorem branch00116 {P : Nat → Prop} (L : Laws P) : AtRow P 210438 248832 :=
  splitThree (r:=210438) (h:=248832) (l10114 L) (branch00114 L) (branch00115 L)


theorem branch00117 {P : Nat → Prop} (L : Laws P) : AtRow P 86022 124416 :=
  splitTwo (r:=86022) (h:=124416) (l09365 L) (branch00116 L)


theorem branch00118 {P : Nat → Prop} (L : Laws P) : AtRow P 3078 41472 :=
  splitThree (r:=3078) (h:=41472) (l06695 L) (l06696 L) (branch00117 L)


theorem branch00119 {P : Nat → Prop} (L : Laws P) : AtRow P 16902 41472 :=
  splitThree (r:=16902) (h:=41472) (l02088 L) (l02089 L) (l02090 L)


theorem branch00120 {P : Nat → Prop} (L : Laws P) : AtRow P 321030 746496 :=
  splitTwo (r:=321030) (h:=746496) (l11178 L) (l11179 L)


theorem branch00121 {P : Nat → Prop} (L : Laws P) : AtRow P 72198 248832 :=
  splitThree (r:=72198) (h:=248832) (l10115 L) (branch00120 L) (l10889 L)


theorem branch00122 {P : Nat → Prop} (L : Laws P) : AtRow P 72198 124416 :=
  splitTwo (r:=72198) (h:=124416) (branch00121 L) (l09370 L)


theorem branch00123 {P : Nat → Prop} (L : Laws P) : AtRow P 30726 41472 :=
  splitThree (r:=30726) (h:=41472) (l06700 L) (branch00122 L) (l06701 L)


theorem branch00124 {P : Nat → Prop} (L : Laws P) : AtRow P 3078 13824 :=
  splitThree (r:=3078) (h:=13824) (branch00118 L) (branch00119 L) (branch00123 L)


theorem branch00125 {P : Nat → Prop} (L : Laws P) : AtRow P 7686 41472 :=
  splitThree (r:=7686) (h:=41472) (l02096 L) (l02097 L) (l02098 L)


theorem branch00126 {P : Nat → Prop} (L : Laws P) : AtRow P 21510 41472 :=
  splitThree (r:=21510) (h:=41472) (l06704 L) (l02095 L) (l06705 L)


theorem branch00127 {P : Nat → Prop} (L : Laws P) : AtRow P 35334 41472 :=
  splitThree (r:=35334) (h:=41472) (l06709 L) (l06710 L) (l06711 L)


theorem branch00128 {P : Nat → Prop} (L : Laws P) : AtRow P 7686 13824 :=
  splitThree (r:=7686) (h:=13824) (branch00125 L) (branch00126 L) (branch00127 L)


theorem branch00129 {P : Nat → Prop} (L : Laws P) : AtRow P 12294 41472 :=
  splitThree (r:=12294) (h:=41472) (l06658 L) (l02038 L) (l06659 L)


theorem branch00130 {P : Nat → Prop} (L : Laws P) : AtRow P 26118 41472 :=
  splitThree (r:=26118) (h:=41472) (l06664 L) (l02041 L) (l06665 L)


theorem branch00131 {P : Nat → Prop} (L : Laws P) : AtRow P 39942 41472 :=
  splitThree (r:=39942) (h:=41472) (l06669 L) (l06670 L) (l06671 L)


theorem branch00132 {P : Nat → Prop} (L : Laws P) : AtRow P 12294 13824 :=
  splitThree (r:=12294) (h:=13824) (branch00129 L) (branch00130 L) (branch00131 L)


theorem branch00133 {P : Nat → Prop} (L : Laws P) : AtRow P 3078 4608 :=
  splitThree (r:=3078) (h:=4608) (branch00124 L) (branch00128 L) (branch00132 L)


theorem branch00134 {P : Nat → Prop} (L : Laws P) : AtRow P 774 2304 :=
  splitTwo (r:=774) (h:=2304) (branch00113 L) (branch00133 L)


theorem branch00135 {P : Nat → Prop} (L : Laws P) : AtRow P 1926 6912 :=
  splitThree (r:=1926) (h:=6912) (l00370 L) (l00372 L) (l00371 L)


theorem branch00136 {P : Nat → Prop} (L : Laws P) : AtRow P 4230 6912 :=
  splitThree (r:=4230) (h:=6912) (l00377 L) (l00376 L) (l00378 L)


theorem branch00137 {P : Nat → Prop} (L : Laws P) : AtRow P 6534 6912 :=
  splitThree (r:=6534) (h:=6912) (l00374 L) (l00373 L) (l00375 L)


theorem branch00138 {P : Nat → Prop} (L : Laws P) : AtRow P 1926 2304 :=
  splitThree (r:=1926) (h:=2304) (branch00135 L) (branch00136 L) (branch00137 L)


theorem branch00139 {P : Nat → Prop} (L : Laws P) : AtRow P 774 1152 :=
  splitTwo (r:=774) (h:=1152) (branch00134 L) (branch00138 L)


theorem branch00140 {P : Nat → Prop} (L : Laws P) : AtRow P 6 384 :=
  splitThree (r:=6) (h:=384) (branch00034 L) (branch00098 L) (branch00139 L)


theorem branch00141 {P : Nat → Prop} (L : Laws P) : AtRow P 198 82944 :=
  splitThree (r:=198) (h:=82944) (l09343 L) (l09347 L) (l09346 L)


theorem branch00142 {P : Nat → Prop} (L : Laws P) : AtRow P 41670 82944 :=
  splitThree (r:=41670) (h:=82944) (l09345 L) (l09344 L) (l09348 L)


theorem branch00143 {P : Nat → Prop} (L : Laws P) : AtRow P 198 41472 :=
  splitTwo (r:=198) (h:=41472) (branch00141 L) (branch00142 L)


theorem branch00144 {P : Nat → Prop} (L : Laws P) : AtRow P 14022 124416 :=
  splitTwo (r:=14022) (h:=124416) (l09349 L) (l09350 L)


theorem branch00145 {P : Nat → Prop} (L : Laws P) : AtRow P 14022 41472 :=
  splitThree (r:=14022) (h:=41472) (branch00144 L) (l02036 L) (l06649 L)


theorem branch00146 {P : Nat → Prop} (L : Laws P) : AtRow P 110790 124416 :=
  splitTwo (r:=110790) (h:=124416) (l09352 L) (l09353 L)


theorem branch00147 {P : Nat → Prop} (L : Laws P) : AtRow P 27846 41472 :=
  splitThree (r:=27846) (h:=41472) (l06653 L) (l06654 L) (branch00146 L)


theorem branch00148 {P : Nat → Prop} (L : Laws P) : AtRow P 198 13824 :=
  splitThree (r:=198) (h:=13824) (branch00143 L) (branch00145 L) (branch00147 L)


theorem branch00149 {P : Nat → Prop} (L : Laws P) : AtRow P 4806 41472 :=
  splitThree (r:=4806) (h:=41472) (l06685 L) (l06686 L) (l06687 L)


theorem branch00150 {P : Nat → Prop} (L : Laws P) : AtRow P 18630 41472 :=
  splitThree (r:=18630) (h:=41472) (l06692 L) (l02084 L) (l02085 L)


theorem branch00151 {P : Nat → Prop} (L : Laws P) : AtRow P 32454 124416 :=
  splitTwo (r:=32454) (h:=124416) (l09361 L) (l09362 L)


theorem branch00152 {P : Nat → Prop} (L : Laws P) : AtRow P 115398 124416 :=
  splitTwo (r:=115398) (h:=124416) (l09363 L) (l09364 L)


theorem branch00153 {P : Nat → Prop} (L : Laws P) : AtRow P 32454 41472 :=
  splitThree (r:=32454) (h:=41472) (branch00151 L) (l06684 L) (branch00152 L)


theorem branch00154 {P : Nat → Prop} (L : Laws P) : AtRow P 4806 13824 :=
  splitThree (r:=4806) (h:=13824) (branch00149 L) (branch00150 L) (branch00153 L)


theorem branch00155 {P : Nat → Prop} (L : Laws P) : AtRow P 9414 41472 :=
  splitThree (r:=9414) (h:=41472) (l06724 L) (l06725 L) (l06726 L)


theorem branch00156 {P : Nat → Prop} (L : Laws P) : AtRow P 23238 41472 :=
  splitThree (r:=23238) (h:=41472) (l02103 L) (l06714 L) (l06715 L)


theorem branch00157 {P : Nat → Prop} (L : Laws P) : AtRow P 37062 41472 :=
  splitThree (r:=37062) (h:=41472) (l06722 L) (l02107 L) (l06723 L)


theorem branch00158 {P : Nat → Prop} (L : Laws P) : AtRow P 9414 13824 :=
  splitThree (r:=9414) (h:=13824) (branch00155 L) (branch00156 L) (branch00157 L)


theorem branch00159 {P : Nat → Prop} (L : Laws P) : AtRow P 198 4608 :=
  splitThree (r:=198) (h:=4608) (branch00148 L) (branch00154 L) (branch00158 L)


theorem branch00160 {P : Nat → Prop} (L : Laws P) : AtRow P 2502 41472 :=
  splitThree (r:=2502) (h:=41472) (l06712 L) (l06713 L) (l02102 L)


theorem branch00161 {P : Nat → Prop} (L : Laws P) : AtRow P 16326 41472 :=
  splitThree (r:=16326) (h:=41472) (l02106 L) (l06720 L) (l06721 L)


theorem branch00162 {P : Nat → Prop} (L : Laws P) : AtRow P 30150 41472 :=
  splitThree (r:=30150) (h:=41472) (l06727 L) (l06728 L) (l06729 L)


theorem branch00163 {P : Nat → Prop} (L : Laws P) : AtRow P 2502 13824 :=
  splitThree (r:=2502) (h:=13824) (branch00160 L) (branch00161 L) (branch00162 L)


theorem branch00164 {P : Nat → Prop} (L : Laws P) : AtRow P 172998 746496 :=
  splitTwo (r:=172998) (h:=746496) (l11170 L) (l11171 L)


theorem branch00165 {P : Nat → Prop} (L : Laws P) : AtRow P 172998 248832 :=
  splitThree (r:=172998) (h:=248832) (branch00164 L) (l10103 L) (l10104 L)


theorem branch00166 {P : Nat → Prop} (L : Laws P) : AtRow P 48582 124416 :=
  splitTwo (r:=48582) (h:=124416) (l09351 L) (branch00165 L)


theorem branch00167 {P : Nat → Prop} (L : Laws P) : AtRow P 7110 41472 :=
  splitThree (r:=7110) (h:=41472) (l06651 L) (branch00166 L) (l06652 L)


theorem branch00168 {P : Nat → Prop} (L : Laws P) : AtRow P 2094534 8957952 :=
  splitThree (r:=2094534) (h:=8957952) (l11986 L) (l11987 L) (l12067 L)


theorem branch00169 {P : Nat → Prop} (L : Laws P) : AtRow P 2094534 4478976 :=
  splitTwo (r:=2094534) (h:=4478976) (branch00168 L) (l11901 L)


theorem branch00170 {P : Nat → Prop} (L : Laws P) : AtRow P 601542 1492992 :=
  splitThree (r:=601542) (h:=1492992) (l11586 L) (branch00169 L) (l11587 L)


theorem branch00171 {P : Nat → Prop} (L : Laws P) : AtRow P 601542 746496 :=
  splitTwo (r:=601542) (h:=746496) (branch00170 L) (l11167 L)


theorem branch00172 {P : Nat → Prop} (L : Laws P) : AtRow P 103878 248832 :=
  splitThree (r:=103878) (h:=248832) (l10097 L) (l10098 L) (branch00171 L)


theorem branch00173 {P : Nat → Prop} (L : Laws P) : AtRow P 228294 746496 :=
  splitTwo (r:=228294) (h:=746496) (l11168 L) (l11169 L)


theorem branch00174 {P : Nat → Prop} (L : Laws P) : AtRow P 228294 248832 :=
  splitThree (r:=228294) (h:=248832) (branch00173 L) (l10099 L) (l10100 L)


theorem branch00175 {P : Nat → Prop} (L : Laws P) : AtRow P 103878 124416 :=
  splitTwo (r:=103878) (h:=124416) (branch00172 L) (branch00174 L)


theorem branch00176 {P : Nat → Prop} (L : Laws P) : AtRow P 20934 41472 :=
  splitThree (r:=20934) (h:=41472) (l06643 L) (l02034 L) (branch00175 L)


theorem branch00177 {P : Nat → Prop} (L : Laws P) : AtRow P 76230 248832 :=
  splitThree (r:=76230) (h:=248832) (l10874 L) (l10101 L) (l10875 L)


theorem branch00178 {P : Nat → Prop} (L : Laws P) : AtRow P 200646 248832 :=
  splitThree (r:=200646) (h:=248832) (l10876 L) (l10877 L) (l10102 L)


theorem branch00179 {P : Nat → Prop} (L : Laws P) : AtRow P 76230 124416 :=
  splitTwo (r:=76230) (h:=124416) (branch00177 L) (branch00178 L)


theorem branch00180 {P : Nat → Prop} (L : Laws P) : AtRow P 34758 41472 :=
  splitThree (r:=34758) (h:=41472) (l06650 L) (branch00179 L) (l02037 L)


theorem branch00181 {P : Nat → Prop} (L : Laws P) : AtRow P 7110 13824 :=
  splitThree (r:=7110) (h:=13824) (branch00167 L) (branch00176 L) (branch00180 L)


theorem branch00182 {P : Nat → Prop} (L : Laws P) : AtRow P 53190 248832 :=
  splitThree (r:=53190) (h:=248832) (l10883 L) (l10884 L) (l10885 L)


theorem branch00183 {P : Nat → Prop} (L : Laws P) : AtRow P 177606 248832 :=
  splitThree (r:=177606) (h:=248832) (l10886 L) (l10887 L) (l10888 L)


theorem branch00184 {P : Nat → Prop} (L : Laws P) : AtRow P 53190 124416 :=
  splitTwo (r:=53190) (h:=124416) (branch00182 L) (branch00183 L)


theorem branch00185 {P : Nat → Prop} (L : Laws P) : AtRow P 94662 248832 :=
  splitThree (r:=94662) (h:=248832) (l10108 L) (l10109 L) (l10110 L)


theorem branch00186 {P : Nat → Prop} (L : Laws P) : AtRow P 219078 248832 :=
  splitThree (r:=219078) (h:=248832) (l10111 L) (l10112 L) (l10113 L)


theorem branch00187 {P : Nat → Prop} (L : Laws P) : AtRow P 94662 124416 :=
  splitTwo (r:=94662) (h:=124416) (branch00185 L) (branch00186 L)


theorem branch00188 {P : Nat → Prop} (L : Laws P) : AtRow P 11718 41472 :=
  splitThree (r:=11718) (h:=41472) (l06683 L) (branch00184 L) (branch00187 L)


theorem branch00189 {P : Nat → Prop} (L : Laws P) : AtRow P 25542 41472 :=
  splitThree (r:=25542) (h:=41472) (l02079 L) (l02080 L) (l02081 L)


theorem branch00190 {P : Nat → Prop} (L : Laws P) : AtRow P 39366 41472 :=
  splitThree (r:=39366) (h:=41472) (l02086 L) (l06693 L) (l06694 L)


theorem branch00191 {P : Nat → Prop} (L : Laws P) : AtRow P 11718 13824 :=
  splitThree (r:=11718) (h:=13824) (branch00188 L) (branch00189 L) (branch00190 L)


theorem branch00192 {P : Nat → Prop} (L : Laws P) : AtRow P 2502 4608 :=
  splitThree (r:=2502) (h:=4608) (branch00163 L) (branch00181 L) (branch00191 L)


theorem branch00193 {P : Nat → Prop} (L : Laws P) : AtRow P 198 2304 :=
  splitTwo (r:=198) (h:=2304) (branch00159 L) (branch00192 L)


theorem branch00194 {P : Nat → Prop} (L : Laws P) : AtRow P 1350 41472 :=
  splitThree (r:=1350) (h:=41472) (l02076 L) (l02077 L) (l02078 L)


theorem branch00195 {P : Nat → Prop} (L : Laws P) : AtRow P 15174 41472 :=
  splitThree (r:=15174) (h:=41472) (l06688 L) (l06689 L) (l06690 L)


theorem branch00196 {P : Nat → Prop} (L : Laws P) : AtRow P 28998 41472 :=
  splitThree (r:=28998) (h:=41472) (l02082 L) (l02083 L) (l06691 L)


theorem branch00197 {P : Nat → Prop} (L : Laws P) : AtRow P 1350 13824 :=
  splitThree (r:=1350) (h:=13824) (branch00194 L) (branch00195 L) (branch00196 L)


theorem branch00198 {P : Nat → Prop} (L : Laws P) : AtRow P 5958 41472 :=
  splitThree (r:=5958) (h:=41472) (l06718 L) (l02105 L) (l06719 L)


theorem branch00199 {P : Nat → Prop} (L : Laws P) : AtRow P 19782 41472 :=
  splitThree (r:=19782) (h:=41472) (l02108 L) (l02109 L) (l02110 L)


theorem branch00200 {P : Nat → Prop} (L : Laws P) : AtRow P 33606 41472 :=
  splitThree (r:=33606) (h:=41472) (l06716 L) (l06717 L) (l02104 L)


theorem branch00201 {P : Nat → Prop} (L : Laws P) : AtRow P 5958 13824 :=
  splitThree (r:=5958) (h:=13824) (branch00198 L) (branch00199 L) (branch00200 L)


theorem branch00202 {P : Nat → Prop} (L : Laws P) : AtRow P 10566 41472 :=
  splitThree (r:=10566) (h:=41472) (l06644 L) (l02035 L) (l06645 L)


theorem branch00203 {P : Nat → Prop} (L : Laws P) : AtRow P 24390 41472 :=
  splitThree (r:=24390) (h:=41472) (l06646 L) (l06647 L) (l06648 L)


theorem branch00204 {P : Nat → Prop} (L : Laws P) : AtRow P 38214 41472 :=
  splitThree (r:=38214) (h:=41472) (l06655 L) (l06656 L) (l06657 L)


theorem branch00205 {P : Nat → Prop} (L : Laws P) : AtRow P 10566 13824 :=
  splitThree (r:=10566) (h:=13824) (branch00202 L) (branch00203 L) (branch00204 L)


theorem branch00206 {P : Nat → Prop} (L : Laws P) : AtRow P 1350 4608 :=
  splitThree (r:=1350) (h:=4608) (branch00197 L) (branch00201 L) (branch00205 L)


theorem branch00207 {P : Nat → Prop} (L : Laws P) : AtRow P 3654 13824 :=
  splitThree (r:=3654) (h:=13824) (l00772 L) (l00773 L) (l00771 L)


theorem branch00208 {P : Nat → Prop} (L : Laws P) : AtRow P 8262 13824 :=
  splitThree (r:=8262) (h:=13824) (l00782 L) (l00780 L) (l00781 L)


theorem branch00209 {P : Nat → Prop} (L : Laws P) : AtRow P 12870 13824 :=
  splitThree (r:=12870) (h:=13824) (l00783 L) (l00784 L) (l00785 L)


theorem branch00210 {P : Nat → Prop} (L : Laws P) : AtRow P 3654 4608 :=
  splitThree (r:=3654) (h:=4608) (branch00207 L) (branch00208 L) (branch00209 L)


theorem branch00211 {P : Nat → Prop} (L : Laws P) : AtRow P 1350 2304 :=
  splitTwo (r:=1350) (h:=2304) (branch00206 L) (branch00210 L)


theorem branch00212 {P : Nat → Prop} (L : Laws P) : AtRow P 198 1152 :=
  splitTwo (r:=198) (h:=1152) (branch00193 L) (branch00211 L)


theorem branch00213 {P : Nat → Prop} (L : Laws P) : AtRow P 582 13824 :=
  splitThree (r:=582) (h:=13824) (l00706 L) (l00707 L) (l00708 L)


theorem branch00214 {P : Nat → Prop} (L : Laws P) : AtRow P 48966 248832 :=
  splitThree (r:=48966) (h:=248832) (l09918 L) (l09919 L) (l09920 L)


theorem branch00215 {P : Nat → Prop} (L : Laws P) : AtRow P 48966 124416 :=
  splitTwo (r:=48966) (h:=124416) (branch00214 L) (l09269 L)


theorem branch00216 {P : Nat → Prop} (L : Laws P) : AtRow P 214854 248832 :=
  splitThree (r:=214854) (h:=248832) (l09921 L) (l09922 L) (l09923 L)


theorem branch00217 {P : Nat → Prop} (L : Laws P) : AtRow P 90438 124416 :=
  splitTwo (r:=90438) (h:=124416) (l09270 L) (branch00216 L)


theorem branch00218 {P : Nat → Prop} (L : Laws P) : AtRow P 7494 41472 :=
  splitThree (r:=7494) (h:=41472) (l06412 L) (branch00215 L) (branch00217 L)


theorem branch00219 {P : Nat → Prop} (L : Laws P) : AtRow P 21318 41472 :=
  splitThree (r:=21318) (h:=41472) (l06401 L) (l01594 L) (l06402 L)


theorem branch00220 {P : Nat → Prop} (L : Laws P) : AtRow P 35142 41472 :=
  splitThree (r:=35142) (h:=41472) (l06410 L) (l06411 L) (l01597 L)


theorem branch00221 {P : Nat → Prop} (L : Laws P) : AtRow P 7494 13824 :=
  splitThree (r:=7494) (h:=13824) (branch00218 L) (branch00219 L) (branch00220 L)


theorem branch00222 {P : Nat → Prop} (L : Laws P) : AtRow P 582 6912 :=
  splitTwo (r:=582) (h:=6912) (branch00213 L) (branch00221 L)


theorem branch00223 {P : Nat → Prop} (L : Laws P) : AtRow P 4038 41472 :=
  splitThree (r:=4038) (h:=41472) (l06405 L) (l06406 L) (l06407 L)


theorem branch00224 {P : Nat → Prop} (L : Laws P) : AtRow P 17862 41472 :=
  splitThree (r:=17862) (h:=41472) (l06413 L) (l06414 L) (l06415 L)


theorem branch00225 {P : Nat → Prop} (L : Laws P) : AtRow P 31686 41472 :=
  splitThree (r:=31686) (h:=41472) (l01596 L) (l06403 L) (l06404 L)


theorem branch00226 {P : Nat → Prop} (L : Laws P) : AtRow P 4038 13824 :=
  splitThree (r:=4038) (h:=13824) (branch00223 L) (branch00224 L) (branch00225 L)


theorem branch00227 {P : Nat → Prop} (L : Laws P) : AtRow P 1006278 1492992 :=
  splitThree (r:=1006278) (h:=1492992) (l11525 L) (l11526 L) (l11527 L)


theorem branch00228 {P : Nat → Prop} (L : Laws P) : AtRow P 259782 746496 :=
  splitTwo (r:=259782) (h:=746496) (l11092 L) (branch00227 L)


theorem branch00229 {P : Nat → Prop} (L : Laws P) : AtRow P 10950 248832 :=
  splitThree (r:=10950) (h:=248832) (l10841 L) (branch00228 L) (l09916 L)


theorem branch00230 {P : Nat → Prop} (L : Laws P) : AtRow P 10950 124416 :=
  splitTwo (r:=10950) (h:=124416) (branch00229 L) (l09265 L)


theorem branch00231 {P : Nat → Prop} (L : Laws P) : AtRow P 1172166 1492992 :=
  splitThree (r:=1172166) (h:=1492992) (l11528 L) (l11529 L) (l11530 L)


theorem branch00232 {P : Nat → Prop} (L : Laws P) : AtRow P 425670 746496 :=
  splitTwo (r:=425670) (h:=746496) (l11093 L) (branch00231 L)


theorem branch00233 {P : Nat → Prop} (L : Laws P) : AtRow P 176838 248832 :=
  splitThree (r:=176838) (h:=248832) (l10842 L) (branch00232 L) (l09917 L)


theorem branch00234 {P : Nat → Prop} (L : Laws P) : AtRow P 52422 124416 :=
  splitTwo (r:=52422) (h:=124416) (l09266 L) (branch00233 L)


theorem branch00235 {P : Nat → Prop} (L : Laws P) : AtRow P 10950 41472 :=
  splitThree (r:=10950) (h:=41472) (branch00230 L) (branch00234 L) (l01595 L)


theorem branch00236 {P : Nat → Prop} (L : Laws P) : AtRow P 24774 124416 :=
  splitTwo (r:=24774) (h:=124416) (l09267 L) (l09268 L)


theorem branch00237 {P : Nat → Prop} (L : Laws P) : AtRow P 24774 41472 :=
  splitThree (r:=24774) (h:=41472) (branch00236 L) (l06408 L) (l06409 L)


theorem branch00238 {P : Nat → Prop} (L : Laws P) : AtRow P 204486 248832 :=
  splitThree (r:=204486) (h:=248832) (l09924 L) (l09925 L) (l09926 L)


theorem branch00239 {P : Nat → Prop} (L : Laws P) : AtRow P 80070 124416 :=
  splitTwo (r:=80070) (h:=124416) (l09271 L) (branch00238 L)


theorem branch00240 {P : Nat → Prop} (L : Laws P) : AtRow P 51878598 53747712 :=
  splitTwo (r:=51878598) (h:=53747712) (l12107 L) (l12108 L)


theorem branch00241 {P : Nat → Prop} (L : Laws P) : AtRow P 25004742 26873856 :=
  splitTwo (r:=25004742) (h:=26873856) (l12072 L) (branch00240 L)


theorem branch00242 {P : Nat → Prop} (L : Laws P) : AtRow P 7088838 8957952 :=
  splitThree (r:=7088838) (h:=8957952) (l11966 L) (l11967 L) (branch00241 L)


theorem branch00243 {P : Nat → Prop} (L : Laws P) : AtRow P 2609862 4478976 :=
  splitTwo (r:=2609862) (h:=4478976) (l11888 L) (branch00242 L)


theorem branch00244 {P : Nat → Prop} (L : Laws P) : AtRow P 1116870 1492992 :=
  splitThree (r:=1116870) (h:=1492992) (l11531 L) (branch00243 L) (l11532 L)


theorem branch00245 {P : Nat → Prop} (L : Laws P) : AtRow P 370374 746496 :=
  splitTwo (r:=370374) (h:=746496) (l11094 L) (branch00244 L)


theorem branch00246 {P : Nat → Prop} (L : Laws P) : AtRow P 121542 248832 :=
  splitThree (r:=121542) (h:=248832) (l09927 L) (branch00245 L) (l09928 L)


theorem branch00247 {P : Nat → Prop} (L : Laws P) : AtRow P 121542 124416 :=
  splitTwo (r:=121542) (h:=124416) (branch00246 L) (l09272 L)


theorem branch00248 {P : Nat → Prop} (L : Laws P) : AtRow P 38598 41472 :=
  splitThree (r:=38598) (h:=41472) (l06416 L) (branch00239 L) (branch00247 L)


theorem branch00249 {P : Nat → Prop} (L : Laws P) : AtRow P 10950 13824 :=
  splitThree (r:=10950) (h:=13824) (branch00235 L) (branch00237 L) (branch00248 L)


theorem branch00250 {P : Nat → Prop} (L : Laws P) : AtRow P 4038 6912 :=
  splitTwo (r:=4038) (h:=6912) (branch00226 L) (branch00249 L)


theorem branch00251 {P : Nat → Prop} (L : Laws P) : AtRow P 582 3456 :=
  splitTwo (r:=582) (h:=3456) (branch00222 L) (branch00250 L)


theorem branch00252 {P : Nat → Prop} (L : Laws P) : AtRow P 1734 41472 :=
  splitThree (r:=1734) (h:=41472) (l06351 L) (l06352 L) (l06353 L)


theorem branch00253 {P : Nat → Prop} (L : Laws P) : AtRow P 1734 20736 :=
  splitTwo (r:=1734) (h:=20736) (branch00252 L) (l00692 L)


theorem branch00254 {P : Nat → Prop} (L : Laws P) : AtRow P 12102 41472 :=
  splitThree (r:=12102) (h:=41472) (l06354 L) (l06355 L) (l06356 L)


theorem branch00255 {P : Nat → Prop} (L : Laws P) : AtRow P 12102 20736 :=
  splitTwo (r:=12102) (h:=20736) (branch00254 L) (l00693 L)


theorem branch00256 {P : Nat → Prop} (L : Laws P) : AtRow P 1734 10368 :=
  splitTwo (r:=1734) (h:=10368) (branch00253 L) (branch00255 L)


theorem branch00257 {P : Nat → Prop} (L : Laws P) : AtRow P 25926 41472 :=
  splitThree (r:=25926) (h:=41472) (l06357 L) (l06358 L) (l06359 L)


theorem branch00258 {P : Nat → Prop} (L : Laws P) : AtRow P 5190 20736 :=
  splitTwo (r:=5190) (h:=20736) (l00694 L) (branch00257 L)


theorem branch00259 {P : Nat → Prop} (L : Laws P) : AtRow P 15558 41472 :=
  splitThree (r:=15558) (h:=41472) (l06360 L) (l06361 L) (l06362 L)


theorem branch00260 {P : Nat → Prop} (L : Laws P) : AtRow P 15558 20736 :=
  splitTwo (r:=15558) (h:=20736) (branch00259 L) (l00695 L)


theorem branch00261 {P : Nat → Prop} (L : Laws P) : AtRow P 5190 10368 :=
  splitTwo (r:=5190) (h:=10368) (branch00258 L) (branch00260 L)


theorem branch00262 {P : Nat → Prop} (L : Laws P) : AtRow P 1734 3456 :=
  splitThree (r:=1734) (h:=3456) (branch00256 L) (branch00261 L) (l00285 L)


theorem branch00263 {P : Nat → Prop} (L : Laws P) : AtRow P 2886 41472 :=
  splitThree (r:=2886) (h:=41472) (l01584 L) (l01585 L) (l06386 L)


theorem branch00264 {P : Nat → Prop} (L : Laws P) : AtRow P 99654 124416 :=
  splitTwo (r:=99654) (h:=124416) (l09263 L) (l09264 L)


theorem branch00265 {P : Nat → Prop} (L : Laws P) : AtRow P 16710 41472 :=
  splitThree (r:=16710) (h:=41472) (l06394 L) (l01590 L) (branch00264 L)


theorem branch00266 {P : Nat → Prop} (L : Laws P) : AtRow P 30534 41472 :=
  splitThree (r:=30534) (h:=41472) (l06395 L) (l01591 L) (l06396 L)


theorem branch00267 {P : Nat → Prop} (L : Laws P) : AtRow P 2886 13824 :=
  splitThree (r:=2886) (h:=13824) (branch00263 L) (branch00265 L) (branch00266 L)


theorem branch00268 {P : Nat → Prop} (L : Laws P) : AtRow P 9798 13824 :=
  splitThree (r:=9798) (h:=13824) (l00705 L) (l00703 L) (l00704 L)


theorem branch00269 {P : Nat → Prop} (L : Laws P) : AtRow P 2886 6912 :=
  splitTwo (r:=2886) (h:=6912) (branch00267 L) (branch00268 L)


theorem branch00270 {P : Nat → Prop} (L : Laws P) : AtRow P 6342 41472 :=
  splitThree (r:=6342) (h:=41472) (l06390 L) (l06391 L) (l01588 L)


theorem branch00271 {P : Nat → Prop} (L : Laws P) : AtRow P 20166 41472 :=
  splitThree (r:=20166) (h:=41472) (l06397 L) (l06398 L) (l01592 L)


theorem branch00272 {P : Nat → Prop} (L : Laws P) : AtRow P 116934 124416 :=
  splitTwo (r:=116934) (h:=124416) (l09261 L) (l09262 L)


theorem branch00273 {P : Nat → Prop} (L : Laws P) : AtRow P 33990 41472 :=
  splitThree (r:=33990) (h:=41472) (l01587 L) (l06389 L) (branch00272 L)


theorem branch00274 {P : Nat → Prop} (L : Laws P) : AtRow P 6342 13824 :=
  splitThree (r:=6342) (h:=13824) (branch00270 L) (branch00271 L) (branch00273 L)


theorem branch00275 {P : Nat → Prop} (L : Laws P) : AtRow P 13254 41472 :=
  splitThree (r:=13254) (h:=41472) (l06387 L) (l06388 L) (l01586 L)


theorem branch00276 {P : Nat → Prop} (L : Laws P) : AtRow P 27078 41472 :=
  splitThree (r:=27078) (h:=41472) (l01589 L) (l06392 L) (l06393 L)


theorem branch00277 {P : Nat → Prop} (L : Laws P) : AtRow P 40902 41472 :=
  splitThree (r:=40902) (h:=41472) (l01593 L) (l06399 L) (l06400 L)


theorem branch00278 {P : Nat → Prop} (L : Laws P) : AtRow P 13254 13824 :=
  splitThree (r:=13254) (h:=13824) (branch00275 L) (branch00276 L) (branch00277 L)


theorem branch00279 {P : Nat → Prop} (L : Laws P) : AtRow P 6342 6912 :=
  splitTwo (r:=6342) (h:=6912) (branch00274 L) (branch00278 L)


theorem branch00280 {P : Nat → Prop} (L : Laws P) : AtRow P 2886 3456 :=
  splitTwo (r:=2886) (h:=3456) (branch00269 L) (branch00279 L)


theorem branch00281 {P : Nat → Prop} (L : Laws P) : AtRow P 582 1152 :=
  splitThree (r:=582) (h:=1152) (branch00251 L) (branch00262 L) (branch00280 L)


theorem branch00282 {P : Nat → Prop} (L : Laws P) : AtRow P 4422 746496 :=
  splitTwo (r:=4422) (h:=746496) (l11123 L) (l11124 L)


theorem branch00283 {P : Nat → Prop} (L : Laws P) : AtRow P 4422 248832 :=
  splitThree (r:=4422) (h:=248832) (branch00282 L) (l10003 L) (l10004 L)


theorem branch00284 {P : Nat → Prop} (L : Laws P) : AtRow P 1124166 4478976 :=
  splitTwo (r:=1124166) (h:=4478976) (l11893 L) (l11894 L)


theorem branch00285 {P : Nat → Prop} (L : Laws P) : AtRow P 1124166 1492992 :=
  splitThree (r:=1124166) (h:=1492992) (branch00284 L) (l11553 L) (l11554 L)


theorem branch00286 {P : Nat → Prop} (L : Laws P) : AtRow P 377670 746496 :=
  splitTwo (r:=377670) (h:=746496) (l11125 L) (branch00285 L)


theorem branch00287 {P : Nat → Prop} (L : Laws P) : AtRow P 128838 248832 :=
  splitThree (r:=128838) (h:=248832) (l10005 L) (branch00286 L) (l10006 L)


theorem branch00288 {P : Nat → Prop} (L : Laws P) : AtRow P 4422 124416 :=
  splitTwo (r:=4422) (h:=124416) (branch00283 L) (branch00287 L)


theorem branch00289 {P : Nat → Prop} (L : Laws P) : AtRow P 4422 41472 :=
  splitThree (r:=4422) (h:=41472) (branch00288 L) (l06528 L) (l01246 L)


theorem branch00290 {P : Nat → Prop} (L : Laws P) : AtRow P 4422 20736 :=
  splitTwo (r:=4422) (h:=20736) (branch00289 L) (l00739 L)


theorem branch00291 {P : Nat → Prop} (L : Laws P) : AtRow P 222150 248832 :=
  splitThree (r:=222150) (h:=248832) (l10007 L) (l10853 L) (l10008 L)


theorem branch00292 {P : Nat → Prop} (L : Laws P) : AtRow P 97734 124416 :=
  splitTwo (r:=97734) (h:=124416) (l09309 L) (branch00291 L)


theorem branch00293 {P : Nat → Prop} (L : Laws P) : AtRow P 14790 41472 :=
  splitThree (r:=14790) (h:=41472) (l06529 L) (l01247 L) (branch00292 L)


theorem branch00294 {P : Nat → Prop} (L : Laws P) : AtRow P 35526 248832 :=
  splitThree (r:=35526) (h:=248832) (l10009 L) (l10854 L) (l10010 L)


theorem branch00295 {P : Nat → Prop} (L : Laws P) : AtRow P 35526 124416 :=
  splitTwo (r:=35526) (h:=124416) (branch00294 L) (l09310 L)


theorem branch00296 {P : Nat → Prop} (L : Laws P) : AtRow P 201414 248832 :=
  splitThree (r:=201414) (h:=248832) (l10011 L) (l10855 L) (l10012 L)


theorem branch00297 {P : Nat → Prop} (L : Laws P) : AtRow P 76998 124416 :=
  splitTwo (r:=76998) (h:=124416) (l09311 L) (branch00296 L)


theorem branch00298 {P : Nat → Prop} (L : Laws P) : AtRow P 35526 41472 :=
  splitThree (r:=35526) (h:=41472) (branch00295 L) (branch00297 L) (l01248 L)


theorem branch00299 {P : Nat → Prop} (L : Laws P) : AtRow P 14790 20736 :=
  splitTwo (r:=14790) (h:=20736) (branch00293 L) (branch00298 L)


theorem branch00300 {P : Nat → Prop} (L : Laws P) : AtRow P 4422 10368 :=
  splitTwo (r:=4422) (h:=10368) (branch00290 L) (branch00299 L)


theorem branch00301 {P : Nat → Prop} (L : Laws P) : AtRow P 7878 41472 :=
  splitThree (r:=7878) (h:=41472) (l01811 L) (l01812 L) (l01813 L)


theorem branch00302 {P : Nat → Prop} (L : Laws P) : AtRow P 28614 41472 :=
  splitThree (r:=28614) (h:=41472) (l01814 L) (l01815 L) (l01816 L)


theorem branch00303 {P : Nat → Prop} (L : Laws P) : AtRow P 7878 20736 :=
  splitTwo (r:=7878) (h:=20736) (branch00301 L) (branch00302 L)


theorem branch00304 {P : Nat → Prop} (L : Laws P) : AtRow P 18246 41472 :=
  splitThree (r:=18246) (h:=41472) (l01817 L) (l01818 L) (l01819 L)


theorem branch00305 {P : Nat → Prop} (L : Laws P) : AtRow P 18246 20736 :=
  splitTwo (r:=18246) (h:=20736) (branch00304 L) (l00740 L)


theorem branch00306 {P : Nat → Prop} (L : Laws P) : AtRow P 7878 10368 :=
  splitTwo (r:=7878) (h:=10368) (branch00303 L) (branch00305 L)


theorem branch00307 {P : Nat → Prop} (L : Laws P) : AtRow P 966 3456 :=
  splitThree (r:=966) (h:=3456) (l00202 L) (branch00300 L) (branch00306 L)


theorem branch00308 {P : Nat → Prop} (L : Laws P) : AtRow P 2118 13824 :=
  splitThree (r:=2118) (h:=13824) (l00741 L) (l00742 L) (l00743 L)


theorem branch00309 {P : Nat → Prop} (L : Laws P) : AtRow P 50502 248832 :=
  splitThree (r:=50502) (h:=248832) (l10037 L) (l10038 L) (l10039 L)


theorem branch00310 {P : Nat → Prop} (L : Laws P) : AtRow P 174918 248832 :=
  splitThree (r:=174918) (h:=248832) (l10040 L) (l10041 L) (l10042 L)


theorem branch00311 {P : Nat → Prop} (L : Laws P) : AtRow P 50502 124416 :=
  splitTwo (r:=50502) (h:=124416) (branch00309 L) (branch00310 L)


theorem branch00312 {P : Nat → Prop} (L : Laws P) : AtRow P 32688966 53747712 :=
  splitTwo (r:=32688966) (h:=53747712) (l12111 L) (l12112 L)


theorem branch00313 {P : Nat → Prop} (L : Laws P) : AtRow P 5815110 26873856 :=
  splitTwo (r:=5815110) (h:=26873856) (l12074 L) (branch00312 L)


theorem branch00314 {P : Nat → Prop} (L : Laws P) : AtRow P 50604870 53747712 :=
  splitTwo (r:=50604870) (h:=53747712) (l12113 L) (l12114 L)


theorem branch00315 {P : Nat → Prop} (L : Laws P) : AtRow P 23731014 26873856 :=
  splitTwo (r:=23731014) (h:=26873856) (l12075 L) (branch00314 L)


theorem branch00316 {P : Nat → Prop} (L : Laws P) : AtRow P 5815110 8957952 :=
  splitThree (r:=5815110) (h:=8957952) (branch00313 L) (l11976 L) (branch00315 L)


theorem branch00317 {P : Nat → Prop} (L : Laws P) : AtRow P 1336134 4478976 :=
  splitTwo (r:=1336134) (h:=4478976) (l11898 L) (branch00316 L)


theorem branch00318 {P : Nat → Prop} (L : Laws P) : AtRow P 1336134 1492992 :=
  splitThree (r:=1336134) (h:=1492992) (branch00317 L) (l11563 L) (l11564 L)


theorem branch00319 {P : Nat → Prop} (L : Laws P) : AtRow P 589638 746496 :=
  splitTwo (r:=589638) (h:=746496) (l11144 L) (branch00318 L)


theorem branch00320 {P : Nat → Prop} (L : Laws P) : AtRow P 91974 248832 :=
  splitThree (r:=91974) (h:=248832) (l10043 L) (l10044 L) (branch00319 L)


theorem branch00321 {P : Nat → Prop} (L : Laws P) : AtRow P 216390 746496 :=
  splitTwo (r:=216390) (h:=746496) (l11145 L) (l11146 L)


theorem branch00322 {P : Nat → Prop} (L : Laws P) : AtRow P 216390 248832 :=
  splitThree (r:=216390) (h:=248832) (branch00321 L) (l10045 L) (l10046 L)


theorem branch00323 {P : Nat → Prop} (L : Laws P) : AtRow P 91974 124416 :=
  splitTwo (r:=91974) (h:=124416) (branch00320 L) (branch00322 L)


theorem branch00324 {P : Nat → Prop} (L : Laws P) : AtRow P 9030 41472 :=
  splitThree (r:=9030) (h:=41472) (l06546 L) (branch00311 L) (branch00323 L)


theorem branch00325 {P : Nat → Prop} (L : Laws P) : AtRow P 271686 8957952 :=
  splitThree (r:=271686) (h:=8957952) (l11973 L) (l11974 L) (l11975 L)


theorem branch00326 {P : Nat → Prop} (L : Laws P) : AtRow P 271686 4478976 :=
  splitTwo (r:=271686) (h:=4478976) (branch00325 L) (l11897 L)


theorem branch00327 {P : Nat → Prop} (L : Laws P) : AtRow P 271686 1492992 :=
  splitThree (r:=271686) (h:=1492992) (branch00326 L) (l11852 L) (l11559 L)


theorem branch00328 {P : Nat → Prop} (L : Laws P) : AtRow P 271686 746496 :=
  splitTwo (r:=271686) (h:=746496) (branch00327 L) (l11138 L)


theorem branch00329 {P : Nat → Prop} (L : Laws P) : AtRow P 1267014 1492992 :=
  splitThree (r:=1267014) (h:=1492992) (l11560 L) (l11561 L) (l11562 L)


theorem branch00330 {P : Nat → Prop} (L : Laws P) : AtRow P 520518 746496 :=
  splitTwo (r:=520518) (h:=746496) (l11139 L) (branch00329 L)


theorem branch00331 {P : Nat → Prop} (L : Laws P) : AtRow P 22854 248832 :=
  splitThree (r:=22854) (h:=248832) (l10860 L) (branch00328 L) (branch00330 L)


theorem branch00332 {P : Nat → Prop} (L : Laws P) : AtRow P 147270 746496 :=
  splitTwo (r:=147270) (h:=746496) (l11140 L) (l11141 L)


theorem branch00333 {P : Nat → Prop} (L : Laws P) : AtRow P 644934 746496 :=
  splitTwo (r:=644934) (h:=746496) (l11142 L) (l11143 L)


theorem branch00334 {P : Nat → Prop} (L : Laws P) : AtRow P 147270 248832 :=
  splitThree (r:=147270) (h:=248832) (branch00332 L) (l10861 L) (branch00333 L)


theorem branch00335 {P : Nat → Prop} (L : Laws P) : AtRow P 22854 124416 :=
  splitTwo (r:=22854) (h:=124416) (branch00331 L) (branch00334 L)


theorem branch00336 {P : Nat → Prop} (L : Laws P) : AtRow P 22854 41472 :=
  splitThree (r:=22854) (h:=41472) (branch00335 L) (l01253 L) (l01831 L)


theorem branch00337 {P : Nat → Prop} (L : Laws P) : AtRow P 36678 248832 :=
  splitThree (r:=36678) (h:=248832) (l10032 L) (l10033 L) (l10862 L)


theorem branch00338 {P : Nat → Prop} (L : Laws P) : AtRow P 161094 248832 :=
  splitThree (r:=161094) (h:=248832) (l10034 L) (l10035 L) (l10036 L)


theorem branch00339 {P : Nat → Prop} (L : Laws P) : AtRow P 36678 124416 :=
  splitTwo (r:=36678) (h:=124416) (branch00337 L) (branch00338 L)


theorem branch00340 {P : Nat → Prop} (L : Laws P) : AtRow P 36678 41472 :=
  splitThree (r:=36678) (h:=41472) (branch00339 L) (l06544 L) (l06545 L)


theorem branch00341 {P : Nat → Prop} (L : Laws P) : AtRow P 9030 13824 :=
  splitThree (r:=9030) (h:=13824) (branch00324 L) (branch00336 L) (branch00340 L)


theorem branch00342 {P : Nat → Prop} (L : Laws P) : AtRow P 2118 6912 :=
  splitTwo (r:=2118) (h:=6912) (branch00308 L) (branch00341 L)


theorem branch00343 {P : Nat → Prop} (L : Laws P) : AtRow P 5574 41472 :=
  splitThree (r:=5574) (h:=41472) (l06538 L) (l06539 L) (l06540 L)


theorem branch00344 {P : Nat → Prop} (L : Laws P) : AtRow P 19398 41472 :=
  splitThree (r:=19398) (h:=41472) (l01836 L) (l01837 L) (l01838 L)


theorem branch00345 {P : Nat → Prop} (L : Laws P) : AtRow P 33222 41472 :=
  splitThree (r:=33222) (h:=41472) (l01255 L) (l01834 L) (l01835 L)


theorem branch00346 {P : Nat → Prop} (L : Laws P) : AtRow P 5574 13824 :=
  splitThree (r:=5574) (h:=13824) (branch00343 L) (branch00344 L) (branch00345 L)


theorem branch00347 {P : Nat → Prop} (L : Laws P) : AtRow P 12486 41472 :=
  splitThree (r:=12486) (h:=41472) (l01832 L) (l01833 L) (l01254 L)


theorem branch00348 {P : Nat → Prop} (L : Laws P) : AtRow P 26310 41472 :=
  splitThree (r:=26310) (h:=41472) (l06541 L) (l06542 L) (l06543 L)


theorem branch00349 {P : Nat → Prop} (L : Laws P) : AtRow P 40134 41472 :=
  splitThree (r:=40134) (h:=41472) (l06547 L) (l06548 L) (l06549 L)


theorem branch00350 {P : Nat → Prop} (L : Laws P) : AtRow P 12486 13824 :=
  splitThree (r:=12486) (h:=13824) (branch00347 L) (branch00348 L) (branch00349 L)


theorem branch00351 {P : Nat → Prop} (L : Laws P) : AtRow P 5574 6912 :=
  splitTwo (r:=5574) (h:=6912) (branch00346 L) (branch00350 L)


theorem branch00352 {P : Nat → Prop} (L : Laws P) : AtRow P 2118 3456 :=
  splitTwo (r:=2118) (h:=3456) (branch00342 L) (branch00351 L)


theorem branch00353 {P : Nat → Prop} (L : Laws P) : AtRow P 44742 248832 :=
  splitThree (r:=44742) (h:=248832) (l10869 L) (l10075 L) (l10076 L)


theorem branch00354 {P : Nat → Prop} (L : Laws P) : AtRow P 44742 124416 :=
  splitTwo (r:=44742) (h:=124416) (branch00353 L) (l09325 L)


theorem branch00355 {P : Nat → Prop} (L : Laws P) : AtRow P 210630 248832 :=
  splitThree (r:=210630) (h:=248832) (l10077 L) (l10870 L) (l10078 L)


theorem branch00356 {P : Nat → Prop} (L : Laws P) : AtRow P 86214 124416 :=
  splitTwo (r:=86214) (h:=124416) (l09326 L) (branch00355 L)


theorem branch00357 {P : Nat → Prop} (L : Laws P) : AtRow P 3270 41472 :=
  splitThree (r:=3270) (h:=41472) (l01874 L) (branch00354 L) (branch00356 L)


theorem branch00358 {P : Nat → Prop} (L : Laws P) : AtRow P 17094 41472 :=
  splitThree (r:=17094) (h:=41472) (l01878 L) (l06570 L) (l06571 L)


theorem branch00359 {P : Nat → Prop} (L : Laws P) : AtRow P 30918 41472 :=
  splitThree (r:=30918) (h:=41472) (l06576 L) (l06577 L) (l06578 L)


theorem branch00360 {P : Nat → Prop} (L : Laws P) : AtRow P 3270 13824 :=
  splitThree (r:=3270) (h:=13824) (branch00357 L) (branch00358 L) (branch00359 L)


theorem branch00361 {P : Nat → Prop} (L : Laws P) : AtRow P 10182 41472 :=
  splitThree (r:=10182) (h:=41472) (l06573 L) (l06574 L) (l06575 L)


theorem branch00362 {P : Nat → Prop} (L : Laws P) : AtRow P 106950 124416 :=
  splitTwo (r:=106950) (h:=124416) (l09327 L) (l09328 L)


theorem branch00363 {P : Nat → Prop} (L : Laws P) : AtRow P 24006 41472 :=
  splitThree (r:=24006) (h:=41472) (l06567 L) (l01875 L) (branch00362 L)


theorem branch00364 {P : Nat → Prop} (L : Laws P) : AtRow P 37830 41472 :=
  splitThree (r:=37830) (h:=41472) (l01879 L) (l01880 L) (l06572 L)


theorem branch00365 {P : Nat → Prop} (L : Laws P) : AtRow P 10182 13824 :=
  splitThree (r:=10182) (h:=13824) (branch00361 L) (branch00363 L) (branch00364 L)


theorem branch00366 {P : Nat → Prop} (L : Laws P) : AtRow P 3270 6912 :=
  splitTwo (r:=3270) (h:=6912) (branch00360 L) (branch00365 L)


theorem branch00367 {P : Nat → Prop} (L : Laws P) : AtRow P 6726 13824 :=
  splitThree (r:=6726) (h:=13824) (l00751 L) (l00752 L) (l00750 L)


theorem branch00368 {P : Nat → Prop} (L : Laws P) : AtRow P 13638 248832 :=
  splitThree (r:=13638) (h:=248832) (l10079 L) (l10080 L) (l10871 L)


theorem branch00369 {P : Nat → Prop} (L : Laws P) : AtRow P 13638 124416 :=
  splitTwo (r:=13638) (h:=124416) (branch00368 L) (l09329 L)


theorem branch00370 {P : Nat → Prop} (L : Laws P) : AtRow P 13638 41472 :=
  splitThree (r:=13638) (h:=41472) (branch00369 L) (l06568 L) (l01876 L)


theorem branch00371 {P : Nat → Prop} (L : Laws P) : AtRow P 27462 41472 :=
  splitThree (r:=27462) (h:=41472) (l01264 L) (l06569 L) (l01877 L)


theorem branch00372 {P : Nat → Prop} (L : Laws P) : AtRow P 41286 41472 :=
  splitThree (r:=41286) (h:=41472) (l06579 L) (l01881 L) (l06580 L)


theorem branch00373 {P : Nat → Prop} (L : Laws P) : AtRow P 13638 13824 :=
  splitThree (r:=13638) (h:=13824) (branch00370 L) (branch00371 L) (branch00372 L)


theorem branch00374 {P : Nat → Prop} (L : Laws P) : AtRow P 6726 6912 :=
  splitTwo (r:=6726) (h:=6912) (branch00367 L) (branch00373 L)


theorem branch00375 {P : Nat → Prop} (L : Laws P) : AtRow P 3270 3456 :=
  splitTwo (r:=3270) (h:=3456) (branch00366 L) (branch00374 L)


theorem branch00376 {P : Nat → Prop} (L : Laws P) : AtRow P 966 1152 :=
  splitThree (r:=966) (h:=1152) (branch00307 L) (branch00352 L) (branch00375 L)


theorem branch00377 {P : Nat → Prop} (L : Laws P) : AtRow P 198 384 :=
  splitThree (r:=198) (h:=384) (branch00212 L) (branch00281 L) (branch00376 L)


theorem branch00378 {P : Nat → Prop} (L : Laws P) : AtRow P 6 192 :=
  splitTwo (r:=6) (h:=192) (branch00140 L) (branch00377 L)


theorem branch00379 {P : Nat → Prop} (L : Laws P) : AtRow P 102 1152 :=
  splitThree (r:=102) (h:=1152) (l00124 L) (l00125 L) (l00126 L)


theorem branch00380 {P : Nat → Prop} (L : Laws P) : AtRow P 486 1152 :=
  splitThree (r:=486) (h:=1152) (l00128 L) (l00129 L) (l00127 L)


theorem branch00381 {P : Nat → Prop} (L : Laws P) : AtRow P 870 1152 :=
  splitThree (r:=870) (h:=1152) (l00121 L) (l00122 L) (l00123 L)


theorem branch00382 {P : Nat → Prop} (L : Laws P) : AtRow P 102 384 :=
  splitThree (r:=102) (h:=384) (branch00379 L) (branch00380 L) (branch00381 L)


theorem branch00383 {P : Nat → Prop} (L : Laws P) : AtRow P 294 41472 :=
  splitThree (r:=294) (h:=41472) (l06370 L) (l01558 L) (l01559 L)


theorem branch00384 {P : Nat → Prop} (L : Laws P) : AtRow P 14118 124416 :=
  splitTwo (r:=14118) (h:=124416) (l09259 L) (l09260 L)


theorem branch00385 {P : Nat → Prop} (L : Laws P) : AtRow P 14118 41472 :=
  splitThree (r:=14118) (h:=41472) (branch00384 L) (l01568 L) (l06374 L)


theorem branch00386 {P : Nat → Prop} (L : Laws P) : AtRow P 27942 41472 :=
  splitThree (r:=27942) (h:=41472) (l01569 L) (l01570 L) (l01571 L)


theorem branch00387 {P : Nat → Prop} (L : Laws P) : AtRow P 294 13824 :=
  splitThree (r:=294) (h:=13824) (branch00383 L) (branch00385 L) (branch00386 L)


theorem branch00388 {P : Nat → Prop} (L : Laws P) : AtRow P 4902 41472 :=
  splitThree (r:=4902) (h:=41472) (l06421 L) (l06422 L) (l01621 L)


theorem branch00389 {P : Nat → Prop} (L : Laws P) : AtRow P 18726 248832 :=
  splitThree (r:=18726) (h:=248832) (l09935 L) (l10843 L) (l09936 L)


theorem branch00390 {P : Nat → Prop} (L : Laws P) : AtRow P 101670 248832 :=
  splitThree (r:=101670) (h:=248832) (l09941 L) (l09942 L) (l09943 L)


theorem branch00391 {P : Nat → Prop} (L : Laws P) : AtRow P 433446 746496 :=
  splitTwo (r:=433446) (h:=746496) (l11103 L) (l11104 L)


theorem branch00392 {P : Nat → Prop} (L : Laws P) : AtRow P 682278 746496 :=
  splitTwo (r:=682278) (h:=746496) (l11105 L) (l11106 L)


theorem branch00393 {P : Nat → Prop} (L : Laws P) : AtRow P 184614 248832 :=
  splitThree (r:=184614) (h:=248832) (l09940 L) (branch00391 L) (branch00392 L)


theorem branch00394 {P : Nat → Prop} (L : Laws P) : AtRow P 18726 82944 :=
  splitThree (r:=18726) (h:=82944) (branch00389 L) (branch00390 L) (branch00393 L)


theorem branch00395 {P : Nat → Prop} (L : Laws P) : AtRow P 60198 1492992 :=
  splitThree (r:=60198) (h:=1492992) (l11533 L) (l11534 L) (l11535 L)


theorem branch00396 {P : Nat → Prop} (L : Laws P) : AtRow P 60198 746496 :=
  splitTwo (r:=60198) (h:=746496) (branch00395 L) (l11101 L)


theorem branch00397 {P : Nat → Prop} (L : Laws P) : AtRow P 1055526 1492992 :=
  splitThree (r:=1055526) (h:=1492992) (l11536 L) (l11537 L) (l11538 L)


theorem branch00398 {P : Nat → Prop} (L : Laws P) : AtRow P 309030 746496 :=
  splitTwo (r:=309030) (h:=746496) (l11102 L) (branch00397 L)


theorem branch00399 {P : Nat → Prop} (L : Laws P) : AtRow P 60198 248832 :=
  splitThree (r:=60198) (h:=248832) (branch00396 L) (branch00398 L) (l09939 L)


theorem branch00400 {P : Nat → Prop} (L : Laws P) : AtRow P 143142 248832 :=
  splitThree (r:=143142) (h:=248832) (l09937 L) (l09938 L) (l10844 L)


theorem branch00401 {P : Nat → Prop} (L : Laws P) : AtRow P 226086 248832 :=
  splitThree (r:=226086) (h:=248832) (l09944 L) (l09945 L) (l09946 L)


theorem branch00402 {P : Nat → Prop} (L : Laws P) : AtRow P 60198 82944 :=
  splitThree (r:=60198) (h:=82944) (branch00399 L) (branch00400 L) (branch00401 L)


theorem branch00403 {P : Nat → Prop} (L : Laws P) : AtRow P 18726 41472 :=
  splitTwo (r:=18726) (h:=41472) (branch00394 L) (branch00402 L)


theorem branch00404 {P : Nat → Prop} (L : Laws P) : AtRow P 32550 41472 :=
  splitThree (r:=32550) (h:=41472) (l01620 L) (l06419 L) (l06420 L)


theorem branch00405 {P : Nat → Prop} (L : Laws P) : AtRow P 4902 13824 :=
  splitThree (r:=4902) (h:=13824) (branch00388 L) (branch00403 L) (branch00404 L)


theorem branch00406 {P : Nat → Prop} (L : Laws P) : AtRow P 9510 41472 :=
  splitThree (r:=9510) (h:=41472) (l06366 L) (l01553 L) (l06367 L)


theorem branch00407 {P : Nat → Prop} (L : Laws P) : AtRow P 23334 41472 :=
  splitThree (r:=23334) (h:=41472) (l01541 L) (l01542 L) (l01543 L)


theorem branch00408 {P : Nat → Prop} (L : Laws P) : AtRow P 37158 41472 :=
  splitThree (r:=37158) (h:=41472) (l01550 L) (l01551 L) (l01552 L)


theorem branch00409 {P : Nat → Prop} (L : Laws P) : AtRow P 9510 13824 :=
  splitThree (r:=9510) (h:=13824) (branch00406 L) (branch00407 L) (branch00408 L)


theorem branch00410 {P : Nat → Prop} (L : Laws P) : AtRow P 294 4608 :=
  splitThree (r:=294) (h:=4608) (branch00387 L) (branch00405 L) (branch00409 L)


theorem branch00411 {P : Nat → Prop} (L : Laws P) : AtRow P 2598 13824 :=
  splitThree (r:=2598) (h:=13824) (l00696 L) (l00698 L) (l00699 L)


theorem branch00412 {P : Nat → Prop} (L : Laws P) : AtRow P 7206 13824 :=
  splitThree (r:=7206) (h:=13824) (l00702 L) (l00700 L) (l00701 L)


theorem branch00413 {P : Nat → Prop} (L : Laws P) : AtRow P 11814 13824 :=
  splitThree (r:=11814) (h:=13824) (l00709 L) (l00710 L) (l00711 L)


theorem branch00414 {P : Nat → Prop} (L : Laws P) : AtRow P 2598 4608 :=
  splitThree (r:=2598) (h:=4608) (branch00411 L) (branch00412 L) (branch00413 L)


theorem branch00415 {P : Nat → Prop} (L : Laws P) : AtRow P 294 2304 :=
  splitTwo (r:=294) (h:=2304) (branch00410 L) (branch00414 L)


theorem branch00416 {P : Nat → Prop} (L : Laws P) : AtRow P 1446 41472 :=
  splitThree (r:=1446) (h:=41472) (l01616 L) (l06417 L) (l06418 L)


theorem branch00417 {P : Nat → Prop} (L : Laws P) : AtRow P 56742 248832 :=
  splitThree (r:=56742) (h:=248832) (l09929 L) (l09930 L) (l09931 L)


theorem branch00418 {P : Nat → Prop} (L : Laws P) : AtRow P 56742 124416 :=
  splitTwo (r:=56742) (h:=124416) (branch00417 L) (l09273 L)


theorem branch00419 {P : Nat → Prop} (L : Laws P) : AtRow P 15270 41472 :=
  splitThree (r:=15270) (h:=41472) (l06423 L) (branch00418 L) (l06424 L)


theorem branch00420 {P : Nat → Prop} (L : Laws P) : AtRow P 29094 746496 :=
  splitTwo (r:=29094) (h:=746496) (l11095 L) (l11096 L)


theorem branch00421 {P : Nat → Prop} (L : Laws P) : AtRow P 526758 746496 :=
  splitTwo (r:=526758) (h:=746496) (l11097 L) (l11098 L)


theorem branch00422 {P : Nat → Prop} (L : Laws P) : AtRow P 29094 248832 :=
  splitThree (r:=29094) (h:=248832) (branch00420 L) (l09932 L) (branch00421 L)


theorem branch00423 {P : Nat → Prop} (L : Laws P) : AtRow P 29094 124416 :=
  splitTwo (r:=29094) (h:=124416) (branch00422 L) (l09274 L)


theorem branch00424 {P : Nat → Prop} (L : Laws P) : AtRow P 443814 746496 :=
  splitTwo (r:=443814) (h:=746496) (l11099 L) (l11100 L)


theorem branch00425 {P : Nat → Prop} (L : Laws P) : AtRow P 194982 248832 :=
  splitThree (r:=194982) (h:=248832) (l09933 L) (branch00424 L) (l09934 L)


theorem branch00426 {P : Nat → Prop} (L : Laws P) : AtRow P 70566 124416 :=
  splitTwo (r:=70566) (h:=124416) (l09275 L) (branch00425 L)


theorem branch00427 {P : Nat → Prop} (L : Laws P) : AtRow P 29094 41472 :=
  splitThree (r:=29094) (h:=41472) (branch00423 L) (branch00426 L) (l06425 L)


theorem branch00428 {P : Nat → Prop} (L : Laws P) : AtRow P 1446 13824 :=
  splitThree (r:=1446) (h:=13824) (branch00416 L) (branch00419 L) (branch00427 L)


theorem branch00429 {P : Nat → Prop} (L : Laws P) : AtRow P 6054 41472 :=
  splitThree (r:=6054) (h:=41472) (l01547 L) (l01548 L) (l01549 L)


theorem branch00430 {P : Nat → Prop} (L : Laws P) : AtRow P 19878 41472 :=
  splitThree (r:=19878) (h:=41472) (l01554 L) (l06368 L) (l06369 L)


theorem branch00431 {P : Nat → Prop} (L : Laws P) : AtRow P 33702 41472 :=
  splitThree (r:=33702) (h:=41472) (l06363 L) (l06364 L) (l06365 L)


theorem branch00432 {P : Nat → Prop} (L : Laws P) : AtRow P 6054 13824 :=
  splitThree (r:=6054) (h:=13824) (branch00429 L) (branch00430 L) (branch00431 L)


theorem branch00433 {P : Nat → Prop} (L : Laws P) : AtRow P 10662 41472 :=
  splitThree (r:=10662) (h:=41472) (l01560 L) (l06371 L) (l06372 L)


theorem branch00434 {P : Nat → Prop} (L : Laws P) : AtRow P 18147750 26873856 :=
  splitTwo (r:=18147750) (h:=26873856) (l12070 L) (l12071 L)


theorem branch00435 {P : Nat → Prop} (L : Laws P) : AtRow P 231846 8957952 :=
  splitThree (r:=231846) (h:=8957952) (l11964 L) (l11965 L) (branch00434 L)


theorem branch00436 {P : Nat → Prop} (L : Laws P) : AtRow P 231846 4478976 :=
  splitTwo (r:=231846) (h:=4478976) (branch00435 L) (l11887 L)


theorem branch00437 {P : Nat → Prop} (L : Laws P) : AtRow P 231846 1492992 :=
  splitThree (r:=231846) (h:=1492992) (branch00436 L) (l11523 L) (l11524 L)


theorem branch00438 {P : Nat → Prop} (L : Laws P) : AtRow P 231846 746496 :=
  splitTwo (r:=231846) (h:=746496) (branch00437 L) (l11091 L)


theorem branch00439 {P : Nat → Prop} (L : Laws P) : AtRow P 231846 248832 :=
  splitThree (r:=231846) (h:=248832) (branch00438 L) (l09908 L) (l09909 L)


theorem branch00440 {P : Nat → Prop} (L : Laws P) : AtRow P 107430 124416 :=
  splitTwo (r:=107430) (h:=124416) (l09258 L) (branch00439 L)


theorem branch00441 {P : Nat → Prop} (L : Laws P) : AtRow P 24486 41472 :=
  splitThree (r:=24486) (h:=41472) (l01567 L) (l06373 L) (branch00440 L)


theorem branch00442 {P : Nat → Prop} (L : Laws P) : AtRow P 38310 41472 :=
  splitThree (r:=38310) (h:=41472) (l01575 L) (l01576 L) (l01577 L)


theorem branch00443 {P : Nat → Prop} (L : Laws P) : AtRow P 10662 13824 :=
  splitThree (r:=10662) (h:=13824) (branch00433 L) (branch00441 L) (branch00442 L)


theorem branch00444 {P : Nat → Prop} (L : Laws P) : AtRow P 1446 4608 :=
  splitThree (r:=1446) (h:=4608) (branch00428 L) (branch00432 L) (branch00443 L)


theorem branch00445 {P : Nat → Prop} (L : Laws P) : AtRow P 3750 41472 :=
  splitThree (r:=3750) (h:=41472) (l01564 L) (l01565 L) (l01566 L)


theorem branch00446 {P : Nat → Prop} (L : Laws P) : AtRow P 17574 41472 :=
  splitThree (r:=17574) (h:=41472) (l01572 L) (l01573 L) (l01574 L)


theorem branch00447 {P : Nat → Prop} (L : Laws P) : AtRow P 31398 41472 :=
  splitThree (r:=31398) (h:=41472) (l01561 L) (l01562 L) (l01563 L)


theorem branch00448 {P : Nat → Prop} (L : Laws P) : AtRow P 3750 13824 :=
  splitThree (r:=3750) (h:=13824) (branch00445 L) (branch00446 L) (branch00447 L)


theorem branch00449 {P : Nat → Prop} (L : Laws P) : AtRow P 8358 41472 :=
  splitThree (r:=8358) (h:=41472) (l01625 L) (l01626 L) (l01627 L)


theorem branch00450 {P : Nat → Prop} (L : Laws P) : AtRow P 22182 41472 :=
  splitThree (r:=22182) (h:=41472) (l01617 L) (l01618 L) (l01619 L)


theorem branch00451 {P : Nat → Prop} (L : Laws P) : AtRow P 36006 41472 :=
  splitThree (r:=36006) (h:=41472) (l01622 L) (l01623 L) (l01624 L)


theorem branch00452 {P : Nat → Prop} (L : Laws P) : AtRow P 8358 13824 :=
  splitThree (r:=8358) (h:=13824) (branch00449 L) (branch00450 L) (branch00451 L)


theorem branch00453 {P : Nat → Prop} (L : Laws P) : AtRow P 12966 41472 :=
  splitThree (r:=12966) (h:=41472) (l01544 L) (l01545 L) (l01546 L)


theorem branch00454 {P : Nat → Prop} (L : Laws P) : AtRow P 40614 41472 :=
  splitThree (r:=40614) (h:=41472) (l01555 L) (l01556 L) (l01557 L)


theorem branch00455 {P : Nat → Prop} (L : Laws P) : AtRow P 12966 13824 :=
  splitThree (r:=12966) (h:=13824) (branch00453 L) (l00697 L) (branch00454 L)


theorem branch00456 {P : Nat → Prop} (L : Laws P) : AtRow P 3750 4608 :=
  splitThree (r:=3750) (h:=4608) (branch00448 L) (branch00452 L) (branch00455 L)


theorem branch00457 {P : Nat → Prop} (L : Laws P) : AtRow P 1446 2304 :=
  splitTwo (r:=1446) (h:=2304) (branch00444 L) (branch00456 L)


theorem branch00458 {P : Nat → Prop} (L : Laws P) : AtRow P 294 1152 :=
  splitTwo (r:=294) (h:=1152) (branch00415 L) (branch00457 L)


theorem branch00459 {P : Nat → Prop} (L : Laws P) : AtRow P 678 41472 :=
  splitThree (r:=678) (h:=41472) (l01852 L) (l01853 L) (l01854 L)


theorem branch00460 {P : Nat → Prop} (L : Laws P) : AtRow P 14502 41472 :=
  splitThree (r:=14502) (h:=41472) (l01859 L) (l01860 L) (l01260 L)


theorem branch00461 {P : Nat → Prop} (L : Laws P) : AtRow P 28326 41472 :=
  splitThree (r:=28326) (h:=41472) (l01862 L) (l01863 L) (l01864 L)


theorem branch00462 {P : Nat → Prop} (L : Laws P) : AtRow P 678 13824 :=
  splitThree (r:=678) (h:=13824) (branch00459 L) (branch00460 L) (branch00461 L)


theorem branch00463 {P : Nat → Prop} (L : Laws P) : AtRow P 7590 41472 :=
  splitThree (r:=7590) (h:=41472) (l06557 L) (l06558 L) (l01861 L)


theorem branch00464 {P : Nat → Prop} (L : Laws P) : AtRow P 1141158 1492992 :=
  splitThree (r:=1141158) (h:=1492992) (l11577 L) (l11578 L) (l11579 L)


theorem branch00465 {P : Nat → Prop} (L : Laws P) : AtRow P 394662 746496 :=
  splitTwo (r:=394662) (h:=746496) (l11160 L) (branch00464 L)


theorem branch00466 {P : Nat → Prop} (L : Laws P) : AtRow P 145830 248832 :=
  splitThree (r:=145830) (h:=248832) (l10061 L) (branch00465 L) (l10062 L)


theorem branch00467 {P : Nat → Prop} (L : Laws P) : AtRow P 21414 124416 :=
  splitTwo (r:=21414) (h:=124416) (l09322 L) (branch00466 L)


theorem branch00468 {P : Nat → Prop} (L : Laws P) : AtRow P 477606 746496 :=
  splitTwo (r:=477606) (h:=746496) (l11161 L) (l11162 L)


theorem branch00469 {P : Nat → Prop} (L : Laws P) : AtRow P 228774 248832 :=
  splitThree (r:=228774) (h:=248832) (l10063 L) (branch00468 L) (l10064 L)


theorem branch00470 {P : Nat → Prop} (L : Laws P) : AtRow P 104358 124416 :=
  splitTwo (r:=104358) (h:=124416) (l09323 L) (branch00469 L)


theorem branch00471 {P : Nat → Prop} (L : Laws P) : AtRow P 21414 41472 :=
  splitThree (r:=21414) (h:=41472) (branch00467 L) (l06554 L) (branch00470 L)


theorem branch00472 {P : Nat → Prop} (L : Laws P) : AtRow P 35238 41472 :=
  splitThree (r:=35238) (h:=41472) (l01261 L) (l06555 L) (l06556 L)


theorem branch00473 {P : Nat → Prop} (L : Laws P) : AtRow P 7590 13824 :=
  splitThree (r:=7590) (h:=13824) (branch00463 L) (branch00471 L) (branch00472 L)


theorem branch00474 {P : Nat → Prop} (L : Laws P) : AtRow P 678 6912 :=
  splitTwo (r:=678) (h:=6912) (branch00462 L) (branch00473 L)


theorem branch00475 {P : Nat → Prop} (L : Laws P) : AtRow P 4134 13824 :=
  splitThree (r:=4134) (h:=13824) (l00748 L) (l00749 L) (l00747 L)


theorem branch00476 {P : Nat → Prop} (L : Laws P) : AtRow P 11046 41472 :=
  splitThree (r:=11046) (h:=41472) (l01855 L) (l01856 L) (l01857 L)


theorem branch00477 {P : Nat → Prop} (L : Laws P) : AtRow P 107814 248832 :=
  splitThree (r:=107814) (h:=248832) (l10864 L) (l10065 L) (l10066 L)


theorem branch00478 {P : Nat → Prop} (L : Laws P) : AtRow P 232230 248832 :=
  splitThree (r:=232230) (h:=248832) (l10865 L) (l10866 L) (l10067 L)


theorem branch00479 {P : Nat → Prop} (L : Laws P) : AtRow P 107814 124416 :=
  splitTwo (r:=107814) (h:=124416) (branch00477 L) (branch00478 L)


theorem branch00480 {P : Nat → Prop} (L : Laws P) : AtRow P 24870 41472 :=
  splitThree (r:=24870) (h:=41472) (l01858 L) (l01259 L) (branch00479 L)


theorem branch00481 {P : Nat → Prop} (L : Laws P) : AtRow P 38694 41472 :=
  splitThree (r:=38694) (h:=41472) (l06559 L) (l06560 L) (l01865 L)


theorem branch00482 {P : Nat → Prop} (L : Laws P) : AtRow P 11046 13824 :=
  splitThree (r:=11046) (h:=13824) (branch00476 L) (branch00480 L) (branch00481 L)


theorem branch00483 {P : Nat → Prop} (L : Laws P) : AtRow P 4134 6912 :=
  splitTwo (r:=4134) (h:=6912) (branch00475 L) (branch00482 L)


theorem branch00484 {P : Nat → Prop} (L : Laws P) : AtRow P 678 3456 :=
  splitTwo (r:=678) (h:=3456) (branch00474 L) (branch00483 L)


theorem branch00485 {P : Nat → Prop} (L : Laws P) : AtRow P 1830 41472 :=
  splitThree (r:=1830) (h:=41472) (l01239 L) (l06527 L) (l01240 L)


theorem branch00486 {P : Nat → Prop} (L : Laws P) : AtRow P 1830 20736 :=
  splitTwo (r:=1830) (h:=20736) (branch00485 L) (l00737 L)


theorem branch00487 {P : Nat → Prop} (L : Laws P) : AtRow P 136614 746496 :=
  splitTwo (r:=136614) (h:=746496) (l11117 L) (l11118 L)


theorem branch00488 {P : Nat → Prop} (L : Laws P) : AtRow P 634278 746496 :=
  splitTwo (r:=634278) (h:=746496) (l11119 L) (l11120 L)


theorem branch00489 {P : Nat → Prop} (L : Laws P) : AtRow P 136614 248832 :=
  splitThree (r:=136614) (h:=248832) (branch00487 L) (l10001 L) (branch00488 L)


theorem branch00490 {P : Nat → Prop} (L : Laws P) : AtRow P 12198 124416 :=
  splitTwo (r:=12198) (h:=124416) (l09307 L) (branch00489 L)


theorem branch00491 {P : Nat → Prop} (L : Laws P) : AtRow P 53670 746496 :=
  splitTwo (r:=53670) (h:=746496) (l11121 L) (l11122 L)


theorem branch00492 {P : Nat → Prop} (L : Laws P) : AtRow P 53670 248832 :=
  splitThree (r:=53670) (h:=248832) (branch00491 L) (l10852 L) (l10002 L)


theorem branch00493 {P : Nat → Prop} (L : Laws P) : AtRow P 53670 124416 :=
  splitTwo (r:=53670) (h:=124416) (branch00492 L) (l09308 L)


theorem branch00494 {P : Nat → Prop} (L : Laws P) : AtRow P 12198 41472 :=
  splitThree (r:=12198) (h:=41472) (branch00490 L) (branch00493 L) (l01241 L)


theorem branch00495 {P : Nat → Prop} (L : Laws P) : AtRow P 32934 41472 :=
  splitThree (r:=32934) (h:=41472) (l01242 L) (l01803 L) (l01804 L)


theorem branch00496 {P : Nat → Prop} (L : Laws P) : AtRow P 12198 20736 :=
  splitTwo (r:=12198) (h:=20736) (branch00494 L) (branch00495 L)


theorem branch00497 {P : Nat → Prop} (L : Laws P) : AtRow P 1830 10368 :=
  splitTwo (r:=1830) (h:=10368) (branch00486 L) (branch00496 L)


theorem branch00498 {P : Nat → Prop} (L : Laws P) : AtRow P 5286 41472 :=
  splitThree (r:=5286) (h:=41472) (l01805 L) (l01243 L) (l01806 L)


theorem branch00499 {P : Nat → Prop} (L : Laws P) : AtRow P 26022 41472 :=
  splitThree (r:=26022) (h:=41472) (l01807 L) (l01808 L) (l01244 L)


theorem branch00500 {P : Nat → Prop} (L : Laws P) : AtRow P 5286 20736 :=
  splitTwo (r:=5286) (h:=20736) (branch00498 L) (branch00499 L)


theorem branch00501 {P : Nat → Prop} (L : Laws P) : AtRow P 15654 41472 :=
  splitThree (r:=15654) (h:=41472) (l01245 L) (l01809 L) (l01810 L)


theorem branch00502 {P : Nat → Prop} (L : Laws P) : AtRow P 15654 20736 :=
  splitTwo (r:=15654) (h:=20736) (branch00501 L) (l00738 L)


theorem branch00503 {P : Nat → Prop} (L : Laws P) : AtRow P 5286 10368 :=
  splitTwo (r:=5286) (h:=10368) (branch00500 L) (branch00502 L)


theorem branch00504 {P : Nat → Prop} (L : Laws P) : AtRow P 1830 3456 :=
  splitThree (r:=1830) (h:=3456) (branch00497 L) (branch00503 L) (l00201 L)


theorem branch00505 {P : Nat → Prop} (L : Laws P) : AtRow P 293286 1492992 :=
  splitThree (r:=293286) (h:=1492992) (l11565 L) (l11566 L) (l11567 L)


theorem branch00506 {P : Nat → Prop} (L : Laws P) : AtRow P 293286 746496 :=
  splitTwo (r:=293286) (h:=746496) (branch00505 L) (l11147 L)


theorem branch00507 {P : Nat → Prop} (L : Laws P) : AtRow P 44454 248832 :=
  splitThree (r:=44454) (h:=248832) (l10047 L) (branch00506 L) (l10048 L)


theorem branch00508 {P : Nat → Prop} (L : Laws P) : AtRow P 44454 124416 :=
  splitTwo (r:=44454) (h:=124416) (branch00507 L) (l09316 L)


theorem branch00509 {P : Nat → Prop} (L : Laws P) : AtRow P 956838 8957952 :=
  splitThree (r:=956838) (h:=8957952) (l11977 L) (l11978 L) (l11979 L)


theorem branch00510 {P : Nat → Prop} (L : Laws P) : AtRow P 5435814 8957952 :=
  splitThree (r:=5435814) (h:=8957952) (l11980 L) (l11981 L) (l11982 L)


theorem branch00511 {P : Nat → Prop} (L : Laws P) : AtRow P 956838 4478976 :=
  splitTwo (r:=956838) (h:=4478976) (branch00509 L) (branch00510 L)


theorem branch00512 {P : Nat → Prop} (L : Laws P) : AtRow P 956838 1492992 :=
  splitThree (r:=956838) (h:=1492992) (branch00511 L) (l11568 L) (l11569 L)


theorem branch00513 {P : Nat → Prop} (L : Laws P) : AtRow P 210342 746496 :=
  splitTwo (r:=210342) (h:=746496) (l11148 L) (branch00512 L)


theorem branch00514 {P : Nat → Prop} (L : Laws P) : AtRow P 459174 746496 :=
  splitTwo (r:=459174) (h:=746496) (l11149 L) (l11150 L)


theorem branch00515 {P : Nat → Prop} (L : Laws P) : AtRow P 210342 248832 :=
  splitThree (r:=210342) (h:=248832) (branch00513 L) (branch00514 L) (l10049 L)


theorem branch00516 {P : Nat → Prop} (L : Laws P) : AtRow P 85926 124416 :=
  splitTwo (r:=85926) (h:=124416) (l09317 L) (branch00515 L)


theorem branch00517 {P : Nat → Prop} (L : Laws P) : AtRow P 2982 41472 :=
  splitThree (r:=2982) (h:=41472) (l06550 L) (branch00508 L) (branch00516 L)


theorem branch00518 {P : Nat → Prop} (L : Laws P) : AtRow P 182694 248832 :=
  splitThree (r:=182694) (h:=248832) (l10056 L) (l10057 L) (l10058 L)


theorem branch00519 {P : Nat → Prop} (L : Laws P) : AtRow P 58278 124416 :=
  splitTwo (r:=58278) (h:=124416) (l09319 L) (branch00518 L)


theorem branch00520 {P : Nat → Prop} (L : Laws P) : AtRow P 99750 124416 :=
  splitTwo (r:=99750) (h:=124416) (l09320 L) (l09321 L)


theorem branch00521 {P : Nat → Prop} (L : Laws P) : AtRow P 16806 41472 :=
  splitThree (r:=16806) (h:=41472) (l06552 L) (branch00519 L) (branch00520 L)


theorem branch00522 {P : Nat → Prop} (L : Laws P) : AtRow P 30630 41472 :=
  splitThree (r:=30630) (h:=41472) (l06553 L) (l01257 L) (l01850 L)


theorem branch00523 {P : Nat → Prop} (L : Laws P) : AtRow P 2982 13824 :=
  splitThree (r:=2982) (h:=13824) (branch00517 L) (branch00521 L) (branch00522 L)


theorem branch00524 {P : Nat → Prop} (L : Laws P) : AtRow P 9894 41472 :=
  splitThree (r:=9894) (h:=41472) (l01256 L) (l01848 L) (l01849 L)


theorem branch00525 {P : Nat → Prop} (L : Laws P) : AtRow P 23718 41472 :=
  splitThree (r:=23718) (h:=41472) (l01839 L) (l01840 L) (l01841 L)


theorem branch00526 {P : Nat → Prop} (L : Laws P) : AtRow P 37542 41472 :=
  splitThree (r:=37542) (h:=41472) (l01845 L) (l01846 L) (l01847 L)


theorem branch00527 {P : Nat → Prop} (L : Laws P) : AtRow P 9894 13824 :=
  splitThree (r:=9894) (h:=13824) (branch00524 L) (branch00525 L) (branch00526 L)


theorem branch00528 {P : Nat → Prop} (L : Laws P) : AtRow P 2982 6912 :=
  splitTwo (r:=2982) (h:=6912) (branch00523 L) (branch00527 L)


theorem branch00529 {P : Nat → Prop} (L : Laws P) : AtRow P 6438 746496 :=
  splitTwo (r:=6438) (h:=746496) (l11151 L) (l11152 L)


theorem branch00530 {P : Nat → Prop} (L : Laws P) : AtRow P 6438 248832 :=
  splitThree (r:=6438) (h:=248832) (branch00529 L) (l10050 L) (l10051 L)


theorem branch00531 {P : Nat → Prop} (L : Laws P) : AtRow P 3365670 53747712 :=
  splitTwo (r:=3365670) (h:=53747712) (l12115 L) (l12116 L)


theorem branch00532 {P : Nat → Prop} (L : Laws P) : AtRow P 30239526 53747712 :=
  splitTwo (r:=30239526) (h:=53747712) (l12117 L) (l12118 L)


theorem branch00533 {P : Nat → Prop} (L : Laws P) : AtRow P 3365670 26873856 :=
  splitTwo (r:=3365670) (h:=26873856) (branch00531 L) (branch00532 L)


theorem branch00534 {P : Nat → Prop} (L : Laws P) : AtRow P 3365670 8957952 :=
  splitThree (r:=3365670) (h:=8957952) (branch00533 L) (l11983 L) (l11984 L)


theorem branch00535 {P : Nat → Prop} (L : Laws P) : AtRow P 3365670 4478976 :=
  splitTwo (r:=3365670) (h:=4478976) (branch00534 L) (l11899 L)


theorem branch00536 {P : Nat → Prop} (L : Laws P) : AtRow P 379686 1492992 :=
  splitThree (r:=379686) (h:=1492992) (l11570 L) (l11571 L) (branch00535 L)


theorem branch00537 {P : Nat → Prop} (L : Laws P) : AtRow P 379686 746496 :=
  splitTwo (r:=379686) (h:=746496) (branch00536 L) (l11153 L)


theorem branch00538 {P : Nat → Prop} (L : Laws P) : AtRow P 130854 248832 :=
  splitThree (r:=130854) (h:=248832) (l10052 L) (branch00537 L) (l10053 L)


theorem branch00539 {P : Nat → Prop} (L : Laws P) : AtRow P 6438 124416 :=
  splitTwo (r:=6438) (h:=124416) (branch00530 L) (branch00538 L)


theorem branch00540 {P : Nat → Prop} (L : Laws P) : AtRow P 213798 248832 :=
  splitThree (r:=213798) (h:=248832) (l10863 L) (l10054 L) (l10055 L)


theorem branch00541 {P : Nat → Prop} (L : Laws P) : AtRow P 89382 124416 :=
  splitTwo (r:=89382) (h:=124416) (l09318 L) (branch00540 L)


theorem branch00542 {P : Nat → Prop} (L : Laws P) : AtRow P 6438 41472 :=
  splitThree (r:=6438) (h:=41472) (branch00539 L) (l06551 L) (branch00541 L)


theorem branch00543 {P : Nat → Prop} (L : Laws P) : AtRow P 61734 746496 :=
  splitTwo (r:=61734) (h:=746496) (l11154 L) (l11155 L)


theorem branch00544 {P : Nat → Prop} (L : Laws P) : AtRow P 310566 746496 :=
  splitTwo (r:=310566) (h:=746496) (l11156 L) (l11157 L)


theorem branch00545 {P : Nat → Prop} (L : Laws P) : AtRow P 61734 248832 :=
  splitThree (r:=61734) (h:=248832) (branch00543 L) (branch00544 L) (l10059 L)


theorem branch00546 {P : Nat → Prop} (L : Laws P) : AtRow P 4913958 8957952 :=
  splitThree (r:=4913958) (h:=8957952) (l11985 L) (l12065 L) (l12066 L)


theorem branch00547 {P : Nat → Prop} (L : Laws P) : AtRow P 434982 4478976 :=
  splitTwo (r:=434982) (h:=4478976) (l11900 L) (branch00546 L)


theorem branch00548 {P : Nat → Prop} (L : Laws P) : AtRow P 434982 1492992 :=
  splitThree (r:=434982) (h:=1492992) (branch00547 L) (l11572 L) (l11573 L)


theorem branch00549 {P : Nat → Prop} (L : Laws P) : AtRow P 434982 746496 :=
  splitTwo (r:=434982) (h:=746496) (branch00548 L) (l11158 L)


theorem branch00550 {P : Nat → Prop} (L : Laws P) : AtRow P 1430310 1492992 :=
  splitThree (r:=1430310) (h:=1492992) (l11574 L) (l11575 L) (l11576 L)


theorem branch00551 {P : Nat → Prop} (L : Laws P) : AtRow P 683814 746496 :=
  splitTwo (r:=683814) (h:=746496) (l11159 L) (branch00550 L)


theorem branch00552 {P : Nat → Prop} (L : Laws P) : AtRow P 186150 248832 :=
  splitThree (r:=186150) (h:=248832) (l10060 L) (branch00549 L) (branch00551 L)


theorem branch00553 {P : Nat → Prop} (L : Laws P) : AtRow P 61734 124416 :=
  splitTwo (r:=61734) (h:=124416) (branch00545 L) (branch00552 L)


theorem branch00554 {P : Nat → Prop} (L : Laws P) : AtRow P 20262 41472 :=
  splitThree (r:=20262) (h:=41472) (l01851 L) (branch00553 L) (l01258 L)


theorem branch00555 {P : Nat → Prop} (L : Laws P) : AtRow P 34086 41472 :=
  splitThree (r:=34086) (h:=41472) (l01842 L) (l01843 L) (l01844 L)


theorem branch00556 {P : Nat → Prop} (L : Laws P) : AtRow P 6438 13824 :=
  splitThree (r:=6438) (h:=13824) (branch00542 L) (branch00554 L) (branch00555 L)


theorem branch00557 {P : Nat → Prop} (L : Laws P) : AtRow P 13350 13824 :=
  splitThree (r:=13350) (h:=13824) (l00744 L) (l00745 L) (l00746 L)


theorem branch00558 {P : Nat → Prop} (L : Laws P) : AtRow P 6438 6912 :=
  splitTwo (r:=6438) (h:=6912) (branch00556 L) (branch00557 L)


theorem branch00559 {P : Nat → Prop} (L : Laws P) : AtRow P 2982 3456 :=
  splitTwo (r:=2982) (h:=3456) (branch00528 L) (branch00558 L)


theorem branch00560 {P : Nat → Prop} (L : Laws P) : AtRow P 678 1152 :=
  splitThree (r:=678) (h:=1152) (branch00484 L) (branch00504 L) (branch00559 L)


theorem branch00561 {P : Nat → Prop} (L : Laws P) : AtRow P 1062 13824 :=
  splitThree (r:=1062) (h:=13824) (l00774 L) (l00775 L) (l00776 L)


theorem branch00562 {P : Nat → Prop} (L : Laws P) : AtRow P 5670 13824 :=
  splitThree (r:=5670) (h:=13824) (l00778 L) (l00779 L) (l00777 L)


theorem branch00563 {P : Nat → Prop} (L : Laws P) : AtRow P 10278 13824 :=
  splitThree (r:=10278) (h:=13824) (l00788 L) (l00786 L) (l00787 L)


theorem branch00564 {P : Nat → Prop} (L : Laws P) : AtRow P 1062 4608 :=
  splitThree (r:=1062) (h:=4608) (branch00561 L) (branch00562 L) (branch00563 L)


theorem branch00565 {P : Nat → Prop} (L : Laws P) : AtRow P 3366 41472 :=
  splitThree (r:=3366) (h:=41472) (l02111 L) (l06730 L) (l06731 L)


theorem branch00566 {P : Nat → Prop} (L : Laws P) : AtRow P 17190 41472 :=
  splitThree (r:=17190) (h:=41472) (l06738 L) (l02118 L) (l01297 L)


theorem branch00567 {P : Nat → Prop} (L : Laws P) : AtRow P 113958 124416 :=
  splitTwo (r:=113958) (h:=124416) (l09371 L) (l09372 L)


theorem branch00568 {P : Nat → Prop} (L : Laws P) : AtRow P 31014 41472 :=
  splitThree (r:=31014) (h:=41472) (l02119 L) (l06739 L) (branch00567 L)


theorem branch00569 {P : Nat → Prop} (L : Laws P) : AtRow P 3366 13824 :=
  splitThree (r:=3366) (h:=13824) (branch00565 L) (branch00566 L) (branch00568 L)


theorem branch00570 {P : Nat → Prop} (L : Laws P) : AtRow P 7974 124416 :=
  splitTwo (r:=7974) (h:=124416) (l09357 L) (l09358 L)


theorem branch00571 {P : Nat → Prop} (L : Laws P) : AtRow P 7974 41472 :=
  splitThree (r:=7974) (h:=41472) (branch00570 L) (l02051 L) (l02052 L)


theorem branch00572 {P : Nat → Prop} (L : Laws P) : AtRow P 21798 41472 :=
  splitThree (r:=21798) (h:=41472) (l02042 L) (l02043 L) (l06672 L)


theorem branch00573 {P : Nat → Prop} (L : Laws P) : AtRow P 740646 746496 :=
  splitTwo (r:=740646) (h:=746496) (l11172 L) (l11173 L)


theorem branch00574 {P : Nat → Prop} (L : Laws P) : AtRow P 242982 248832 :=
  splitThree (r:=242982) (h:=248832) (l10882 L) (l10107 L) (branch00573 L)


theorem branch00575 {P : Nat → Prop} (L : Laws P) : AtRow P 118566 124416 :=
  splitTwo (r:=118566) (h:=124416) (l09356 L) (branch00574 L)


theorem branch00576 {P : Nat → Prop} (L : Laws P) : AtRow P 35622 41472 :=
  splitThree (r:=35622) (h:=41472) (l06676 L) (l06677 L) (branch00575 L)


theorem branch00577 {P : Nat → Prop} (L : Laws P) : AtRow P 7974 13824 :=
  splitThree (r:=7974) (h:=13824) (branch00571 L) (branch00572 L) (branch00576 L)


theorem branch00578 {P : Nat → Prop} (L : Laws P) : AtRow P 12582 124416 :=
  splitTwo (r:=12582) (h:=124416) (l09359 L) (l09360 L)


theorem branch00579 {P : Nat → Prop} (L : Laws P) : AtRow P 12582 41472 :=
  splitThree (r:=12582) (h:=41472) (branch00578 L) (l02062 L) (l06681 L)


theorem branch00580 {P : Nat → Prop} (L : Laws P) : AtRow P 26406 41472 :=
  splitThree (r:=26406) (h:=41472) (l02063 L) (l01293 L) (l06682 L)


theorem branch00581 {P : Nat → Prop} (L : Laws P) : AtRow P 40230 41472 :=
  splitThree (r:=40230) (h:=41472) (l02074 L) (l01296 L) (l02075 L)


theorem branch00582 {P : Nat → Prop} (L : Laws P) : AtRow P 12582 13824 :=
  splitThree (r:=12582) (h:=13824) (branch00579 L) (branch00580 L) (branch00581 L)


theorem branch00583 {P : Nat → Prop} (L : Laws P) : AtRow P 3366 4608 :=
  splitThree (r:=3366) (h:=4608) (branch00569 L) (branch00577 L) (branch00582 L)


theorem branch00584 {P : Nat → Prop} (L : Laws P) : AtRow P 1062 2304 :=
  splitTwo (r:=1062) (h:=2304) (branch00564 L) (branch00583 L)


theorem branch00585 {P : Nat → Prop} (L : Laws P) : AtRow P 2214 41472 :=
  splitThree (r:=2214) (h:=41472) (l02059 L) (l02060 L) (l02061 L)


theorem branch00586 {P : Nat → Prop} (L : Laws P) : AtRow P 16038 41472 :=
  splitThree (r:=16038) (h:=41472) (l02064 L) (l02065 L) (l01294 L)


theorem branch00587 {P : Nat → Prop} (L : Laws P) : AtRow P 29862 41472 :=
  splitThree (r:=29862) (h:=41472) (l02071 L) (l02072 L) (l02073 L)


theorem branch00588 {P : Nat → Prop} (L : Laws P) : AtRow P 2214 13824 :=
  splitThree (r:=2214) (h:=13824) (branch00585 L) (branch00586 L) (branch00587 L)


theorem branch00589 {P : Nat → Prop} (L : Laws P) : AtRow P 6822 41472 :=
  splitThree (r:=6822) (h:=41472) (l02115 L) (l02116 L) (l02117 L)


theorem branch00590 {P : Nat → Prop} (L : Laws P) : AtRow P 20646 41472 :=
  splitThree (r:=20646) (h:=41472) (l02120 L) (l02121 L) (l02122 L)


theorem branch00591 {P : Nat → Prop} (L : Laws P) : AtRow P 34470 41472 :=
  splitThree (r:=34470) (h:=41472) (l02112 L) (l02113 L) (l02114 L)


theorem branch00592 {P : Nat → Prop} (L : Laws P) : AtRow P 6822 13824 :=
  splitThree (r:=6822) (h:=13824) (branch00589 L) (branch00590 L) (branch00591 L)


theorem branch00593 {P : Nat → Prop} (L : Laws P) : AtRow P 11430 41472 :=
  splitThree (r:=11430) (h:=41472) (l02044 L) (l02045 L) (l02046 L)


theorem branch00594 {P : Nat → Prop} (L : Laws P) : AtRow P 25254 41472 :=
  splitThree (r:=25254) (h:=41472) (l02048 L) (l02049 L) (l02050 L)


theorem branch00595 {P : Nat → Prop} (L : Laws P) : AtRow P 39078 41472 :=
  splitThree (r:=39078) (h:=41472) (l02056 L) (l02057 L) (l02058 L)


theorem branch00596 {P : Nat → Prop} (L : Laws P) : AtRow P 11430 13824 :=
  splitThree (r:=11430) (h:=13824) (branch00593 L) (branch00594 L) (branch00595 L)


theorem branch00597 {P : Nat → Prop} (L : Laws P) : AtRow P 2214 4608 :=
  splitThree (r:=2214) (h:=4608) (branch00588 L) (branch00592 L) (branch00596 L)


theorem branch00598 {P : Nat → Prop} (L : Laws P) : AtRow P 4518 41472 :=
  splitThree (r:=4518) (h:=41472) (l06674 L) (l02047 L) (l06675 L)


theorem branch00599 {P : Nat → Prop} (L : Laws P) : AtRow P 18342 41472 :=
  splitThree (r:=18342) (h:=41472) (l02053 L) (l02054 L) (l02055 L)


theorem branch00600 {P : Nat → Prop} (L : Laws P) : AtRow P 32166 248832 :=
  splitThree (r:=32166) (h:=248832) (l10105 L) (l10878 L) (l10879 L)


theorem branch00601 {P : Nat → Prop} (L : Laws P) : AtRow P 32166 124416 :=
  splitTwo (r:=32166) (h:=124416) (branch00600 L) (l09354 L)


theorem branch00602 {P : Nat → Prop} (L : Laws P) : AtRow P 115110 248832 :=
  splitThree (r:=115110) (h:=248832) (l10106 L) (l10880 L) (l10881 L)


theorem branch00603 {P : Nat → Prop} (L : Laws P) : AtRow P 115110 124416 :=
  splitTwo (r:=115110) (h:=124416) (branch00602 L) (l09355 L)


theorem branch00604 {P : Nat → Prop} (L : Laws P) : AtRow P 32166 41472 :=
  splitThree (r:=32166) (h:=41472) (branch00601 L) (l06673 L) (branch00603 L)


theorem branch00605 {P : Nat → Prop} (L : Laws P) : AtRow P 4518 13824 :=
  splitThree (r:=4518) (h:=13824) (branch00598 L) (branch00599 L) (branch00604 L)


theorem branch00606 {P : Nat → Prop} (L : Laws P) : AtRow P 9126 41472 :=
  splitThree (r:=9126) (h:=41472) (l02068 L) (l02069 L) (l02070 L)


theorem branch00607 {P : Nat → Prop} (L : Laws P) : AtRow P 22950 41472 :=
  splitThree (r:=22950) (h:=41472) (l06678 L) (l06679 L) (l06680 L)


theorem branch00608 {P : Nat → Prop} (L : Laws P) : AtRow P 36774 41472 :=
  splitThree (r:=36774) (h:=41472) (l01295 L) (l02066 L) (l02067 L)


theorem branch00609 {P : Nat → Prop} (L : Laws P) : AtRow P 9126 13824 :=
  splitThree (r:=9126) (h:=13824) (branch00606 L) (branch00607 L) (branch00608 L)


theorem branch00610 {P : Nat → Prop} (L : Laws P) : AtRow P 13734 41472 :=
  splitThree (r:=13734) (h:=41472) (l06732 L) (l06733 L) (l06734 L)


theorem branch00611 {P : Nat → Prop} (L : Laws P) : AtRow P 27558 41472 :=
  splitThree (r:=27558) (h:=41472) (l06735 L) (l06736 L) (l06737 L)


theorem branch00612 {P : Nat → Prop} (L : Laws P) : AtRow P 41382 41472 :=
  splitThree (r:=41382) (h:=41472) (l06740 L) (l06741 L) (l02123 L)


theorem branch00613 {P : Nat → Prop} (L : Laws P) : AtRow P 13734 13824 :=
  splitThree (r:=13734) (h:=13824) (branch00610 L) (branch00611 L) (branch00612 L)


theorem branch00614 {P : Nat → Prop} (L : Laws P) : AtRow P 4518 4608 :=
  splitThree (r:=4518) (h:=4608) (branch00605 L) (branch00609 L) (branch00613 L)


theorem branch00615 {P : Nat → Prop} (L : Laws P) : AtRow P 2214 2304 :=
  splitTwo (r:=2214) (h:=2304) (branch00597 L) (branch00614 L)


theorem branch00616 {P : Nat → Prop} (L : Laws P) : AtRow P 1062 1152 :=
  splitTwo (r:=1062) (h:=1152) (branch00584 L) (branch00615 L)


theorem branch00617 {P : Nat → Prop} (L : Laws P) : AtRow P 294 384 :=
  splitThree (r:=294) (h:=384) (branch00458 L) (branch00560 L) (branch00616 L)


theorem branch00618 {P : Nat → Prop} (L : Laws P) : AtRow P 102 192 :=
  splitTwo (r:=102) (h:=192) (branch00382 L) (branch00617 L)


theorem branch00619 {P : Nat → Prop} (L : Laws P) : AtRow P 6 96 :=
  splitTwo (r:=6) (h:=96) (branch00378 L) (branch00618 L)


theorem branch00620 {P : Nat → Prop} (L : Laws P) : AtRow P 54 576 :=
  splitThree (r:=54) (h:=576) (l00045 L) (l00047 L) (l00046 L)


theorem branch00621 {P : Nat → Prop} (L : Laws P) : AtRow P 246 576 :=
  splitThree (r:=246) (h:=576) (l00042 L) (l00044 L) (l00043 L)


theorem branch00622 {P : Nat → Prop} (L : Laws P) : AtRow P 438 576 :=
  splitThree (r:=438) (h:=576) (l00034 L) (l00033 L) (l00035 L)


theorem branch00623 {P : Nat → Prop} (L : Laws P) : AtRow P 54 192 :=
  splitThree (r:=54) (h:=192) (branch00620 L) (branch00621 L) (branch00622 L)


theorem branch00624 {P : Nat → Prop} (L : Laws P) : AtRow P 41622 248832 :=
  splitThree (r:=41622) (h:=248832) (l09947 L) (l09948 L) (l09949 L)


theorem branch00625 {P : Nat → Prop} (L : Laws P) : AtRow P 166038 248832 :=
  splitThree (r:=166038) (h:=248832) (l09950 L) (l09951 L) (l09952 L)


theorem branch00626 {P : Nat → Prop} (L : Laws P) : AtRow P 41622 124416 :=
  splitTwo (r:=41622) (h:=124416) (branch00624 L) (branch00625 L)


theorem branch00627 {P : Nat → Prop} (L : Laws P) : AtRow P 150 41472 :=
  splitThree (r:=150) (h:=41472) (l06426 L) (branch00626 L) (l01628 L)


theorem branch00628 {P : Nat → Prop} (L : Laws P) : AtRow P 13974 41472 :=
  splitThree (r:=13974) (h:=41472) (l01633 L) (l06435 L) (l01634 L)


theorem branch00629 {P : Nat → Prop} (L : Laws P) : AtRow P 27798 248832 :=
  splitThree (r:=27798) (h:=248832) (l09953 L) (l09954 L) (l10845 L)


theorem branch00630 {P : Nat → Prop} (L : Laws P) : AtRow P 27798 124416 :=
  splitTwo (r:=27798) (h:=124416) (branch00629 L) (l09276 L)


theorem branch00631 {P : Nat → Prop} (L : Laws P) : AtRow P 193686 248832 :=
  splitThree (r:=193686) (h:=248832) (l09955 L) (l09956 L) (l09957 L)


theorem branch00632 {P : Nat → Prop} (L : Laws P) : AtRow P 69270 124416 :=
  splitTwo (r:=69270) (h:=124416) (l09277 L) (branch00631 L)


theorem branch00633 {P : Nat → Prop} (L : Laws P) : AtRow P 27798 41472 :=
  splitThree (r:=27798) (h:=41472) (branch00630 L) (branch00632 L) (l06436 L)


theorem branch00634 {P : Nat → Prop} (L : Laws P) : AtRow P 150 13824 :=
  splitThree (r:=150) (h:=13824) (branch00627 L) (branch00628 L) (branch00633 L)


theorem branch00635 {P : Nat → Prop} (L : Laws P) : AtRow P 7062 13824 :=
  splitThree (r:=7062) (h:=13824) (l00714 L) (l00712 L) (l00713 L)


theorem branch00636 {P : Nat → Prop} (L : Laws P) : AtRow P 150 6912 :=
  splitTwo (r:=150) (h:=6912) (branch00634 L) (branch00635 L)


theorem branch00637 {P : Nat → Prop} (L : Laws P) : AtRow P 2454 13824 :=
  splitThree (r:=2454) (h:=13824) (l00717 L) (l00718 L) (l00719 L)


theorem branch00638 {P : Nat → Prop} (L : Laws P) : AtRow P 9366 41472 :=
  splitThree (r:=9366) (h:=41472) (l01688 L) (l06471 L) (l06472 L)


theorem branch00639 {P : Nat → Prop} (L : Laws P) : AtRow P 64662 248832 :=
  splitThree (r:=64662) (h:=248832) (l09968 L) (l09969 L) (l09970 L)


theorem branch00640 {P : Nat → Prop} (L : Laws P) : AtRow P 64662 124416 :=
  splitTwo (r:=64662) (h:=124416) (branch00639 L) (l09284 L)


theorem branch00641 {P : Nat → Prop} (L : Laws P) : AtRow P 23190 41472 :=
  splitThree (r:=23190) (h:=41472) (l06464 L) (branch00640 L) (l01680 L)


theorem branch00642 {P : Nat → Prop} (L : Laws P) : AtRow P 37014 41472 :=
  splitThree (r:=37014) (h:=41472) (l01685 L) (l01686 L) (l01687 L)


theorem branch00643 {P : Nat → Prop} (L : Laws P) : AtRow P 9366 13824 :=
  splitThree (r:=9366) (h:=13824) (branch00638 L) (branch00641 L) (branch00642 L)


theorem branch00644 {P : Nat → Prop} (L : Laws P) : AtRow P 2454 6912 :=
  splitTwo (r:=2454) (h:=6912) (branch00637 L) (branch00643 L)


theorem branch00645 {P : Nat → Prop} (L : Laws P) : AtRow P 32406 41472 :=
  splitThree (r:=32406) (h:=41472) (l01221 L) (l01649 L) (l06449 L)


theorem branch00646 {P : Nat → Prop} (L : Laws P) : AtRow P 11670 20736 :=
  splitTwo (r:=11670) (h:=20736) (l00715 L) (branch00645 L)


theorem branch00647 {P : Nat → Prop} (L : Laws P) : AtRow P 18582 41472 :=
  splitThree (r:=18582) (h:=41472) (l01656 L) (l01657 L) (l01658 L)


theorem branch00648 {P : Nat → Prop} (L : Laws P) : AtRow P 18582 20736 :=
  splitTwo (r:=18582) (h:=20736) (branch00647 L) (l00716 L)


theorem branch00649 {P : Nat → Prop} (L : Laws P) : AtRow P 4758 6912 :=
  splitThree (r:=4758) (h:=6912) (l00310 L) (branch00646 L) (branch00648 L)


theorem branch00650 {P : Nat → Prop} (L : Laws P) : AtRow P 150 2304 :=
  splitThree (r:=150) (h:=2304) (branch00636 L) (branch00644 L) (branch00649 L)


theorem branch00651 {P : Nat → Prop} (L : Laws P) : AtRow P 1302 41472 :=
  splitThree (r:=1302) (h:=41472) (l06443 L) (l06444 L) (l06445 L)


theorem branch00652 {P : Nat → Prop} (L : Laws P) : AtRow P 15126 41472 :=
  splitThree (r:=15126) (h:=41472) (l01650 L) (l01651 L) (l01652 L)


theorem branch00653 {P : Nat → Prop} (L : Laws P) : AtRow P 28950 41472 :=
  splitThree (r:=28950) (h:=41472) (l06453 L) (l06454 L) (l06455 L)


theorem branch00654 {P : Nat → Prop} (L : Laws P) : AtRow P 1302 13824 :=
  splitThree (r:=1302) (h:=13824) (branch00651 L) (branch00652 L) (branch00653 L)


theorem branch00655 {P : Nat → Prop} (L : Laws P) : AtRow P 5910 41472 :=
  splitThree (r:=5910) (h:=41472) (l01681 L) (l01682 L) (l06469 L)


theorem branch00656 {P : Nat → Prop} (L : Laws P) : AtRow P 19734 41472 :=
  splitThree (r:=19734) (h:=41472) (l06473 L) (l06474 L) (l06475 L)


theorem branch00657 {P : Nat → Prop} (L : Laws P) : AtRow P 4139286 4478976 :=
  splitTwo (r:=4139286) (h:=4478976) (l11889 L) (l11890 L)


theorem branch00658 {P : Nat → Prop} (L : Laws P) : AtRow P 1153302 1492992 :=
  splitThree (r:=1153302) (h:=1492992) (l11539 L) (l11540 L) (branch00657 L)


theorem branch00659 {P : Nat → Prop} (L : Laws P) : AtRow P 406806 746496 :=
  splitTwo (r:=406806) (h:=746496) (l11107 L) (branch00658 L)


theorem branch00660 {P : Nat → Prop} (L : Laws P) : AtRow P 157974 248832 :=
  splitThree (r:=157974) (h:=248832) (l09971 L) (branch00659 L) (l09972 L)


theorem branch00661 {P : Nat → Prop} (L : Laws P) : AtRow P 33558 124416 :=
  splitTwo (r:=33558) (h:=124416) (l09287 L) (branch00660 L)


theorem branch00662 {P : Nat → Prop} (L : Laws P) : AtRow P 33558 41472 :=
  splitThree (r:=33558) (h:=41472) (branch00661 L) (l06467 L) (l06468 L)


theorem branch00663 {P : Nat → Prop} (L : Laws P) : AtRow P 5910 13824 :=
  splitThree (r:=5910) (h:=13824) (branch00655 L) (branch00656 L) (branch00662 L)


theorem branch00664 {P : Nat → Prop} (L : Laws P) : AtRow P 10518 41472 :=
  splitThree (r:=10518) (h:=41472) (l06427 L) (l01629 L) (l06428 L)


theorem branch00665 {P : Nat → Prop} (L : Laws P) : AtRow P 24342 41472 :=
  splitThree (r:=24342) (h:=41472) (l06433 L) (l06434 L) (l01632 L)


theorem branch00666 {P : Nat → Prop} (L : Laws P) : AtRow P 38166 248832 :=
  splitThree (r:=38166) (h:=248832) (l09963 L) (l09964 L) (l09965 L)


theorem branch00667 {P : Nat → Prop} (L : Laws P) : AtRow P 38166 124416 :=
  splitTwo (r:=38166) (h:=124416) (branch00666 L) (l09280 L)


theorem branch00668 {P : Nat → Prop} (L : Laws P) : AtRow P 121110 248832 :=
  splitThree (r:=121110) (h:=248832) (l09966 L) (l09967 L) (l10847 L)


theorem branch00669 {P : Nat → Prop} (L : Laws P) : AtRow P 121110 124416 :=
  splitTwo (r:=121110) (h:=124416) (branch00668 L) (l09281 L)


theorem branch00670 {P : Nat → Prop} (L : Laws P) : AtRow P 38166 41472 :=
  splitThree (r:=38166) (h:=41472) (branch00667 L) (l06438 L) (branch00669 L)


theorem branch00671 {P : Nat → Prop} (L : Laws P) : AtRow P 10518 13824 :=
  splitThree (r:=10518) (h:=13824) (branch00664 L) (branch00665 L) (branch00670 L)


theorem branch00672 {P : Nat → Prop} (L : Laws P) : AtRow P 1302 4608 :=
  splitThree (r:=1302) (h:=4608) (branch00654 L) (branch00663 L) (branch00671 L)


theorem branch00673 {P : Nat → Prop} (L : Laws P) : AtRow P 3606 41472 :=
  splitThree (r:=3606) (h:=41472) (l06431 L) (l01631 L) (l06432 L)


theorem branch00674 {P : Nat → Prop} (L : Laws P) : AtRow P 183318 248832 :=
  splitThree (r:=183318) (h:=248832) (l09958 L) (l10846 L) (l09959 L)


theorem branch00675 {P : Nat → Prop} (L : Laws P) : AtRow P 58902 124416 :=
  splitTwo (r:=58902) (h:=124416) (l09278 L) (branch00674 L)


theorem branch00676 {P : Nat → Prop} (L : Laws P) : AtRow P 100374 248832 :=
  splitThree (r:=100374) (h:=248832) (l09960 L) (l09961 L) (l09962 L)


theorem branch00677 {P : Nat → Prop} (L : Laws P) : AtRow P 100374 124416 :=
  splitTwo (r:=100374) (h:=124416) (branch00676 L) (l09279 L)


theorem branch00678 {P : Nat → Prop} (L : Laws P) : AtRow P 17430 41472 :=
  splitThree (r:=17430) (h:=41472) (l06437 L) (branch00675 L) (branch00677 L)


theorem branch00679 {P : Nat → Prop} (L : Laws P) : AtRow P 31254 41472 :=
  splitThree (r:=31254) (h:=41472) (l06429 L) (l06430 L) (l01630 L)


theorem branch00680 {P : Nat → Prop} (L : Laws P) : AtRow P 3606 13824 :=
  splitThree (r:=3606) (h:=13824) (branch00673 L) (branch00678 L) (branch00679 L)


theorem branch00681 {P : Nat → Prop} (L : Laws P) : AtRow P 8214 41472 :=
  splitThree (r:=8214) (h:=41472) (l06450 L) (l06451 L) (l06452 L)


theorem branch00682 {P : Nat → Prop} (L : Laws P) : AtRow P 22038 41472 :=
  splitThree (r:=22038) (h:=41472) (l06446 L) (l06447 L) (l06448 L)


theorem branch00683 {P : Nat → Prop} (L : Laws P) : AtRow P 35862 41472 :=
  splitThree (r:=35862) (h:=41472) (l01653 L) (l01654 L) (l01655 L)


theorem branch00684 {P : Nat → Prop} (L : Laws P) : AtRow P 8214 13824 :=
  splitThree (r:=8214) (h:=13824) (branch00681 L) (branch00682 L) (branch00683 L)


theorem branch00685 {P : Nat → Prop} (L : Laws P) : AtRow P 95766 124416 :=
  splitTwo (r:=95766) (h:=124416) (l09285 L) (l09286 L)


theorem branch00686 {P : Nat → Prop} (L : Laws P) : AtRow P 12822 41472 :=
  splitThree (r:=12822) (h:=41472) (l06465 L) (l06466 L) (branch00685 L)


theorem branch00687 {P : Nat → Prop} (L : Laws P) : AtRow P 26646 41472 :=
  splitThree (r:=26646) (h:=41472) (l06470 L) (l01683 L) (l01684 L)


theorem branch00688 {P : Nat → Prop} (L : Laws P) : AtRow P 123414 124416 :=
  splitTwo (r:=123414) (h:=124416) (l09288 L) (l09289 L)


theorem branch00689 {P : Nat → Prop} (L : Laws P) : AtRow P 40470 41472 :=
  splitThree (r:=40470) (h:=41472) (l06476 L) (l06477 L) (branch00688 L)


theorem branch00690 {P : Nat → Prop} (L : Laws P) : AtRow P 12822 13824 :=
  splitThree (r:=12822) (h:=13824) (branch00686 L) (branch00687 L) (branch00689 L)


theorem branch00691 {P : Nat → Prop} (L : Laws P) : AtRow P 3606 4608 :=
  splitThree (r:=3606) (h:=4608) (branch00680 L) (branch00684 L) (branch00690 L)


theorem branch00692 {P : Nat → Prop} (L : Laws P) : AtRow P 1302 2304 :=
  splitTwo (r:=1302) (h:=2304) (branch00672 L) (branch00691 L)


theorem branch00693 {P : Nat → Prop} (L : Laws P) : AtRow P 150 1152 :=
  splitTwo (r:=150) (h:=1152) (branch00650 L) (branch00692 L)


theorem branch00694 {P : Nat → Prop} (L : Laws P) : AtRow P 534 41472 :=
  splitThree (r:=534) (h:=41472) (l01912 L) (l01913 L) (l01270 L)


theorem branch00695 {P : Nat → Prop} (L : Laws P) : AtRow P 104214 124416 :=
  splitTwo (r:=104214) (h:=124416) (l09334 L) (l09335 L)


theorem branch00696 {P : Nat → Prop} (L : Laws P) : AtRow P 21270 41472 :=
  splitThree (r:=21270) (h:=41472) (l01271 L) (l01914 L) (branch00695 L)


theorem branch00697 {P : Nat → Prop} (L : Laws P) : AtRow P 534 20736 :=
  splitTwo (r:=534) (h:=20736) (branch00694 L) (branch00696 L)


theorem branch00698 {P : Nat → Prop} (L : Laws P) : AtRow P 10902 41472 :=
  splitThree (r:=10902) (h:=41472) (l01272 L) (l01273 L) (l01915 L)


theorem branch00699 {P : Nat → Prop} (L : Laws P) : AtRow P 10902 20736 :=
  splitTwo (r:=10902) (h:=20736) (branch00698 L) (l00756 L)


theorem branch00700 {P : Nat → Prop} (L : Laws P) : AtRow P 534 10368 :=
  splitTwo (r:=534) (h:=10368) (branch00697 L) (branch00699 L)


theorem branch00701 {P : Nat → Prop} (L : Laws P) : AtRow P 24726 41472 :=
  splitThree (r:=24726) (h:=41472) (l01916 L) (l01917 L) (l01918 L)


theorem branch00702 {P : Nat → Prop} (L : Laws P) : AtRow P 3990 20736 :=
  splitTwo (r:=3990) (h:=20736) (l00757 L) (branch00701 L)


theorem branch00703 {P : Nat → Prop} (L : Laws P) : AtRow P 14358 41472 :=
  splitThree (r:=14358) (h:=41472) (l01919 L) (l01920 L) (l01274 L)


theorem branch00704 {P : Nat → Prop} (L : Laws P) : AtRow P 35094 41472 :=
  splitThree (r:=35094) (h:=41472) (l01275 L) (l01921 L) (l01922 L)


theorem branch00705 {P : Nat → Prop} (L : Laws P) : AtRow P 14358 20736 :=
  splitTwo (r:=14358) (h:=20736) (branch00703 L) (branch00704 L)


theorem branch00706 {P : Nat → Prop} (L : Laws P) : AtRow P 3990 10368 :=
  splitTwo (r:=3990) (h:=10368) (branch00702 L) (branch00705 L)


theorem branch00707 {P : Nat → Prop} (L : Laws P) : AtRow P 534 3456 :=
  splitThree (r:=534) (h:=3456) (branch00700 L) (branch00706 L) (l00204 L)


theorem branch00708 {P : Nat → Prop} (L : Laws P) : AtRow P 1686 41472 :=
  splitThree (r:=1686) (h:=41472) (l01931 L) (l01280 L) (l01932 L)


theorem branch00709 {P : Nat → Prop} (L : Laws P) : AtRow P 15510 248832 :=
  splitThree (r:=15510) (h:=248832) (l10084 L) (l10085 L) (l10086 L)


theorem branch00710 {P : Nat → Prop} (L : Laws P) : AtRow P 139926 248832 :=
  splitThree (r:=139926) (h:=248832) (l10087 L) (l10088 L) (l10089 L)


theorem branch00711 {P : Nat → Prop} (L : Laws P) : AtRow P 15510 124416 :=
  splitTwo (r:=15510) (h:=124416) (branch00709 L) (branch00710 L)


theorem branch00712 {P : Nat → Prop} (L : Laws P) : AtRow P 15510 41472 :=
  splitThree (r:=15510) (h:=41472) (branch00711 L) (l01941 L) (l01942 L)


theorem branch00713 {P : Nat → Prop} (L : Laws P) : AtRow P 29334 41472 :=
  splitThree (r:=29334) (h:=41472) (l01281 L) (l01943 L) (l06592 L)


theorem branch00714 {P : Nat → Prop} (L : Laws P) : AtRow P 1686 13824 :=
  splitThree (r:=1686) (h:=13824) (branch00708 L) (branch00712 L) (branch00713 L)


theorem branch00715 {P : Nat → Prop} (L : Laws P) : AtRow P 8598 13824 :=
  splitThree (r:=8598) (h:=13824) (l00760 L) (l00758 L) (l00759 L)


theorem branch00716 {P : Nat → Prop} (L : Laws P) : AtRow P 1686 6912 :=
  splitTwo (r:=1686) (h:=6912) (branch00714 L) (branch00715 L)


theorem branch00717 {P : Nat → Prop} (L : Laws P) : AtRow P 5142 41472 :=
  splitThree (r:=5142) (h:=41472) (l01936 L) (l01937 L) (l01938 L)


theorem branch00718 {P : Nat → Prop} (L : Laws P) : AtRow P 18966 41472 :=
  splitThree (r:=18966) (h:=41472) (l01944 L) (l01282 L) (l01945 L)


theorem branch00719 {P : Nat → Prop} (L : Laws P) : AtRow P 32790 41472 :=
  splitThree (r:=32790) (h:=41472) (l01933 L) (l01934 L) (l01935 L)


theorem branch00720 {P : Nat → Prop} (L : Laws P) : AtRow P 5142 13824 :=
  splitThree (r:=5142) (h:=13824) (branch00717 L) (branch00718 L) (branch00719 L)


theorem branch00721 {P : Nat → Prop} (L : Laws P) : AtRow P 12054 41472 :=
  splitThree (r:=12054) (h:=41472) (l06589 L) (l06590 L) (l06591 L)


theorem branch00722 {P : Nat → Prop} (L : Laws P) : AtRow P 108822 248832 :=
  splitThree (r:=108822) (h:=248832) (l10081 L) (l10082 L) (l10083 L)


theorem branch00723 {P : Nat → Prop} (L : Laws P) : AtRow P 108822 124416 :=
  splitTwo (r:=108822) (h:=124416) (branch00722 L) (l09336 L)


theorem branch00724 {P : Nat → Prop} (L : Laws P) : AtRow P 25878 41472 :=
  splitThree (r:=25878) (h:=41472) (l01939 L) (l01940 L) (branch00723 L)


theorem branch00725 {P : Nat → Prop} (L : Laws P) : AtRow P 39702 41472 :=
  splitThree (r:=39702) (h:=41472) (l01946 L) (l01947 L) (l01283 L)


theorem branch00726 {P : Nat → Prop} (L : Laws P) : AtRow P 12054 13824 :=
  splitThree (r:=12054) (h:=13824) (branch00721 L) (branch00724 L) (branch00725 L)


theorem branch00727 {P : Nat → Prop} (L : Laws P) : AtRow P 5142 6912 :=
  splitTwo (r:=5142) (h:=6912) (branch00720 L) (branch00726 L)


theorem branch00728 {P : Nat → Prop} (L : Laws P) : AtRow P 1686 3456 :=
  splitTwo (r:=1686) (h:=3456) (branch00716 L) (branch00727 L)


theorem branch00729 {P : Nat → Prop} (L : Laws P) : AtRow P 2838 41472 :=
  splitThree (r:=2838) (h:=41472) (l01896 L) (l01897 L) (l01267 L)


theorem branch00730 {P : Nat → Prop} (L : Laws P) : AtRow P 16662 41472 :=
  splitThree (r:=16662) (h:=41472) (l01904 L) (l06584 L) (l06585 L)


theorem branch00731 {P : Nat → Prop} (L : Laws P) : AtRow P 30486 124416 :=
  splitTwo (r:=30486) (h:=124416) (l09330 L) (l09331 L)


theorem branch00732 {P : Nat → Prop} (L : Laws P) : AtRow P 71958 124416 :=
  splitTwo (r:=71958) (h:=124416) (l09332 L) (l09333 L)


theorem branch00733 {P : Nat → Prop} (L : Laws P) : AtRow P 30486 41472 :=
  splitThree (r:=30486) (h:=41472) (branch00731 L) (branch00732 L) (l01911 L)


theorem branch00734 {P : Nat → Prop} (L : Laws P) : AtRow P 2838 13824 :=
  splitThree (r:=2838) (h:=13824) (branch00729 L) (branch00730 L) (branch00733 L)


theorem branch00735 {P : Nat → Prop} (L : Laws P) : AtRow P 9750 41472 :=
  splitThree (r:=9750) (h:=41472) (l01908 L) (l01909 L) (l01910 L)


theorem branch00736 {P : Nat → Prop} (L : Laws P) : AtRow P 23574 41472 :=
  splitThree (r:=23574) (h:=41472) (l01268 L) (l01898 L) (l01899 L)


theorem branch00737 {P : Nat → Prop} (L : Laws P) : AtRow P 37398 41472 :=
  splitThree (r:=37398) (h:=41472) (l01905 L) (l01906 L) (l01907 L)


theorem branch00738 {P : Nat → Prop} (L : Laws P) : AtRow P 9750 13824 :=
  splitThree (r:=9750) (h:=13824) (branch00735 L) (branch00736 L) (branch00737 L)


theorem branch00739 {P : Nat → Prop} (L : Laws P) : AtRow P 2838 6912 :=
  splitTwo (r:=2838) (h:=6912) (branch00734 L) (branch00738 L)


theorem branch00740 {P : Nat → Prop} (L : Laws P) : AtRow P 6294 41472 :=
  splitThree (r:=6294) (h:=41472) (l06583 L) (l01902 L) (l01903 L)


theorem branch00741 {P : Nat → Prop} (L : Laws P) : AtRow P 20118 41472 :=
  splitThree (r:=20118) (h:=41472) (l06586 L) (l06587 L) (l06588 L)


theorem branch00742 {P : Nat → Prop} (L : Laws P) : AtRow P 33942 41472 :=
  splitThree (r:=33942) (h:=41472) (l01900 L) (l01901 L) (l01269 L)


theorem branch00743 {P : Nat → Prop} (L : Laws P) : AtRow P 6294 13824 :=
  splitThree (r:=6294) (h:=13824) (branch00740 L) (branch00741 L) (branch00742 L)


theorem branch00744 {P : Nat → Prop} (L : Laws P) : AtRow P 13206 13824 :=
  splitThree (r:=13206) (h:=13824) (l00753 L) (l00754 L) (l00755 L)


theorem branch00745 {P : Nat → Prop} (L : Laws P) : AtRow P 6294 6912 :=
  splitTwo (r:=6294) (h:=6912) (branch00743 L) (branch00744 L)


theorem branch00746 {P : Nat → Prop} (L : Laws P) : AtRow P 2838 3456 :=
  splitTwo (r:=2838) (h:=3456) (branch00739 L) (branch00745 L)


theorem branch00747 {P : Nat → Prop} (L : Laws P) : AtRow P 534 1152 :=
  splitThree (r:=534) (h:=1152) (branch00707 L) (branch00728 L) (branch00746 L)


theorem branch00748 {P : Nat → Prop} (L : Laws P) : AtRow P 918 13824 :=
  splitThree (r:=918) (h:=13824) (l00762 L) (l00763 L) (l00764 L)


theorem branch00749 {P : Nat → Prop} (L : Laws P) : AtRow P 5526 13824 :=
  splitThree (r:=5526) (h:=13824) (l00766 L) (l00767 L) (l00765 L)


theorem branch00750 {P : Nat → Prop} (L : Laws P) : AtRow P 10134 13824 :=
  splitThree (r:=10134) (h:=13824) (l00770 L) (l00768 L) (l00769 L)


theorem branch00751 {P : Nat → Prop} (L : Laws P) : AtRow P 918 4608 :=
  splitThree (r:=918) (h:=4608) (branch00748 L) (branch00749 L) (branch00750 L)


theorem branch00752 {P : Nat → Prop} (L : Laws P) : AtRow P 3222 41472 :=
  splitThree (r:=3222) (h:=41472) (l06629 L) (l02021 L) (l02022 L)


theorem branch00753 {P : Nat → Prop} (L : Laws P) : AtRow P 17046 41472 :=
  splitThree (r:=17046) (h:=41472) (l02025 L) (l02026 L) (l06640 L)


theorem branch00754 {P : Nat → Prop} (L : Laws P) : AtRow P 30870 41472 :=
  splitThree (r:=30870) (h:=41472) (l06641 L) (l06642 L) (l02027 L)


theorem branch00755 {P : Nat → Prop} (L : Laws P) : AtRow P 3222 13824 :=
  splitThree (r:=3222) (h:=13824) (branch00752 L) (branch00753 L) (branch00754 L)


theorem branch00756 {P : Nat → Prop} (L : Laws P) : AtRow P 7830 41472 :=
  splitThree (r:=7830) (h:=41472) (l01963 L) (l01964 L) (l01290 L)


theorem branch00757 {P : Nat → Prop} (L : Laws P) : AtRow P 21654 41472 :=
  splitThree (r:=21654) (h:=41472) (l01956 L) (l01957 L) (l01958 L)


theorem branch00758 {P : Nat → Prop} (L : Laws P) : AtRow P 35478 41472 :=
  splitThree (r:=35478) (h:=41472) (l06601 L) (l01962 L) (l01289 L)


theorem branch00759 {P : Nat → Prop} (L : Laws P) : AtRow P 7830 13824 :=
  splitThree (r:=7830) (h:=13824) (branch00756 L) (branch00757 L) (branch00758 L)


theorem branch00760 {P : Nat → Prop} (L : Laws P) : AtRow P 12438 41472 :=
  splitThree (r:=12438) (h:=41472) (l06612 L) (l02001 L) (l06613 L)


theorem branch00761 {P : Nat → Prop} (L : Laws P) : AtRow P 26262 41472 :=
  splitThree (r:=26262) (h:=41472) (l02002 L) (l02003 L) (l02004 L)


theorem branch00762 {P : Nat → Prop} (L : Laws P) : AtRow P 40086 41472 :=
  splitThree (r:=40086) (h:=41472) (l06624 L) (l02005 L) (l06625 L)


theorem branch00763 {P : Nat → Prop} (L : Laws P) : AtRow P 12438 13824 :=
  splitThree (r:=12438) (h:=13824) (branch00760 L) (branch00761 L) (branch00762 L)


theorem branch00764 {P : Nat → Prop} (L : Laws P) : AtRow P 3222 4608 :=
  splitThree (r:=3222) (h:=4608) (branch00755 L) (branch00759 L) (branch00763 L)


theorem branch00765 {P : Nat → Prop} (L : Laws P) : AtRow P 918 2304 :=
  splitTwo (r:=918) (h:=2304) (branch00751 L) (branch00764 L)


theorem branch00766 {P : Nat → Prop} (L : Laws P) : AtRow P 2070 41472 :=
  splitThree (r:=2070) (h:=41472) (l06607 L) (l02000 L) (l06608 L)


theorem branch00767 {P : Nat → Prop} (L : Laws P) : AtRow P 98838 248832 :=
  splitThree (r:=98838) (h:=248832) (l10093 L) (l10094 L) (l10873 L)


theorem branch00768 {P : Nat → Prop} (L : Laws P) : AtRow P 223254 1492992 :=
  splitThree (r:=223254) (h:=1492992) (l11583 L) (l11584 L) (l11585 L)


theorem branch00769 {P : Nat → Prop} (L : Laws P) : AtRow P 223254 746496 :=
  splitTwo (r:=223254) (h:=746496) (branch00768 L) (l11166 L)


theorem branch00770 {P : Nat → Prop} (L : Laws P) : AtRow P 223254 248832 :=
  splitThree (r:=223254) (h:=248832) (branch00769 L) (l10095 L) (l10096 L)


theorem branch00771 {P : Nat → Prop} (L : Laws P) : AtRow P 98838 124416 :=
  splitTwo (r:=98838) (h:=124416) (branch00767 L) (branch00770 L)


theorem branch00772 {P : Nat → Prop} (L : Laws P) : AtRow P 15894 41472 :=
  splitThree (r:=15894) (h:=41472) (l06614 L) (l06615 L) (branch00771 L)


theorem branch00773 {P : Nat → Prop} (L : Laws P) : AtRow P 29718 41472 :=
  splitThree (r:=29718) (h:=41472) (l06621 L) (l06622 L) (l06623 L)


theorem branch00774 {P : Nat → Prop} (L : Laws P) : AtRow P 2070 13824 :=
  splitThree (r:=2070) (h:=13824) (branch00766 L) (branch00772 L) (branch00773 L)


theorem branch00775 {P : Nat → Prop} (L : Laws P) : AtRow P 6678 41472 :=
  splitThree (r:=6678) (h:=41472) (l06636 L) (l02023 L) (l06637 L)


theorem branch00776 {P : Nat → Prop} (L : Laws P) : AtRow P 20502 41472 :=
  splitThree (r:=20502) (h:=41472) (l02028 L) (l02029 L) (l02030 L)


theorem branch00777 {P : Nat → Prop} (L : Laws P) : AtRow P 34326 41472 :=
  splitThree (r:=34326) (h:=41472) (l06633 L) (l06634 L) (l06635 L)


theorem branch00778 {P : Nat → Prop} (L : Laws P) : AtRow P 6678 13824 :=
  splitThree (r:=6678) (h:=13824) (branch00775 L) (branch00776 L) (branch00777 L)


theorem branch00779 {P : Nat → Prop} (L : Laws P) : AtRow P 11286 41472 :=
  splitThree (r:=11286) (h:=41472) (l06596 L) (l06597 L) (l06598 L)


theorem branch00780 {P : Nat → Prop} (L : Laws P) : AtRow P 25110 41472 :=
  splitThree (r:=25110) (h:=41472) (l01288 L) (l01960 L) (l01961 L)


theorem branch00781 {P : Nat → Prop} (L : Laws P) : AtRow P 38934 41472 :=
  splitThree (r:=38934) (h:=41472) (l01968 L) (l01969 L) (l01970 L)


theorem branch00782 {P : Nat → Prop} (L : Laws P) : AtRow P 11286 13824 :=
  splitThree (r:=11286) (h:=13824) (branch00779 L) (branch00780 L) (branch00781 L)


theorem branch00783 {P : Nat → Prop} (L : Laws P) : AtRow P 2070 4608 :=
  splitThree (r:=2070) (h:=4608) (branch00774 L) (branch00778 L) (branch00782 L)


theorem branch00784 {P : Nat → Prop} (L : Laws P) : AtRow P 4374 124416 :=
  splitTwo (r:=4374) (h:=124416) (l09339 L) (l09340 L)


theorem branch00785 {P : Nat → Prop} (L : Laws P) : AtRow P 4374 41472 :=
  splitThree (r:=4374) (h:=41472) (branch00784 L) (l01959 L) (l01287 L)


theorem branch00786 {P : Nat → Prop} (L : Laws P) : AtRow P 18198 41472 :=
  splitThree (r:=18198) (h:=41472) (l01965 L) (l01966 L) (l01967 L)


theorem branch00787 {P : Nat → Prop} (L : Laws P) : AtRow P 114966 124416 :=
  splitTwo (r:=114966) (h:=124416) (l09337 L) (l09338 L)


theorem branch00788 {P : Nat → Prop} (L : Laws P) : AtRow P 32022 41472 :=
  splitThree (r:=32022) (h:=41472) (l06599 L) (l06600 L) (branch00787 L)


theorem branch00789 {P : Nat → Prop} (L : Laws P) : AtRow P 4374 13824 :=
  splitThree (r:=4374) (h:=13824) (branch00785 L) (branch00786 L) (branch00788 L)


theorem branch00790 {P : Nat → Prop} (L : Laws P) : AtRow P 8982 41472 :=
  splitThree (r:=8982) (h:=41472) (l06618 L) (l06619 L) (l06620 L)


theorem branch00791 {P : Nat → Prop} (L : Laws P) : AtRow P 22806 41472 :=
  splitThree (r:=22806) (h:=41472) (l06609 L) (l06610 L) (l06611 L)


theorem branch00792 {P : Nat → Prop} (L : Laws P) : AtRow P 36630 124416 :=
  splitTwo (r:=36630) (h:=124416) (l09341 L) (l09342 L)


theorem branch00793 {P : Nat → Prop} (L : Laws P) : AtRow P 36630 41472 :=
  splitThree (r:=36630) (h:=41472) (branch00792 L) (l06616 L) (l06617 L)


theorem branch00794 {P : Nat → Prop} (L : Laws P) : AtRow P 8982 13824 :=
  splitThree (r:=8982) (h:=13824) (branch00790 L) (branch00791 L) (branch00793 L)


theorem branch00795 {P : Nat → Prop} (L : Laws P) : AtRow P 13590 41472 :=
  splitThree (r:=13590) (h:=41472) (l06630 L) (l06631 L) (l06632 L)


theorem branch00796 {P : Nat → Prop} (L : Laws P) : AtRow P 27414 41472 :=
  splitThree (r:=27414) (h:=41472) (l06638 L) (l06639 L) (l02024 L)


theorem branch00797 {P : Nat → Prop} (L : Laws P) : AtRow P 41238 41472 :=
  splitThree (r:=41238) (h:=41472) (l02031 L) (l02032 L) (l02033 L)


theorem branch00798 {P : Nat → Prop} (L : Laws P) : AtRow P 13590 13824 :=
  splitThree (r:=13590) (h:=13824) (branch00795 L) (branch00796 L) (branch00797 L)


theorem branch00799 {P : Nat → Prop} (L : Laws P) : AtRow P 4374 4608 :=
  splitThree (r:=4374) (h:=4608) (branch00789 L) (branch00794 L) (branch00798 L)


theorem branch00800 {P : Nat → Prop} (L : Laws P) : AtRow P 2070 2304 :=
  splitTwo (r:=2070) (h:=2304) (branch00783 L) (branch00799 L)


theorem branch00801 {P : Nat → Prop} (L : Laws P) : AtRow P 918 1152 :=
  splitTwo (r:=918) (h:=1152) (branch00765 L) (branch00800 L)


theorem branch00802 {P : Nat → Prop} (L : Laws P) : AtRow P 150 384 :=
  splitThree (r:=150) (h:=384) (branch00693 L) (branch00747 L) (branch00801 L)


theorem branch00803 {P : Nat → Prop} (L : Laws P) : AtRow P 342 6912 :=
  splitThree (r:=342) (h:=6912) (l00364 L) (l00366 L) (l00365 L)


theorem branch00804 {P : Nat → Prop} (L : Laws P) : AtRow P 2646 6912 :=
  splitThree (r:=2646) (h:=6912) (l00361 L) (l00363 L) (l00362 L)


theorem branch00805 {P : Nat → Prop} (L : Laws P) : AtRow P 4950 6912 :=
  splitThree (r:=4950) (h:=6912) (l00368 L) (l00367 L) (l00369 L)


theorem branch00806 {P : Nat → Prop} (L : Laws P) : AtRow P 342 2304 :=
  splitThree (r:=342) (h:=2304) (branch00803 L) (branch00804 L) (branch00805 L)


theorem branch00807 {P : Nat → Prop} (L : Laws P) : AtRow P 1494 41472 :=
  splitThree (r:=1494) (h:=41472) (l02006 L) (l06626 L) (l02007 L)


theorem branch00808 {P : Nat → Prop} (L : Laws P) : AtRow P 15318 41472 :=
  splitThree (r:=15318) (h:=41472) (l02011 L) (l02012 L) (l02013 L)


theorem branch00809 {P : Nat → Prop} (L : Laws P) : AtRow P 29142 41472 :=
  splitThree (r:=29142) (h:=41472) (l02019 L) (l06628 L) (l02020 L)


theorem branch00810 {P : Nat → Prop} (L : Laws P) : AtRow P 1494 13824 :=
  splitThree (r:=1494) (h:=13824) (branch00807 L) (branch00808 L) (branch00809 L)


theorem branch00811 {P : Nat → Prop} (L : Laws P) : AtRow P 6102 41472 :=
  splitThree (r:=6102) (h:=41472) (l01977 L) (l01978 L) (l01979 L)


theorem branch00812 {P : Nat → Prop} (L : Laws P) : AtRow P 19926 41472 :=
  splitThree (r:=19926) (h:=41472) (l01983 L) (l01984 L) (l01291 L)


theorem branch00813 {P : Nat → Prop} (L : Laws P) : AtRow P 33750 41472 :=
  splitThree (r:=33750) (h:=41472) (l01974 L) (l01975 L) (l01976 L)


theorem branch00814 {P : Nat → Prop} (L : Laws P) : AtRow P 6102 13824 :=
  splitThree (r:=6102) (h:=13824) (branch00811 L) (branch00812 L) (branch00813 L)


theorem branch00815 {P : Nat → Prop} (L : Laws P) : AtRow P 10710 41472 :=
  splitThree (r:=10710) (h:=41472) (l01987 L) (l01988 L) (l01989 L)


theorem branch00816 {P : Nat → Prop} (L : Laws P) : AtRow P 24534 41472 :=
  splitThree (r:=24534) (h:=41472) (l01994 L) (l01995 L) (l06604 L)


theorem branch00817 {P : Nat → Prop} (L : Laws P) : AtRow P 38358 41472 :=
  splitThree (r:=38358) (h:=41472) (l01998 L) (l06606 L) (l01999 L)


theorem branch00818 {P : Nat → Prop} (L : Laws P) : AtRow P 10710 13824 :=
  splitThree (r:=10710) (h:=13824) (branch00815 L) (branch00816 L) (branch00817 L)


theorem branch00819 {P : Nat → Prop} (L : Laws P) : AtRow P 1494 4608 :=
  splitThree (r:=1494) (h:=4608) (branch00810 L) (branch00814 L) (branch00818 L)


theorem branch00820 {P : Nat → Prop} (L : Laws P) : AtRow P 3798 41472 :=
  splitThree (r:=3798) (h:=41472) (l01993 L) (l06602 L) (l06603 L)


theorem branch00821 {P : Nat → Prop} (L : Laws P) : AtRow P 17622 41472 :=
  splitThree (r:=17622) (h:=41472) (l06605 L) (l01996 L) (l01997 L)


theorem branch00822 {P : Nat → Prop} (L : Laws P) : AtRow P 31446 41472 :=
  splitThree (r:=31446) (h:=41472) (l01990 L) (l01991 L) (l01992 L)


theorem branch00823 {P : Nat → Prop} (L : Laws P) : AtRow P 3798 13824 :=
  splitThree (r:=3798) (h:=13824) (branch00820 L) (branch00821 L) (branch00822 L)


theorem branch00824 {P : Nat → Prop} (L : Laws P) : AtRow P 8406 41472 :=
  splitThree (r:=8406) (h:=41472) (l02017 L) (l06627 L) (l02018 L)


theorem branch00825 {P : Nat → Prop} (L : Laws P) : AtRow P 22230 41472 :=
  splitThree (r:=22230) (h:=41472) (l02008 L) (l02009 L) (l02010 L)


theorem branch00826 {P : Nat → Prop} (L : Laws P) : AtRow P 36054 41472 :=
  splitThree (r:=36054) (h:=41472) (l02014 L) (l02015 L) (l02016 L)


theorem branch00827 {P : Nat → Prop} (L : Laws P) : AtRow P 8406 13824 :=
  splitThree (r:=8406) (h:=13824) (branch00824 L) (branch00825 L) (branch00826 L)


theorem branch00828 {P : Nat → Prop} (L : Laws P) : AtRow P 13014 41472 :=
  splitThree (r:=13014) (h:=41472) (l01971 L) (l01972 L) (l01973 L)


theorem branch00829 {P : Nat → Prop} (L : Laws P) : AtRow P 26838 41472 :=
  splitThree (r:=26838) (h:=41472) (l01980 L) (l01981 L) (l01982 L)


theorem branch00830 {P : Nat → Prop} (L : Laws P) : AtRow P 40662 41472 :=
  splitThree (r:=40662) (h:=41472) (l01292 L) (l01985 L) (l01986 L)


theorem branch00831 {P : Nat → Prop} (L : Laws P) : AtRow P 13014 13824 :=
  splitThree (r:=13014) (h:=13824) (branch00828 L) (branch00829 L) (branch00830 L)


theorem branch00832 {P : Nat → Prop} (L : Laws P) : AtRow P 3798 4608 :=
  splitThree (r:=3798) (h:=4608) (branch00823 L) (branch00827 L) (branch00831 L)


theorem branch00833 {P : Nat → Prop} (L : Laws P) : AtRow P 1494 2304 :=
  splitTwo (r:=1494) (h:=2304) (branch00819 L) (branch00832 L)


theorem branch00834 {P : Nat → Prop} (L : Laws P) : AtRow P 342 1152 :=
  splitTwo (r:=342) (h:=1152) (branch00806 L) (branch00833 L)


theorem branch00835 {P : Nat → Prop} (L : Laws P) : AtRow P 726 41472 :=
  splitThree (r:=726) (h:=41472) (l01671 L) (l01672 L) (l01673 L)


theorem branch00836 {P : Nat → Prop} (L : Laws P) : AtRow P 14550 41472 :=
  splitThree (r:=14550) (h:=41472) (l06457 L) (l01676 L) (l06458 L)


theorem branch00837 {P : Nat → Prop} (L : Laws P) : AtRow P 28374 41472 :=
  splitThree (r:=28374) (h:=41472) (l06462 L) (l01679 L) (l06463 L)


theorem branch00838 {P : Nat → Prop} (L : Laws P) : AtRow P 726 13824 :=
  splitThree (r:=726) (h:=13824) (branch00835 L) (branch00836 L) (branch00837 L)


theorem branch00839 {P : Nat → Prop} (L : Laws P) : AtRow P 7638 41472 :=
  splitThree (r:=7638) (h:=41472) (l01678 L) (l06460 L) (l06461 L)


theorem branch00840 {P : Nat → Prop} (L : Laws P) : AtRow P 21462 41472 :=
  splitThree (r:=21462) (h:=41472) (l01674 L) (l01675 L) (l06456 L)


theorem branch00841 {P : Nat → Prop} (L : Laws P) : AtRow P 76758 124416 :=
  splitTwo (r:=76758) (h:=124416) (l09282 L) (l09283 L)


theorem branch00842 {P : Nat → Prop} (L : Laws P) : AtRow P 35286 41472 :=
  splitThree (r:=35286) (h:=41472) (l06459 L) (branch00841 L) (l01677 L)


theorem branch00843 {P : Nat → Prop} (L : Laws P) : AtRow P 7638 13824 :=
  splitThree (r:=7638) (h:=13824) (branch00839 L) (branch00840 L) (branch00842 L)


theorem branch00844 {P : Nat → Prop} (L : Laws P) : AtRow P 726 6912 :=
  splitTwo (r:=726) (h:=6912) (branch00838 L) (branch00843 L)


theorem branch00845 {P : Nat → Prop} (L : Laws P) : AtRow P 3030 41472 :=
  splitThree (r:=3030) (h:=41472) (l01659 L) (l01660 L) (l01661 L)


theorem branch00846 {P : Nat → Prop} (L : Laws P) : AtRow P 23766 41472 :=
  splitThree (r:=23766) (h:=41472) (l01662 L) (l01663 L) (l01664 L)


theorem branch00847 {P : Nat → Prop} (L : Laws P) : AtRow P 3030 20736 :=
  splitTwo (r:=3030) (h:=20736) (branch00845 L) (branch00846 L)


theorem branch00848 {P : Nat → Prop} (L : Laws P) : AtRow P 16854 41472 :=
  splitThree (r:=16854) (h:=41472) (l01665 L) (l01666 L) (l01667 L)


theorem branch00849 {P : Nat → Prop} (L : Laws P) : AtRow P 37590 41472 :=
  splitThree (r:=37590) (h:=41472) (l01668 L) (l01669 L) (l01670 L)


theorem branch00850 {P : Nat → Prop} (L : Laws P) : AtRow P 16854 20736 :=
  splitTwo (r:=16854) (h:=20736) (branch00848 L) (branch00849 L)


theorem branch00851 {P : Nat → Prop} (L : Laws P) : AtRow P 3030 6912 :=
  splitThree (r:=3030) (h:=6912) (branch00847 L) (l00313 L) (branch00850 L)


theorem branch00852 {P : Nat → Prop} (L : Laws P) : AtRow P 5334 41472 :=
  splitThree (r:=5334) (h:=41472) (l01641 L) (l06439 L) (l01642 L)


theorem branch00853 {P : Nat → Prop} (L : Laws P) : AtRow P 19158 41472 :=
  splitThree (r:=19158) (h:=41472) (l01646 L) (l06440 L) (l06441 L)


theorem branch00854 {P : Nat → Prop} (L : Laws P) : AtRow P 32982 41472 :=
  splitThree (r:=32982) (h:=41472) (l01638 L) (l01639 L) (l01640 L)


theorem branch00855 {P : Nat → Prop} (L : Laws P) : AtRow P 5334 13824 :=
  splitThree (r:=5334) (h:=13824) (branch00852 L) (branch00853 L) (branch00854 L)


theorem branch00856 {P : Nat → Prop} (L : Laws P) : AtRow P 12246 41472 :=
  splitThree (r:=12246) (h:=41472) (l01635 L) (l01636 L) (l01637 L)


theorem branch00857 {P : Nat → Prop} (L : Laws P) : AtRow P 26070 41472 :=
  splitThree (r:=26070) (h:=41472) (l01643 L) (l01644 L) (l01645 L)


theorem branch00858 {P : Nat → Prop} (L : Laws P) : AtRow P 39894 41472 :=
  splitThree (r:=39894) (h:=41472) (l06442 L) (l01647 L) (l01648 L)


theorem branch00859 {P : Nat → Prop} (L : Laws P) : AtRow P 12246 13824 :=
  splitThree (r:=12246) (h:=13824) (branch00856 L) (branch00857 L) (branch00858 L)


theorem branch00860 {P : Nat → Prop} (L : Laws P) : AtRow P 5334 6912 :=
  splitTwo (r:=5334) (h:=6912) (branch00855 L) (branch00859 L)


theorem branch00861 {P : Nat → Prop} (L : Laws P) : AtRow P 726 2304 :=
  splitThree (r:=726) (h:=2304) (branch00844 L) (branch00851 L) (branch00860 L)


theorem branch00862 {P : Nat → Prop} (L : Laws P) : AtRow P 1878 6912 :=
  splitThree (r:=1878) (h:=6912) (l00307 L) (l00309 L) (l00308 L)


theorem branch00863 {P : Nat → Prop} (L : Laws P) : AtRow P 4182 6912 :=
  splitThree (r:=4182) (h:=6912) (l00316 L) (l00315 L) (l00317 L)


theorem branch00864 {P : Nat → Prop} (L : Laws P) : AtRow P 6486 6912 :=
  splitThree (r:=6486) (h:=6912) (l00312 L) (l00311 L) (l00314 L)


theorem branch00865 {P : Nat → Prop} (L : Laws P) : AtRow P 1878 2304 :=
  splitThree (r:=1878) (h:=2304) (branch00862 L) (branch00863 L) (branch00864 L)


theorem branch00866 {P : Nat → Prop} (L : Laws P) : AtRow P 726 1152 :=
  splitTwo (r:=726) (h:=1152) (branch00861 L) (branch00865 L)


theorem branch00867 {P : Nat → Prop} (L : Laws P) : AtRow P 1110 6912 :=
  splitThree (r:=1110) (h:=6912) (l00353 L) (l00355 L) (l00354 L)


theorem branch00868 {P : Nat → Prop} (L : Laws P) : AtRow P 4566 41472 :=
  splitThree (r:=4566) (h:=41472) (l01887 L) (l01888 L) (l06582 L)


theorem branch00869 {P : Nat → Prop} (L : Laws P) : AtRow P 18390 41472 :=
  splitThree (r:=18390) (h:=41472) (l01892 L) (l01893 L) (l01265 L)


theorem branch00870 {P : Nat → Prop} (L : Laws P) : AtRow P 32214 41472 :=
  splitThree (r:=32214) (h:=41472) (l01885 L) (l01886 L) (l06581 L)


theorem branch00871 {P : Nat → Prop} (L : Laws P) : AtRow P 4566 13824 :=
  splitThree (r:=4566) (h:=13824) (branch00868 L) (branch00869 L) (branch00870 L)


theorem branch00872 {P : Nat → Prop} (L : Laws P) : AtRow P 11478 41472 :=
  splitThree (r:=11478) (h:=41472) (l01882 L) (l01883 L) (l01884 L)


theorem branch00873 {P : Nat → Prop} (L : Laws P) : AtRow P 25302 41472 :=
  splitThree (r:=25302) (h:=41472) (l01889 L) (l01890 L) (l01891 L)


theorem branch00874 {P : Nat → Prop} (L : Laws P) : AtRow P 39126 41472 :=
  splitThree (r:=39126) (h:=41472) (l01266 L) (l01894 L) (l01895 L)


theorem branch00875 {P : Nat → Prop} (L : Laws P) : AtRow P 11478 13824 :=
  splitThree (r:=11478) (h:=13824) (branch00872 L) (branch00873 L) (branch00874 L)


theorem branch00876 {P : Nat → Prop} (L : Laws P) : AtRow P 4566 6912 :=
  splitTwo (r:=4566) (h:=6912) (branch00871 L) (branch00875 L)


theorem branch00877 {P : Nat → Prop} (L : Laws P) : AtRow P 1110 3456 :=
  splitTwo (r:=1110) (h:=3456) (branch00867 L) (branch00876 L)


theorem branch00878 {P : Nat → Prop} (L : Laws P) : AtRow P 16086 41472 :=
  splitThree (r:=16086) (h:=41472) (l01923 L) (l01276 L) (l01277 L)


theorem branch00879 {P : Nat → Prop} (L : Laws P) : AtRow P 36822 41472 :=
  splitThree (r:=36822) (h:=41472) (l01278 L) (l01924 L) (l01279 L)


theorem branch00880 {P : Nat → Prop} (L : Laws P) : AtRow P 16086 20736 :=
  splitTwo (r:=16086) (h:=20736) (branch00878 L) (branch00879 L)


theorem branch00881 {P : Nat → Prop} (L : Laws P) : AtRow P 5718 10368 :=
  splitTwo (r:=5718) (h:=10368) (l00356 L) (branch00880 L)


theorem branch00882 {P : Nat → Prop} (L : Laws P) : AtRow P 9174 41472 :=
  splitThree (r:=9174) (h:=41472) (l01925 L) (l01926 L) (l01927 L)


theorem branch00883 {P : Nat → Prop} (L : Laws P) : AtRow P 29910 41472 :=
  splitThree (r:=29910) (h:=41472) (l01928 L) (l01929 L) (l01930 L)


theorem branch00884 {P : Nat → Prop} (L : Laws P) : AtRow P 9174 20736 :=
  splitTwo (r:=9174) (h:=20736) (branch00882 L) (branch00883 L)


theorem branch00885 {P : Nat → Prop} (L : Laws P) : AtRow P 9174 10368 :=
  splitTwo (r:=9174) (h:=10368) (branch00884 L) (l00357 L)


theorem branch00886 {P : Nat → Prop} (L : Laws P) : AtRow P 2262 3456 :=
  splitThree (r:=2262) (h:=3456) (l00205 L) (branch00881 L) (branch00885 L)


theorem branch00887 {P : Nat → Prop} (L : Laws P) : AtRow P 3414 6912 :=
  splitThree (r:=3414) (h:=6912) (l00358 L) (l00360 L) (l00359 L)


theorem branch00888 {P : Nat → Prop} (L : Laws P) : AtRow P 6870 41472 :=
  splitThree (r:=6870) (h:=41472) (l01949 L) (l01950 L) (l01285 L)


theorem branch00889 {P : Nat → Prop} (L : Laws P) : AtRow P 20694 41472 :=
  splitThree (r:=20694) (h:=41472) (l01951 L) (l01952 L) (l01953 L)


theorem branch00890 {P : Nat → Prop} (L : Laws P) : AtRow P 6870 13824 :=
  splitThree (r:=6870) (h:=13824) (branch00888 L) (branch00889 L) (l00761 L)


theorem branch00891 {P : Nat → Prop} (L : Laws P) : AtRow P 594390 1492992 :=
  splitThree (r:=594390) (h:=1492992) (l11580 L) (l11581 L) (l11582 L)


theorem branch00892 {P : Nat → Prop} (L : Laws P) : AtRow P 594390 746496 :=
  splitTwo (r:=594390) (h:=746496) (branch00891 L) (l11163 L)


theorem branch00893 {P : Nat → Prop} (L : Laws P) : AtRow P 96726 248832 :=
  splitThree (r:=96726) (h:=248832) (l10872 L) (l10090 L) (branch00892 L)


theorem branch00894 {P : Nat → Prop} (L : Laws P) : AtRow P 221142 746496 :=
  splitTwo (r:=221142) (h:=746496) (l11164 L) (l11165 L)


theorem branch00895 {P : Nat → Prop} (L : Laws P) : AtRow P 221142 248832 :=
  splitThree (r:=221142) (h:=248832) (branch00894 L) (l10091 L) (l10092 L)


theorem branch00896 {P : Nat → Prop} (L : Laws P) : AtRow P 96726 124416 :=
  splitTwo (r:=96726) (h:=124416) (branch00893 L) (branch00895 L)


theorem branch00897 {P : Nat → Prop} (L : Laws P) : AtRow P 13782 41472 :=
  splitThree (r:=13782) (h:=41472) (l01284 L) (l01948 L) (branch00896 L)


theorem branch00898 {P : Nat → Prop} (L : Laws P) : AtRow P 27606 41472 :=
  splitThree (r:=27606) (h:=41472) (l01286 L) (l06593 L) (l06594 L)


theorem branch00899 {P : Nat → Prop} (L : Laws P) : AtRow P 41430 41472 :=
  splitThree (r:=41430) (h:=41472) (l01954 L) (l01955 L) (l06595 L)


theorem branch00900 {P : Nat → Prop} (L : Laws P) : AtRow P 13782 13824 :=
  splitThree (r:=13782) (h:=13824) (branch00897 L) (branch00898 L) (branch00899 L)


theorem branch00901 {P : Nat → Prop} (L : Laws P) : AtRow P 6870 6912 :=
  splitTwo (r:=6870) (h:=6912) (branch00890 L) (branch00900 L)


theorem branch00902 {P : Nat → Prop} (L : Laws P) : AtRow P 3414 3456 :=
  splitTwo (r:=3414) (h:=3456) (branch00887 L) (branch00901 L)


theorem branch00903 {P : Nat → Prop} (L : Laws P) : AtRow P 1110 1152 :=
  splitThree (r:=1110) (h:=1152) (branch00877 L) (branch00886 L) (branch00902 L)


theorem branch00904 {P : Nat → Prop} (L : Laws P) : AtRow P 342 384 :=
  splitThree (r:=342) (h:=384) (branch00834 L) (branch00866 L) (branch00903 L)


theorem branch00905 {P : Nat → Prop} (L : Laws P) : AtRow P 150 192 :=
  splitTwo (r:=150) (h:=192) (branch00802 L) (branch00904 L)


theorem branch00906 {P : Nat → Prop} (L : Laws P) : AtRow P 54 96 :=
  splitTwo (r:=54) (h:=96) (branch00623 L) (branch00905 L)


theorem branch00907 {P : Nat → Prop} (L : Laws P) : AtRow P 6 48 :=
  splitTwo (r:=6) (h:=48) (branch00619 L) (branch00906 L)


theorem branch00908 {P : Nat → Prop} (L : Laws P) : AtRow P 30 576 :=
  splitThree (r:=30) (h:=576) (l00039 L) (l00041 L) (l00040 L)


theorem branch00909 {P : Nat → Prop} (L : Laws P) : AtRow P 222 576 :=
  splitThree (r:=222) (h:=576) (l00036 L) (l00038 L) (l00037 L)


theorem branch00910 {P : Nat → Prop} (L : Laws P) : AtRow P 414 576 :=
  splitThree (r:=414) (h:=576) (l00049 L) (l00048 L) (l00050 L)


theorem branch00911 {P : Nat → Prop} (L : Laws P) : AtRow P 30 192 :=
  splitThree (r:=30) (h:=192) (branch00908 L) (branch00909 L) (branch00910 L)


theorem branch00912 {P : Nat → Prop} (L : Laws P) : AtRow P 126 6912 :=
  splitThree (r:=126) (h:=6912) (l00379 L) (l00381 L) (l00380 L)


theorem branch00913 {P : Nat → Prop} (L : Laws P) : AtRow P 2430 6912 :=
  splitThree (r:=2430) (h:=6912) (l00385 L) (l00387 L) (l00386 L)


theorem branch00914 {P : Nat → Prop} (L : Laws P) : AtRow P 4734 6912 :=
  splitThree (r:=4734) (h:=6912) (l00383 L) (l00382 L) (l00384 L)


theorem branch00915 {P : Nat → Prop} (L : Laws P) : AtRow P 126 2304 :=
  splitThree (r:=126) (h:=2304) (branch00912 L) (branch00913 L) (branch00914 L)


theorem branch00916 {P : Nat → Prop} (L : Laws P) : AtRow P 1278 41472 :=
  splitThree (r:=1278) (h:=41472) (l06771 L) (l06772 L) (l06773 L)


theorem branch00917 {P : Nat → Prop} (L : Laws P) : AtRow P 180990 248832 :=
  splitThree (r:=180990) (h:=248832) (l10890 L) (l10116 L) (l10117 L)


theorem branch00918 {P : Nat → Prop} (L : Laws P) : AtRow P 56574 124416 :=
  splitTwo (r:=56574) (h:=124416) (l09375 L) (branch00917 L)


theorem branch00919 {P : Nat → Prop} (L : Laws P) : AtRow P 15102 41472 :=
  splitThree (r:=15102) (h:=41472) (l02135 L) (branch00918 L) (l01303 L)


theorem branch00920 {P : Nat → Prop} (L : Laws P) : AtRow P 70398 124416 :=
  splitTwo (r:=70398) (h:=124416) (l09376 L) (l09377 L)


theorem branch00921 {P : Nat → Prop} (L : Laws P) : AtRow P 28926 41472 :=
  splitThree (r:=28926) (h:=41472) (l06779 L) (branch00920 L) (l02138 L)


theorem branch00922 {P : Nat → Prop} (L : Laws P) : AtRow P 1278 13824 :=
  splitThree (r:=1278) (h:=13824) (branch00916 L) (branch00919 L) (branch00921 L)


theorem branch00923 {P : Nat → Prop} (L : Laws P) : AtRow P 5886 41472 :=
  splitThree (r:=5886) (h:=41472) (l01312 L) (l02168 L) (l02169 L)


theorem branch00924 {P : Nat → Prop} (L : Laws P) : AtRow P 1388286 1492992 :=
  splitThree (r:=1388286) (h:=1492992) (l11594 L) (l11595 L) (l11853 L)


theorem branch00925 {P : Nat → Prop} (L : Laws P) : AtRow P 641790 746496 :=
  splitTwo (r:=641790) (h:=746496) (l11182 L) (branch00924 L)


theorem branch00926 {P : Nat → Prop} (L : Laws P) : AtRow P 144126 248832 :=
  splitThree (r:=144126) (h:=248832) (l10133 L) (l10134 L) (branch00925 L)


theorem branch00927 {P : Nat → Prop} (L : Laws P) : AtRow P 19710 124416 :=
  splitTwo (r:=19710) (h:=124416) (l09385 L) (branch00926 L)


theorem branch00928 {P : Nat → Prop} (L : Laws P) : AtRow P 61182 1492992 :=
  splitThree (r:=61182) (h:=1492992) (l11596 L) (l11597 L) (l11598 L)


theorem branch00929 {P : Nat → Prop} (L : Laws P) : AtRow P 61182 746496 :=
  splitTwo (r:=61182) (h:=746496) (branch00928 L) (l11183 L)


theorem branch00930 {P : Nat → Prop} (L : Laws P) : AtRow P 61182 248832 :=
  splitThree (r:=61182) (h:=248832) (branch00929 L) (l10135 L) (l10136 L)


theorem branch00931 {P : Nat → Prop} (L : Laws P) : AtRow P 61182 124416 :=
  splitTwo (r:=61182) (h:=124416) (branch00930 L) (l09386 L)


theorem branch00932 {P : Nat → Prop} (L : Laws P) : AtRow P 19710 41472 :=
  splitThree (r:=19710) (h:=41472) (branch00927 L) (branch00931 L) (l02172 L)


theorem branch00933 {P : Nat → Prop} (L : Laws P) : AtRow P 1443582 1492992 :=
  splitThree (r:=1443582) (h:=1492992) (l11591 L) (l11592 L) (l11593 L)


theorem branch00934 {P : Nat → Prop} (L : Laws P) : AtRow P 697086 746496 :=
  splitTwo (r:=697086) (h:=746496) (l11181 L) (branch00933 L)


theorem branch00935 {P : Nat → Prop} (L : Laws P) : AtRow P 199422 248832 :=
  splitThree (r:=199422) (h:=248832) (l10131 L) (l10132 L) (branch00934 L)


theorem branch00936 {P : Nat → Prop} (L : Laws P) : AtRow P 75006 124416 :=
  splitTwo (r:=75006) (h:=124416) (l09384 L) (branch00935 L)


theorem branch00937 {P : Nat → Prop} (L : Laws P) : AtRow P 33534 41472 :=
  splitThree (r:=33534) (h:=41472) (l02166 L) (branch00936 L) (l02167 L)


theorem branch00938 {P : Nat → Prop} (L : Laws P) : AtRow P 5886 13824 :=
  splitThree (r:=5886) (h:=13824) (branch00923 L) (branch00932 L) (branch00937 L)


theorem branch00939 {P : Nat → Prop} (L : Laws P) : AtRow P 10494 41472 :=
  splitThree (r:=10494) (h:=41472) (l02124 L) (l02125 L) (l06742 L)


theorem branch00940 {P : Nat → Prop} (L : Laws P) : AtRow P 24318 41472 :=
  splitThree (r:=24318) (h:=41472) (l01299 L) (l06746 L) (l06747 L)


theorem branch00941 {P : Nat → Prop} (L : Laws P) : AtRow P 38142 41472 :=
  splitThree (r:=38142) (h:=41472) (l06751 L) (l06752 L) (l06753 L)


theorem branch00942 {P : Nat → Prop} (L : Laws P) : AtRow P 10494 13824 :=
  splitThree (r:=10494) (h:=13824) (branch00939 L) (branch00940 L) (branch00941 L)


theorem branch00943 {P : Nat → Prop} (L : Laws P) : AtRow P 1278 4608 :=
  splitThree (r:=1278) (h:=4608) (branch00922 L) (branch00938 L) (branch00942 L)


theorem branch00944 {P : Nat → Prop} (L : Laws P) : AtRow P 3582 41472 :=
  splitThree (r:=3582) (h:=41472) (l06744 L) (l06745 L) (l01298 L)


theorem branch00945 {P : Nat → Prop} (L : Laws P) : AtRow P 17406 41472 :=
  splitThree (r:=17406) (h:=41472) (l06748 L) (l06749 L) (l06750 L)


theorem branch00946 {P : Nat → Prop} (L : Laws P) : AtRow P 31230 41472 :=
  splitThree (r:=31230) (h:=41472) (l06743 L) (l02126 L) (l02127 L)


theorem branch00947 {P : Nat → Prop} (L : Laws P) : AtRow P 3582 13824 :=
  splitThree (r:=3582) (h:=13824) (branch00944 L) (branch00945 L) (branch00946 L)


theorem branch00948 {P : Nat → Prop} (L : Laws P) : AtRow P 8190 41472 :=
  splitThree (r:=8190) (h:=41472) (l06777 L) (l06778 L) (l02137 L)


theorem branch00949 {P : Nat → Prop} (L : Laws P) : AtRow P 104958 124416 :=
  splitTwo (r:=104958) (h:=124416) (l09373 L) (l09374 L)


theorem branch00950 {P : Nat → Prop} (L : Laws P) : AtRow P 22014 41472 :=
  splitThree (r:=22014) (h:=41472) (l06774 L) (l06775 L) (branch00949 L)


theorem branch00951 {P : Nat → Prop} (L : Laws P) : AtRow P 35838 41472 :=
  splitThree (r:=35838) (h:=41472) (l01304 L) (l02136 L) (l06776 L)


theorem branch00952 {P : Nat → Prop} (L : Laws P) : AtRow P 8190 13824 :=
  splitThree (r:=8190) (h:=13824) (branch00948 L) (branch00950 L) (branch00951 L)


theorem branch00953 {P : Nat → Prop} (L : Laws P) : AtRow P 137214 1492992 :=
  splitThree (r:=137214) (h:=1492992) (l11588 L) (l11589 L) (l11590 L)


theorem branch00954 {P : Nat → Prop} (L : Laws P) : AtRow P 137214 746496 :=
  splitTwo (r:=137214) (h:=746496) (branch00953 L) (l11180 L)


theorem branch00955 {P : Nat → Prop} (L : Laws P) : AtRow P 137214 248832 :=
  splitThree (r:=137214) (h:=248832) (branch00954 L) (l10129 L) (l10130 L)


theorem branch00956 {P : Nat → Prop} (L : Laws P) : AtRow P 12798 124416 :=
  splitTwo (r:=12798) (h:=124416) (l09381 L) (branch00955 L)


theorem branch00957 {P : Nat → Prop} (L : Laws P) : AtRow P 95742 124416 :=
  splitTwo (r:=95742) (h:=124416) (l09382 L) (l09383 L)


theorem branch00958 {P : Nat → Prop} (L : Laws P) : AtRow P 12798 41472 :=
  splitThree (r:=12798) (h:=41472) (branch00956 L) (l02165 L) (branch00957 L)


theorem branch00959 {P : Nat → Prop} (L : Laws P) : AtRow P 26622 41472 :=
  splitThree (r:=26622) (h:=41472) (l02170 L) (l01313 L) (l02171 L)


theorem branch00960 {P : Nat → Prop} (L : Laws P) : AtRow P 81918 124416 :=
  splitTwo (r:=81918) (h:=124416) (l09387 L) (l09388 L)


theorem branch00961 {P : Nat → Prop} (L : Laws P) : AtRow P 123390 124416 :=
  splitTwo (r:=123390) (h:=124416) (l09389 L) (l09390 L)


theorem branch00962 {P : Nat → Prop} (L : Laws P) : AtRow P 40446 41472 :=
  splitThree (r:=40446) (h:=41472) (l06796 L) (branch00960 L) (branch00961 L)


theorem branch00963 {P : Nat → Prop} (L : Laws P) : AtRow P 12798 13824 :=
  splitThree (r:=12798) (h:=13824) (branch00958 L) (branch00959 L) (branch00962 L)


theorem branch00964 {P : Nat → Prop} (L : Laws P) : AtRow P 3582 4608 :=
  splitThree (r:=3582) (h:=4608) (branch00947 L) (branch00952 L) (branch00963 L)


theorem branch00965 {P : Nat → Prop} (L : Laws P) : AtRow P 1278 2304 :=
  splitTwo (r:=1278) (h:=2304) (branch00943 L) (branch00964 L)


theorem branch00966 {P : Nat → Prop} (L : Laws P) : AtRow P 126 1152 :=
  splitTwo (r:=126) (h:=1152) (branch00915 L) (branch00965 L)


theorem branch00967 {P : Nat → Prop} (L : Laws P) : AtRow P 510 6912 :=
  splitThree (r:=510) (h:=6912) (l00325 L) (l00329 L) (l00328 L)


theorem branch00968 {P : Nat → Prop} (L : Laws P) : AtRow P 2814 6912 :=
  splitThree (r:=2814) (h:=6912) (l00319 L) (l00323 L) (l00322 L)


theorem branch00969 {P : Nat → Prop} (L : Laws P) : AtRow P 5118 6912 :=
  splitThree (r:=5118) (h:=6912) (l00333 L) (l00332 L) (l00336 L)


theorem branch00970 {P : Nat → Prop} (L : Laws P) : AtRow P 510 2304 :=
  splitThree (r:=510) (h:=2304) (branch00967 L) (branch00968 L) (branch00969 L)


theorem branch00971 {P : Nat → Prop} (L : Laws P) : AtRow P 1662 6912 :=
  splitThree (r:=1662) (h:=6912) (l00331 L) (l00335 L) (l00334 L)


theorem branch00972 {P : Nat → Prop} (L : Laws P) : AtRow P 3966 6912 :=
  splitThree (r:=3966) (h:=6912) (l00327 L) (l00326 L) (l00330 L)


theorem branch00973 {P : Nat → Prop} (L : Laws P) : AtRow P 6270 6912 :=
  splitThree (r:=6270) (h:=6912) (l00321 L) (l00320 L) (l00324 L)


theorem branch00974 {P : Nat → Prop} (L : Laws P) : AtRow P 1662 2304 :=
  splitThree (r:=1662) (h:=2304) (branch00971 L) (branch00972 L) (branch00973 L)


theorem branch00975 {P : Nat → Prop} (L : Laws P) : AtRow P 510 1152 :=
  splitTwo (r:=510) (h:=1152) (branch00970 L) (branch00974 L)


theorem branch00976 {P : Nat → Prop} (L : Laws P) : AtRow P 894 6912 :=
  splitThree (r:=894) (h:=6912) (l00337 L) (l00339 L) (l00338 L)


theorem branch00977 {P : Nat → Prop} (L : Laws P) : AtRow P 4350 41472 :=
  splitThree (r:=4350) (h:=41472) (l06513 L) (l01724 L) (l06514 L)


theorem branch00978 {P : Nat → Prop} (L : Laws P) : AtRow P 18174 41472 :=
  splitThree (r:=18174) (h:=41472) (l01728 L) (l01729 L) (l01730 L)


theorem branch00979 {P : Nat → Prop} (L : Laws P) : AtRow P 31998 41472 :=
  splitThree (r:=31998) (h:=41472) (l01224 L) (l01723 L) (l01225 L)


theorem branch00980 {P : Nat → Prop} (L : Laws P) : AtRow P 4350 13824 :=
  splitThree (r:=4350) (h:=13824) (branch00977 L) (branch00978 L) (branch00979 L)


theorem branch00981 {P : Nat → Prop} (L : Laws P) : AtRow P 11262 41472 :=
  splitThree (r:=11262) (h:=41472) (l01721 L) (l01223 L) (l01722 L)


theorem branch00982 {P : Nat → Prop} (L : Laws P) : AtRow P 25086 41472 :=
  splitThree (r:=25086) (h:=41472) (l01725 L) (l01726 L) (l01727 L)


theorem branch00983 {P : Nat → Prop} (L : Laws P) : AtRow P 38910 41472 :=
  splitThree (r:=38910) (h:=41472) (l01731 L) (l01732 L) (l01733 L)


theorem branch00984 {P : Nat → Prop} (L : Laws P) : AtRow P 11262 13824 :=
  splitThree (r:=11262) (h:=13824) (branch00981 L) (branch00982 L) (branch00983 L)


theorem branch00985 {P : Nat → Prop} (L : Laws P) : AtRow P 4350 6912 :=
  splitTwo (r:=4350) (h:=6912) (branch00980 L) (branch00984 L)


theorem branch00986 {P : Nat → Prop} (L : Laws P) : AtRow P 894 3456 :=
  splitTwo (r:=894) (h:=3456) (branch00976 L) (branch00985 L)


theorem branch00987 {P : Nat → Prop} (L : Laws P) : AtRow P 2046 41472 :=
  splitThree (r:=2046) (h:=41472) (l01768 L) (l01769 L) (l01234 L)


theorem branch00988 {P : Nat → Prop} (L : Laws P) : AtRow P 22782 41472 :=
  splitThree (r:=22782) (h:=41472) (l01770 L) (l01771 L) (l01772 L)


theorem branch00989 {P : Nat → Prop} (L : Laws P) : AtRow P 2046 20736 :=
  splitTwo (r:=2046) (h:=20736) (branch00987 L) (branch00988 L)


theorem branch00990 {P : Nat → Prop} (L : Laws P) : AtRow P 2046 10368 :=
  splitTwo (r:=2046) (h:=10368) (branch00989 L) (l00340 L)


theorem branch00991 {P : Nat → Prop} (L : Laws P) : AtRow P 257790 1492992 :=
  splitThree (r:=257790) (h:=1492992) (l11548 L) (l11549 L) (l11550 L)


theorem branch00992 {P : Nat → Prop} (L : Laws P) : AtRow P 257790 746496 :=
  splitTwo (r:=257790) (h:=746496) (branch00991 L) (l11115 L)


theorem branch00993 {P : Nat → Prop} (L : Laws P) : AtRow P 8958 248832 :=
  splitThree (r:=8958) (h:=248832) (l09987 L) (branch00992 L) (l10850 L)


theorem branch00994 {P : Nat → Prop} (L : Laws P) : AtRow P 8958 124416 :=
  splitTwo (r:=8958) (h:=124416) (branch00993 L) (l09301 L)


theorem branch00995 {P : Nat → Prop} (L : Laws P) : AtRow P 8958 41472 :=
  splitThree (r:=8958) (h:=41472) (branch00994 L) (l01235 L) (l01773 L)


theorem branch00996 {P : Nat → Prop} (L : Laws P) : AtRow P 29694 41472 :=
  splitThree (r:=29694) (h:=41472) (l01774 L) (l06516 L) (l01236 L)


theorem branch00997 {P : Nat → Prop} (L : Laws P) : AtRow P 8958 20736 :=
  splitTwo (r:=8958) (h:=20736) (branch00995 L) (branch00996 L)


theorem branch00998 {P : Nat → Prop} (L : Laws P) : AtRow P 8958 10368 :=
  splitTwo (r:=8958) (h:=10368) (branch00997 L) (l00341 L)


theorem branch00999 {P : Nat → Prop} (L : Laws P) : AtRow P 2046 3456 :=
  splitThree (r:=2046) (h:=3456) (branch00990 L) (l00200 L) (branch00998 L)


theorem branch01000 {P : Nat → Prop} (L : Laws P) : AtRow P 3198 6912 :=
  splitThree (r:=3198) (h:=6912) (l00342 L) (l00344 L) (l00343 L)


theorem branch01001 {P : Nat → Prop} (L : Laws P) : AtRow P 6654 41472 :=
  splitThree (r:=6654) (h:=41472) (l01797 L) (l01798 L) (l01237 L)


theorem branch01002 {P : Nat → Prop} (L : Laws P) : AtRow P 20478 41472 :=
  splitThree (r:=20478) (h:=41472) (l06525 L) (l01801 L) (l06526 L)


theorem branch01003 {P : Nat → Prop} (L : Laws P) : AtRow P 75774 248832 :=
  splitThree (r:=75774) (h:=248832) (l09991 L) (l09992 L) (l09993 L)


theorem branch01004 {P : Nat → Prop} (L : Laws P) : AtRow P 75774 124416 :=
  splitTwo (r:=75774) (h:=124416) (branch01003 L) (l09303 L)


theorem branch01005 {P : Nat → Prop} (L : Laws P) : AtRow P 739326 1492992 :=
  splitThree (r:=739326) (h:=1492992) (l11551 L) (l11850 L) (l11552 L)


theorem branch01006 {P : Nat → Prop} (L : Laws P) : AtRow P 739326 746496 :=
  splitTwo (r:=739326) (h:=746496) (branch01005 L) (l11116 L)


theorem branch01007 {P : Nat → Prop} (L : Laws P) : AtRow P 241662 248832 :=
  splitThree (r:=241662) (h:=248832) (l09994 L) (l09995 L) (branch01006 L)


theorem branch01008 {P : Nat → Prop} (L : Laws P) : AtRow P 117246 124416 :=
  splitTwo (r:=117246) (h:=124416) (l09304 L) (branch01007 L)


theorem branch01009 {P : Nat → Prop} (L : Laws P) : AtRow P 34302 41472 :=
  splitThree (r:=34302) (h:=41472) (l06524 L) (branch01004 L) (branch01008 L)


theorem branch01010 {P : Nat → Prop} (L : Laws P) : AtRow P 6654 13824 :=
  splitThree (r:=6654) (h:=13824) (branch01001 L) (branch01002 L) (branch01009 L)


theorem branch01011 {P : Nat → Prop} (L : Laws P) : AtRow P 137982 248832 :=
  splitThree (r:=137982) (h:=248832) (l09988 L) (l09989 L) (l09990 L)


theorem branch01012 {P : Nat → Prop} (L : Laws P) : AtRow P 13566 124416 :=
  splitTwo (r:=13566) (h:=124416) (l09302 L) (branch01011 L)


theorem branch01013 {P : Nat → Prop} (L : Laws P) : AtRow P 13566 41472 :=
  splitThree (r:=13566) (h:=41472) (branch01012 L) (l01796 L) (l06523 L)


theorem branch01014 {P : Nat → Prop} (L : Laws P) : AtRow P 27390 41472 :=
  splitThree (r:=27390) (h:=41472) (l01238 L) (l01799 L) (l01800 L)


theorem branch01015 {P : Nat → Prop} (L : Laws P) : AtRow P 165630 248832 :=
  splitThree (r:=165630) (h:=248832) (l09996 L) (l09997 L) (l09998 L)


theorem branch01016 {P : Nat → Prop} (L : Laws P) : AtRow P 41214 124416 :=
  splitTwo (r:=41214) (h:=124416) (l09305 L) (branch01015 L)


theorem branch01017 {P : Nat → Prop} (L : Laws P) : AtRow P 82686 248832 :=
  splitThree (r:=82686) (h:=248832) (l10851 L) (l09999 L) (l10000 L)


theorem branch01018 {P : Nat → Prop} (L : Laws P) : AtRow P 82686 124416 :=
  splitTwo (r:=82686) (h:=124416) (branch01017 L) (l09306 L)


theorem branch01019 {P : Nat → Prop} (L : Laws P) : AtRow P 41214 41472 :=
  splitThree (r:=41214) (h:=41472) (branch01016 L) (branch01018 L) (l01802 L)


theorem branch01020 {P : Nat → Prop} (L : Laws P) : AtRow P 13566 13824 :=
  splitThree (r:=13566) (h:=13824) (branch01013 L) (branch01014 L) (branch01019 L)


theorem branch01021 {P : Nat → Prop} (L : Laws P) : AtRow P 6654 6912 :=
  splitTwo (r:=6654) (h:=6912) (branch01010 L) (branch01020 L)


theorem branch01022 {P : Nat → Prop} (L : Laws P) : AtRow P 3198 3456 :=
  splitTwo (r:=3198) (h:=3456) (branch01000 L) (branch01021 L)


theorem branch01023 {P : Nat → Prop} (L : Laws P) : AtRow P 894 1152 :=
  splitThree (r:=894) (h:=1152) (branch00986 L) (branch00999 L) (branch01022 L)


theorem branch01024 {P : Nat → Prop} (L : Laws P) : AtRow P 126 384 :=
  splitThree (r:=126) (h:=384) (branch00966 L) (branch00975 L) (branch01023 L)


theorem branch01025 {P : Nat → Prop} (L : Laws P) : AtRow P 3774 41472 :=
  splitThree (r:=3774) (h:=41472) (l01230 L) (l01757 L) (l06515 L)


theorem branch01026 {P : Nat → Prop} (L : Laws P) : AtRow P 3774 20736 :=
  splitTwo (r:=3774) (h:=20736) (branch01025 L) (l00732 L)


theorem branch01027 {P : Nat → Prop} (L : Laws P) : AtRow P 180030 8957952 :=
  splitThree (r:=180030) (h:=8957952) (l11968 L) (l11969 L) (l11970 L)


theorem branch01028 {P : Nat → Prop} (L : Laws P) : AtRow P 180030 4478976 :=
  splitTwo (r:=180030) (h:=4478976) (branch01027 L) (l11891 L)


theorem branch01029 {P : Nat → Prop} (L : Laws P) : AtRow P 180030 1492992 :=
  splitThree (r:=180030) (h:=1492992) (branch01028 L) (l11541 L) (l11542 L)


theorem branch01030 {P : Nat → Prop} (L : Laws P) : AtRow P 180030 746496 :=
  splitTwo (r:=180030) (h:=746496) (branch01029 L) (l11108 L)


theorem branch01031 {P : Nat → Prop} (L : Laws P) : AtRow P 180030 248832 :=
  splitThree (r:=180030) (h:=248832) (branch01030 L) (l09983 L) (l09984 L)


theorem branch01032 {P : Nat → Prop} (L : Laws P) : AtRow P 55614 124416 :=
  splitTwo (r:=55614) (h:=124416) (l09300 L) (branch01031 L)


theorem branch01033 {P : Nat → Prop} (L : Laws P) : AtRow P 14142 41472 :=
  splitThree (r:=14142) (h:=41472) (l01758 L) (branch01032 L) (l01231 L)


theorem branch01034 {P : Nat → Prop} (L : Laws P) : AtRow P 864318 1492992 :=
  splitThree (r:=864318) (h:=1492992) (l11543 L) (l11544 L) (l11545 L)


theorem branch01035 {P : Nat → Prop} (L : Laws P) : AtRow P 117822 746496 :=
  splitTwo (r:=117822) (h:=746496) (l11109 L) (branch01034 L)


theorem branch01036 {P : Nat → Prop} (L : Laws P) : AtRow P 24254526 53747712 :=
  splitTwo (r:=24254526) (h:=53747712) (l12109 L) (l12110 L)


theorem branch01037 {P : Nat → Prop} (L : Laws P) : AtRow P 24254526 26873856 :=
  splitTwo (r:=24254526) (h:=26873856) (branch01036 L) (l12073 L)


theorem branch01038 {P : Nat → Prop} (L : Laws P) : AtRow P 6338622 8957952 :=
  splitThree (r:=6338622) (h:=8957952) (l11971 L) (l11972 L) (branch01037 L)


theorem branch01039 {P : Nat → Prop} (L : Laws P) : AtRow P 1859646 4478976 :=
  splitTwo (r:=1859646) (h:=4478976) (l11892 L) (branch01038 L)


theorem branch01040 {P : Nat → Prop} (L : Laws P) : AtRow P 366654 1492992 :=
  splitThree (r:=366654) (h:=1492992) (l11546 L) (branch01039 L) (l11547 L)


theorem branch01041 {P : Nat → Prop} (L : Laws P) : AtRow P 366654 746496 :=
  splitTwo (r:=366654) (h:=746496) (branch01040 L) (l11110 L)


theorem branch01042 {P : Nat → Prop} (L : Laws P) : AtRow P 117822 248832 :=
  splitThree (r:=117822) (h:=248832) (branch01035 L) (branch01041 L) (l09985 L)


theorem branch01043 {P : Nat → Prop} (L : Laws P) : AtRow P 491070 746496 :=
  splitTwo (r:=491070) (h:=746496) (l11111 L) (l11112 L)


theorem branch01044 {P : Nat → Prop} (L : Laws P) : AtRow P 739902 746496 :=
  splitTwo (r:=739902) (h:=746496) (l11113 L) (l11114 L)


theorem branch01045 {P : Nat → Prop} (L : Laws P) : AtRow P 242238 248832 :=
  splitThree (r:=242238) (h:=248832) (l09986 L) (branch01043 L) (branch01044 L)


theorem branch01046 {P : Nat → Prop} (L : Laws P) : AtRow P 117822 124416 :=
  splitTwo (r:=117822) (h:=124416) (branch01042 L) (branch01045 L)


theorem branch01047 {P : Nat → Prop} (L : Laws P) : AtRow P 34878 41472 :=
  splitThree (r:=34878) (h:=41472) (l01232 L) (l01759 L) (branch01046 L)


theorem branch01048 {P : Nat → Prop} (L : Laws P) : AtRow P 14142 20736 :=
  splitTwo (r:=14142) (h:=20736) (branch01033 L) (branch01047 L)


theorem branch01049 {P : Nat → Prop} (L : Laws P) : AtRow P 3774 10368 :=
  splitTwo (r:=3774) (h:=10368) (branch01026 L) (branch01048 L)


theorem branch01050 {P : Nat → Prop} (L : Laws P) : AtRow P 7230 41472 :=
  splitThree (r:=7230) (h:=41472) (l01760 L) (l01761 L) (l01762 L)


theorem branch01051 {P : Nat → Prop} (L : Laws P) : AtRow P 27966 41472 :=
  splitThree (r:=27966) (h:=41472) (l01763 L) (l01764 L) (l01765 L)


theorem branch01052 {P : Nat → Prop} (L : Laws P) : AtRow P 7230 20736 :=
  splitTwo (r:=7230) (h:=20736) (branch01050 L) (branch01051 L)


theorem branch01053 {P : Nat → Prop} (L : Laws P) : AtRow P 17598 41472 :=
  splitThree (r:=17598) (h:=41472) (l01233 L) (l01766 L) (l01767 L)


theorem branch01054 {P : Nat → Prop} (L : Laws P) : AtRow P 17598 20736 :=
  splitTwo (r:=17598) (h:=20736) (branch01053 L) (l00733 L)


theorem branch01055 {P : Nat → Prop} (L : Laws P) : AtRow P 7230 10368 :=
  splitTwo (r:=7230) (h:=10368) (branch01052 L) (branch01054 L)


theorem branch01056 {P : Nat → Prop} (L : Laws P) : AtRow P 318 3456 :=
  splitThree (r:=318) (h:=3456) (l00199 L) (branch01049 L) (branch01055 L)


theorem branch01057 {P : Nat → Prop} (L : Laws P) : AtRow P 1470 13824 :=
  splitThree (r:=1470) (h:=13824) (l00734 L) (l00735 L) (l00736 L)


theorem branch01058 {P : Nat → Prop} (L : Laws P) : AtRow P 8382 41472 :=
  splitThree (r:=8382) (h:=41472) (l06521 L) (l01789 L) (l06522 L)


theorem branch01059 {P : Nat → Prop} (L : Laws P) : AtRow P 22206 41472 :=
  splitThree (r:=22206) (h:=41472) (l01775 L) (l01776 L) (l06517 L)


theorem branch01060 {P : Nat → Prop} (L : Laws P) : AtRow P 36030 41472 :=
  splitThree (r:=36030) (h:=41472) (l06518 L) (l06519 L) (l06520 L)


theorem branch01061 {P : Nat → Prop} (L : Laws P) : AtRow P 8382 13824 :=
  splitThree (r:=8382) (h:=13824) (branch01058 L) (branch01059 L) (branch01060 L)


theorem branch01062 {P : Nat → Prop} (L : Laws P) : AtRow P 1470 6912 :=
  splitTwo (r:=1470) (h:=6912) (branch01057 L) (branch01061 L)


theorem branch01063 {P : Nat → Prop} (L : Laws P) : AtRow P 4926 41472 :=
  splitThree (r:=4926) (h:=41472) (l01783 L) (l01784 L) (l01785 L)


theorem branch01064 {P : Nat → Prop} (L : Laws P) : AtRow P 18750 41472 :=
  splitThree (r:=18750) (h:=41472) (l01790 L) (l01791 L) (l01792 L)


theorem branch01065 {P : Nat → Prop} (L : Laws P) : AtRow P 32574 41472 :=
  splitThree (r:=32574) (h:=41472) (l01780 L) (l01781 L) (l01782 L)


theorem branch01066 {P : Nat → Prop} (L : Laws P) : AtRow P 4926 13824 :=
  splitThree (r:=4926) (h:=13824) (branch01063 L) (branch01064 L) (branch01065 L)


theorem branch01067 {P : Nat → Prop} (L : Laws P) : AtRow P 11838 41472 :=
  splitThree (r:=11838) (h:=41472) (l01777 L) (l01778 L) (l01779 L)


theorem branch01068 {P : Nat → Prop} (L : Laws P) : AtRow P 25662 41472 :=
  splitThree (r:=25662) (h:=41472) (l01786 L) (l01787 L) (l01788 L)


theorem branch01069 {P : Nat → Prop} (L : Laws P) : AtRow P 39486 41472 :=
  splitThree (r:=39486) (h:=41472) (l01793 L) (l01794 L) (l01795 L)


theorem branch01070 {P : Nat → Prop} (L : Laws P) : AtRow P 11838 13824 :=
  splitThree (r:=11838) (h:=13824) (branch01067 L) (branch01068 L) (branch01069 L)


theorem branch01071 {P : Nat → Prop} (L : Laws P) : AtRow P 4926 6912 :=
  splitTwo (r:=4926) (h:=6912) (branch01066 L) (branch01070 L)


theorem branch01072 {P : Nat → Prop} (L : Laws P) : AtRow P 1470 3456 :=
  splitTwo (r:=1470) (h:=3456) (branch01062 L) (branch01071 L)


theorem branch01073 {P : Nat → Prop} (L : Laws P) : AtRow P 2622 41472 :=
  splitThree (r:=2622) (h:=41472) (l01734 L) (l01735 L) (l01736 L)


theorem branch01074 {P : Nat → Prop} (L : Laws P) : AtRow P 16446 41472 :=
  splitThree (r:=16446) (h:=41472) (l01744 L) (l01745 L) (l01228 L)


theorem branch01075 {P : Nat → Prop} (L : Laws P) : AtRow P 30270 41472 :=
  splitThree (r:=30270) (h:=41472) (l01751 L) (l01752 L) (l01753 L)


theorem branch01076 {P : Nat → Prop} (L : Laws P) : AtRow P 2622 13824 :=
  splitThree (r:=2622) (h:=13824) (branch01073 L) (branch01074 L) (branch01075 L)


theorem branch01077 {P : Nat → Prop} (L : Laws P) : AtRow P 9534 41472 :=
  splitThree (r:=9534) (h:=41472) (l01748 L) (l01749 L) (l01750 L)


theorem branch01078 {P : Nat → Prop} (L : Laws P) : AtRow P 23358 41472 :=
  splitThree (r:=23358) (h:=41472) (l01737 L) (l01738 L) (l01739 L)


theorem branch01079 {P : Nat → Prop} (L : Laws P) : AtRow P 37182 41472 :=
  splitThree (r:=37182) (h:=41472) (l01229 L) (l01746 L) (l01747 L)


theorem branch01080 {P : Nat → Prop} (L : Laws P) : AtRow P 9534 13824 :=
  splitThree (r:=9534) (h:=13824) (branch01077 L) (branch01078 L) (branch01079 L)


theorem branch01081 {P : Nat → Prop} (L : Laws P) : AtRow P 2622 6912 :=
  splitTwo (r:=2622) (h:=6912) (branch01076 L) (branch01080 L)


theorem branch01082 {P : Nat → Prop} (L : Laws P) : AtRow P 6078 13824 :=
  splitThree (r:=6078) (h:=13824) (l00730 L) (l00731 L) (l00729 L)


theorem branch01083 {P : Nat → Prop} (L : Laws P) : AtRow P 12990 41472 :=
  splitThree (r:=12990) (h:=41472) (l01740 L) (l01741 L) (l01742 L)


theorem branch01084 {P : Nat → Prop} (L : Laws P) : AtRow P 26814 41472 :=
  splitThree (r:=26814) (h:=41472) (l01743 L) (l01226 L) (l01227 L)


theorem branch01085 {P : Nat → Prop} (L : Laws P) : AtRow P 40638 41472 :=
  splitThree (r:=40638) (h:=41472) (l01754 L) (l01755 L) (l01756 L)


theorem branch01086 {P : Nat → Prop} (L : Laws P) : AtRow P 12990 13824 :=
  splitThree (r:=12990) (h:=13824) (branch01083 L) (branch01084 L) (branch01085 L)


theorem branch01087 {P : Nat → Prop} (L : Laws P) : AtRow P 6078 6912 :=
  splitTwo (r:=6078) (h:=6912) (branch01082 L) (branch01086 L)


theorem branch01088 {P : Nat → Prop} (L : Laws P) : AtRow P 2622 3456 :=
  splitTwo (r:=2622) (h:=3456) (branch01081 L) (branch01087 L)


theorem branch01089 {P : Nat → Prop} (L : Laws P) : AtRow P 318 1152 :=
  splitThree (r:=318) (h:=1152) (branch01056 L) (branch01072 L) (branch01088 L)


theorem branch01090 {P : Nat → Prop} (L : Laws P) : AtRow P 702 41472 :=
  splitThree (r:=702) (h:=41472) (l02148 L) (l02149 L) (l01306 L)


theorem branch01091 {P : Nat → Prop} (L : Laws P) : AtRow P 14526 41472 :=
  splitThree (r:=14526) (h:=41472) (l06792 L) (l02160 L) (l06793 L)


theorem branch01092 {P : Nat → Prop} (L : Laws P) : AtRow P 28350 41472 :=
  splitThree (r:=28350) (h:=41472) (l06794 L) (l01309 L) (l06795 L)


theorem branch01093 {P : Nat → Prop} (L : Laws P) : AtRow P 702 13824 :=
  splitThree (r:=702) (h:=13824) (branch01090 L) (branch01091 L) (branch01092 L)


theorem branch01094 {P : Nat → Prop} (L : Laws P) : AtRow P 5310 41472 :=
  splitThree (r:=5310) (h:=41472) (l02128 L) (l06763 L) (l06764 L)


theorem branch01095 {P : Nat → Prop} (L : Laws P) : AtRow P 19134 41472 :=
  splitThree (r:=19134) (h:=41472) (l06769 L) (l06770 L) (l01302 L)


theorem branch01096 {P : Nat → Prop} (L : Laws P) : AtRow P 32958 41472 :=
  splitThree (r:=32958) (h:=41472) (l06760 L) (l06761 L) (l06762 L)


theorem branch01097 {P : Nat → Prop} (L : Laws P) : AtRow P 5310 13824 :=
  splitThree (r:=5310) (h:=13824) (branch01094 L) (branch01095 L) (branch01096 L)


theorem branch01098 {P : Nat → Prop} (L : Laws P) : AtRow P 9918 41472 :=
  splitThree (r:=9918) (h:=41472) (l06791 L) (l01305 L) (l02142 L)


theorem branch01099 {P : Nat → Prop} (L : Laws P) : AtRow P 23742 41472 :=
  splitThree (r:=23742) (h:=41472) (l06780 L) (l02139 L) (l06781 L)


theorem branch01100 {P : Nat → Prop} (L : Laws P) : AtRow P 37566 41472 :=
  splitThree (r:=37566) (h:=41472) (l06788 L) (l06789 L) (l06790 L)


theorem branch01101 {P : Nat → Prop} (L : Laws P) : AtRow P 9918 13824 :=
  splitThree (r:=9918) (h:=13824) (branch01098 L) (branch01099 L) (branch01100 L)


theorem branch01102 {P : Nat → Prop} (L : Laws P) : AtRow P 702 4608 :=
  splitThree (r:=702) (h:=4608) (branch01093 L) (branch01097 L) (branch01101 L)


theorem branch01103 {P : Nat → Prop} (L : Laws P) : AtRow P 3006 13824 :=
  splitThree (r:=3006) (h:=13824) (l00792 L) (l00793 L) (l00794 L)


theorem branch01104 {P : Nat → Prop} (L : Laws P) : AtRow P 7614 13824 :=
  splitThree (r:=7614) (h:=13824) (l00797 L) (l00795 L) (l00796 L)


theorem branch01105 {P : Nat → Prop} (L : Laws P) : AtRow P 12222 13824 :=
  splitThree (r:=12222) (h:=13824) (l00789 L) (l00790 L) (l00791 L)


theorem branch01106 {P : Nat → Prop} (L : Laws P) : AtRow P 3006 4608 :=
  splitThree (r:=3006) (h:=4608) (branch01103 L) (branch01104 L) (branch01105 L)


theorem branch01107 {P : Nat → Prop} (L : Laws P) : AtRow P 702 2304 :=
  splitTwo (r:=702) (h:=2304) (branch01102 L) (branch01106 L)


theorem branch01108 {P : Nat → Prop} (L : Laws P) : AtRow P 1854 41472 :=
  splitThree (r:=1854) (h:=41472) (l06754 L) (l06755 L) (l06756 L)


theorem branch01109 {P : Nat → Prop} (L : Laws P) : AtRow P 15678 41472 :=
  splitThree (r:=15678) (h:=41472) (l06765 L) (l02129 L) (l02130 L)


theorem branch01110 {P : Nat → Prop} (L : Laws P) : AtRow P 29502 41472 :=
  splitThree (r:=29502) (h:=41472) (l02133 L) (l01301 L) (l02134 L)


theorem branch01111 {P : Nat → Prop} (L : Laws P) : AtRow P 1854 13824 :=
  splitThree (r:=1854) (h:=13824) (branch01108 L) (branch01109 L) (branch01110 L)


theorem branch01112 {P : Nat → Prop} (L : Laws P) : AtRow P 6462 41472 :=
  splitThree (r:=6462) (h:=41472) (l06782 L) (l06783 L) (l06784 L)


theorem branch01113 {P : Nat → Prop} (L : Laws P) : AtRow P 103230 248832 :=
  splitThree (r:=103230) (h:=248832) (l10127 L) (l10128 L) (l10900 L)


theorem branch01114 {P : Nat → Prop} (L : Laws P) : AtRow P 103230 124416 :=
  splitTwo (r:=103230) (h:=124416) (branch01113 L) (l09380 L)


theorem branch01115 {P : Nat → Prop} (L : Laws P) : AtRow P 20286 41472 :=
  splitThree (r:=20286) (h:=41472) (l02143 L) (l02144 L) (branch01114 L)


theorem branch01116 {P : Nat → Prop} (L : Laws P) : AtRow P 158526 248832 :=
  splitThree (r:=158526) (h:=248832) (l10897 L) (l10124 L) (l10898 L)


theorem branch01117 {P : Nat → Prop} (L : Laws P) : AtRow P 34110 124416 :=
  splitTwo (r:=34110) (h:=124416) (l09378 L) (branch01116 L)


theorem branch01118 {P : Nat → Prop} (L : Laws P) : AtRow P 75582 248832 :=
  splitThree (r:=75582) (h:=248832) (l10125 L) (l10126 L) (l10899 L)


theorem branch01119 {P : Nat → Prop} (L : Laws P) : AtRow P 75582 124416 :=
  splitTwo (r:=75582) (h:=124416) (branch01118 L) (l09379 L)


theorem branch01120 {P : Nat → Prop} (L : Laws P) : AtRow P 34110 41472 :=
  splitThree (r:=34110) (h:=41472) (branch01117 L) (branch01119 L) (l02141 L)


theorem branch01121 {P : Nat → Prop} (L : Laws P) : AtRow P 6462 13824 :=
  splitThree (r:=6462) (h:=13824) (branch01112 L) (branch01115 L) (branch01120 L)


theorem branch01122 {P : Nat → Prop} (L : Laws P) : AtRow P 11070 41472 :=
  splitThree (r:=11070) (h:=41472) (l02150 L) (l01307 L) (l02151 L)


theorem branch01123 {P : Nat → Prop} (L : Laws P) : AtRow P 24894 41472 :=
  splitThree (r:=24894) (h:=41472) (l02157 L) (l02158 L) (l02159 L)


theorem branch01124 {P : Nat → Prop} (L : Laws P) : AtRow P 38718 41472 :=
  splitThree (r:=38718) (h:=41472) (l01311 L) (l02163 L) (l02164 L)


theorem branch01125 {P : Nat → Prop} (L : Laws P) : AtRow P 11070 13824 :=
  splitThree (r:=11070) (h:=13824) (branch01122 L) (branch01123 L) (branch01124 L)


theorem branch01126 {P : Nat → Prop} (L : Laws P) : AtRow P 1854 4608 :=
  splitThree (r:=1854) (h:=4608) (branch01111 L) (branch01121 L) (branch01125 L)


theorem branch01127 {P : Nat → Prop} (L : Laws P) : AtRow P 4158 41472 :=
  splitThree (r:=4158) (h:=41472) (l02154 L) (l02155 L) (l02156 L)


theorem branch01128 {P : Nat → Prop} (L : Laws P) : AtRow P 17982 41472 :=
  splitThree (r:=17982) (h:=41472) (l02161 L) (l02162 L) (l01310 L)


theorem branch01129 {P : Nat → Prop} (L : Laws P) : AtRow P 31806 41472 :=
  splitThree (r:=31806) (h:=41472) (l02152 L) (l02153 L) (l01308 L)


theorem branch01130 {P : Nat → Prop} (L : Laws P) : AtRow P 4158 13824 :=
  splitThree (r:=4158) (h:=13824) (branch01127 L) (branch01128 L) (branch01129 L)


theorem branch01131 {P : Nat → Prop} (L : Laws P) : AtRow P 8766 41472 :=
  splitThree (r:=8766) (h:=41472) (l01300 L) (l06767 L) (l06768 L)


theorem branch01132 {P : Nat → Prop} (L : Laws P) : AtRow P 22590 41472 :=
  splitThree (r:=22590) (h:=41472) (l06757 L) (l06758 L) (l06759 L)


theorem branch01133 {P : Nat → Prop} (L : Laws P) : AtRow P 36414 41472 :=
  splitThree (r:=36414) (h:=41472) (l02131 L) (l06766 L) (l02132 L)


theorem branch01134 {P : Nat → Prop} (L : Laws P) : AtRow P 8766 13824 :=
  splitThree (r:=8766) (h:=13824) (branch01131 L) (branch01132 L) (branch01133 L)


theorem branch01135 {P : Nat → Prop} (L : Laws P) : AtRow P 13374 248832 :=
  splitThree (r:=13374) (h:=248832) (l10891 L) (l10118 L) (l10119 L)


theorem branch01136 {P : Nat → Prop} (L : Laws P) : AtRow P 137790 248832 :=
  splitThree (r:=137790) (h:=248832) (l10120 L) (l10892 L) (l10121 L)


theorem branch01137 {P : Nat → Prop} (L : Laws P) : AtRow P 13374 124416 :=
  splitTwo (r:=13374) (h:=124416) (branch01135 L) (branch01136 L)


theorem branch01138 {P : Nat → Prop} (L : Laws P) : AtRow P 96318 248832 :=
  splitThree (r:=96318) (h:=248832) (l10893 L) (l10894 L) (l10122 L)


theorem branch01139 {P : Nat → Prop} (L : Laws P) : AtRow P 220734 248832 :=
  splitThree (r:=220734) (h:=248832) (l10123 L) (l10895 L) (l10896 L)


theorem branch01140 {P : Nat → Prop} (L : Laws P) : AtRow P 96318 124416 :=
  splitTwo (r:=96318) (h:=124416) (branch01138 L) (branch01139 L)


theorem branch01141 {P : Nat → Prop} (L : Laws P) : AtRow P 13374 41472 :=
  splitThree (r:=13374) (h:=41472) (branch01137 L) (l02140 L) (branch01140 L)


theorem branch01142 {P : Nat → Prop} (L : Laws P) : AtRow P 27198 41472 :=
  splitThree (r:=27198) (h:=41472) (l06785 L) (l06786 L) (l06787 L)


theorem branch01143 {P : Nat → Prop} (L : Laws P) : AtRow P 41022 41472 :=
  splitThree (r:=41022) (h:=41472) (l02145 L) (l02146 L) (l02147 L)


theorem branch01144 {P : Nat → Prop} (L : Laws P) : AtRow P 13374 13824 :=
  splitThree (r:=13374) (h:=13824) (branch01141 L) (branch01142 L) (branch01143 L)


theorem branch01145 {P : Nat → Prop} (L : Laws P) : AtRow P 4158 4608 :=
  splitThree (r:=4158) (h:=4608) (branch01130 L) (branch01134 L) (branch01144 L)


theorem branch01146 {P : Nat → Prop} (L : Laws P) : AtRow P 1854 2304 :=
  splitTwo (r:=1854) (h:=2304) (branch01126 L) (branch01145 L)


theorem branch01147 {P : Nat → Prop} (L : Laws P) : AtRow P 702 1152 :=
  splitTwo (r:=702) (h:=1152) (branch01107 L) (branch01146 L)


theorem branch01148 {P : Nat → Prop} (L : Laws P) : AtRow P 1086 41472 :=
  splitThree (r:=1086) (h:=41472) (l01689 L) (l06478 L) (l06479 L)


theorem branch01149 {P : Nat → Prop} (L : Laws P) : AtRow P 21822 41472 :=
  splitThree (r:=21822) (h:=41472) (l06480 L) (l01690 L) (l06481 L)


theorem branch01150 {P : Nat → Prop} (L : Laws P) : AtRow P 1086 20736 :=
  splitTwo (r:=1086) (h:=20736) (branch01148 L) (branch01149 L)


theorem branch01151 {P : Nat → Prop} (L : Laws P) : AtRow P 14910 41472 :=
  splitThree (r:=14910) (h:=41472) (l06486 L) (l06487 L) (l06488 L)


theorem branch01152 {P : Nat → Prop} (L : Laws P) : AtRow P 35646 41472 :=
  splitThree (r:=35646) (h:=41472) (l06489 L) (l06490 L) (l06491 L)


theorem branch01153 {P : Nat → Prop} (L : Laws P) : AtRow P 14910 20736 :=
  splitTwo (r:=14910) (h:=20736) (branch01151 L) (branch01152 L)


theorem branch01154 {P : Nat → Prop} (L : Laws P) : AtRow P 1086 6912 :=
  splitThree (r:=1086) (h:=6912) (branch01150 L) (l00318 L) (branch01153 L)


theorem branch01155 {P : Nat → Prop} (L : Laws P) : AtRow P 127806 248832 :=
  splitThree (r:=127806) (h:=248832) (l09973 L) (l09974 L) (l09975 L)


theorem branch01156 {P : Nat → Prop} (L : Laws P) : AtRow P 3390 124416 :=
  splitTwo (r:=3390) (h:=124416) (l09290 L) (branch01155 L)


theorem branch01157 {P : Nat → Prop} (L : Laws P) : AtRow P 210750 248832 :=
  splitThree (r:=210750) (h:=248832) (l09976 L) (l09977 L) (l09978 L)


theorem branch01158 {P : Nat → Prop} (L : Laws P) : AtRow P 86334 124416 :=
  splitTwo (r:=86334) (h:=124416) (l09291 L) (branch01157 L)


theorem branch01159 {P : Nat → Prop} (L : Laws P) : AtRow P 3390 41472 :=
  splitThree (r:=3390) (h:=41472) (branch01156 L) (l06503 L) (branch01158 L)


theorem branch01160 {P : Nat → Prop} (L : Laws P) : AtRow P 17214 124416 :=
  splitTwo (r:=17214) (h:=124416) (l09296 L) (l09297 L)


theorem branch01161 {P : Nat → Prop} (L : Laws P) : AtRow P 17214 41472 :=
  splitThree (r:=17214) (h:=41472) (branch01160 L) (l01714 L) (l06508 L)


theorem branch01162 {P : Nat → Prop} (L : Laws P) : AtRow P 155454 248832 :=
  splitThree (r:=155454) (h:=248832) (l09982 L) (l10848 L) (l10849 L)


theorem branch01163 {P : Nat → Prop} (L : Laws P) : AtRow P 31038 124416 :=
  splitTwo (r:=31038) (h:=124416) (l09299 L) (branch01162 L)


theorem branch01164 {P : Nat → Prop} (L : Laws P) : AtRow P 31038 41472 :=
  splitThree (r:=31038) (h:=41472) (branch01163 L) (l01718 L) (l01719 L)


theorem branch01165 {P : Nat → Prop} (L : Laws P) : AtRow P 3390 13824 :=
  splitThree (r:=3390) (h:=13824) (branch01159 L) (branch01161 L) (branch01164 L)


theorem branch01166 {P : Nat → Prop} (L : Laws P) : AtRow P 10302 41472 :=
  splitThree (r:=10302) (h:=41472) (l01716 L) (l01717 L) (l06510 L)


theorem branch01167 {P : Nat → Prop} (L : Laws P) : AtRow P 24126 124416 :=
  splitTwo (r:=24126) (h:=124416) (l09292 L) (l09293 L)


theorem branch01168 {P : Nat → Prop} (L : Laws P) : AtRow P 107070 124416 :=
  splitTwo (r:=107070) (h:=124416) (l09294 L) (l09295 L)


theorem branch01169 {P : Nat → Prop} (L : Laws P) : AtRow P 24126 41472 :=
  splitThree (r:=24126) (h:=41472) (branch01167 L) (l06504 L) (branch01168 L)


theorem branch01170 {P : Nat → Prop} (L : Laws P) : AtRow P 79422 248832 :=
  splitThree (r:=79422) (h:=248832) (l09979 L) (l09980 L) (l09981 L)


theorem branch01171 {P : Nat → Prop} (L : Laws P) : AtRow P 79422 124416 :=
  splitTwo (r:=79422) (h:=124416) (branch01170 L) (l09298 L)


theorem branch01172 {P : Nat → Prop} (L : Laws P) : AtRow P 37950 41472 :=
  splitThree (r:=37950) (h:=41472) (l06509 L) (branch01171 L) (l01715 L)


theorem branch01173 {P : Nat → Prop} (L : Laws P) : AtRow P 10302 13824 :=
  splitThree (r:=10302) (h:=13824) (branch01166 L) (branch01169 L) (branch01172 L)


theorem branch01174 {P : Nat → Prop} (L : Laws P) : AtRow P 3390 6912 :=
  splitTwo (r:=3390) (h:=6912) (branch01165 L) (branch01173 L)


theorem branch01175 {P : Nat → Prop} (L : Laws P) : AtRow P 5694 41472 :=
  splitThree (r:=5694) (h:=41472) (l01702 L) (l06495 L) (l01703 L)


theorem branch01176 {P : Nat → Prop} (L : Laws P) : AtRow P 19518 41472 :=
  splitThree (r:=19518) (h:=41472) (l01707 L) (l01708 L) (l06502 L)


theorem branch01177 {P : Nat → Prop} (L : Laws P) : AtRow P 33342 41472 :=
  splitThree (r:=33342) (h:=41472) (l01699 L) (l01700 L) (l01701 L)


theorem branch01178 {P : Nat → Prop} (L : Laws P) : AtRow P 5694 13824 :=
  splitThree (r:=5694) (h:=13824) (branch01175 L) (branch01176 L) (branch01177 L)


theorem branch01179 {P : Nat → Prop} (L : Laws P) : AtRow P 12606 41472 :=
  splitThree (r:=12606) (h:=41472) (l01696 L) (l01697 L) (l01698 L)


theorem branch01180 {P : Nat → Prop} (L : Laws P) : AtRow P 26430 41472 :=
  splitThree (r:=26430) (h:=41472) (l06496 L) (l01704 L) (l06497 L)


theorem branch01181 {P : Nat → Prop} (L : Laws P) : AtRow P 40254 41472 :=
  splitThree (r:=40254) (h:=41472) (l01709 L) (l01710 L) (l01711 L)


theorem branch01182 {P : Nat → Prop} (L : Laws P) : AtRow P 12606 13824 :=
  splitThree (r:=12606) (h:=13824) (branch01179 L) (branch01180 L) (branch01181 L)


theorem branch01183 {P : Nat → Prop} (L : Laws P) : AtRow P 5694 6912 :=
  splitTwo (r:=5694) (h:=6912) (branch01178 L) (branch01182 L)


theorem branch01184 {P : Nat → Prop} (L : Laws P) : AtRow P 1086 2304 :=
  splitThree (r:=1086) (h:=2304) (branch01154 L) (branch01174 L) (branch01183 L)


theorem branch01185 {P : Nat → Prop} (L : Laws P) : AtRow P 2238 41472 :=
  splitThree (r:=2238) (h:=41472) (l01693 L) (l01694 L) (l01695 L)


theorem branch01186 {P : Nat → Prop} (L : Laws P) : AtRow P 16062 41472 :=
  splitThree (r:=16062) (h:=41472) (l06498 L) (l06499 L) (l06500 L)


theorem branch01187 {P : Nat → Prop} (L : Laws P) : AtRow P 29886 41472 :=
  splitThree (r:=29886) (h:=41472) (l01705 L) (l06501 L) (l01706 L)


theorem branch01188 {P : Nat → Prop} (L : Laws P) : AtRow P 2238 13824 :=
  splitThree (r:=2238) (h:=13824) (branch01185 L) (branch01186 L) (branch01187 L)


theorem branch01189 {P : Nat → Prop} (L : Laws P) : AtRow P 6846 41472 :=
  splitThree (r:=6846) (h:=41472) (l06507 L) (l01222 L) (l01713 L)


theorem branch01190 {P : Nat → Prop} (L : Laws P) : AtRow P 20670 41472 :=
  splitThree (r:=20670) (h:=41472) (l06511 L) (l06512 L) (l01720 L)


theorem branch01191 {P : Nat → Prop} (L : Laws P) : AtRow P 34494 41472 :=
  splitThree (r:=34494) (h:=41472) (l06505 L) (l01712 L) (l06506 L)


theorem branch01192 {P : Nat → Prop} (L : Laws P) : AtRow P 6846 13824 :=
  splitThree (r:=6846) (h:=13824) (branch01189 L) (branch01190 L) (branch01191 L)


theorem branch01193 {P : Nat → Prop} (L : Laws P) : AtRow P 11454 41472 :=
  splitThree (r:=11454) (h:=41472) (l01691 L) (l06482 L) (l06483 L)


theorem branch01194 {P : Nat → Prop} (L : Laws P) : AtRow P 25278 41472 :=
  splitThree (r:=25278) (h:=41472) (l01692 L) (l06484 L) (l06485 L)


theorem branch01195 {P : Nat → Prop} (L : Laws P) : AtRow P 39102 41472 :=
  splitThree (r:=39102) (h:=41472) (l06492 L) (l06493 L) (l06494 L)


theorem branch01196 {P : Nat → Prop} (L : Laws P) : AtRow P 11454 13824 :=
  splitThree (r:=11454) (h:=13824) (branch01193 L) (branch01194 L) (branch01195 L)


theorem branch01197 {P : Nat → Prop} (L : Laws P) : AtRow P 2238 4608 :=
  splitThree (r:=2238) (h:=4608) (branch01188 L) (branch01192 L) (branch01196 L)


theorem branch01198 {P : Nat → Prop} (L : Laws P) : AtRow P 4542 13824 :=
  splitThree (r:=4542) (h:=13824) (l00721 L) (l00722 L) (l00720 L)


theorem branch01199 {P : Nat → Prop} (L : Laws P) : AtRow P 9150 13824 :=
  splitThree (r:=9150) (h:=13824) (l00725 L) (l00723 L) (l00724 L)


theorem branch01200 {P : Nat → Prop} (L : Laws P) : AtRow P 13758 13824 :=
  splitThree (r:=13758) (h:=13824) (l00726 L) (l00727 L) (l00728 L)


theorem branch01201 {P : Nat → Prop} (L : Laws P) : AtRow P 4542 4608 :=
  splitThree (r:=4542) (h:=4608) (branch01198 L) (branch01199 L) (branch01200 L)


theorem branch01202 {P : Nat → Prop} (L : Laws P) : AtRow P 2238 2304 :=
  splitTwo (r:=2238) (h:=2304) (branch01197 L) (branch01201 L)


theorem branch01203 {P : Nat → Prop} (L : Laws P) : AtRow P 1086 1152 :=
  splitTwo (r:=1086) (h:=1152) (branch01184 L) (branch01202 L)


theorem branch01204 {P : Nat → Prop} (L : Laws P) : AtRow P 318 384 :=
  splitThree (r:=318) (h:=384) (branch01089 L) (branch01147 L) (branch01203 L)


theorem branch01205 {P : Nat → Prop} (L : Laws P) : AtRow P 126 192 :=
  splitTwo (r:=126) (h:=192) (branch01024 L) (branch01204 L)


theorem branch01206 {P : Nat → Prop} (L : Laws P) : AtRow P 30 96 :=
  splitTwo (r:=30) (h:=96) (branch00911 L) (branch01205 L)


theorem branch01207 {P : Nat → Prop} (L : Laws P) : AtRow P 78 96 :=
  splitThree (r:=78) (h:=96) (l00018 L) (l00019 L) (l00020 L)


theorem branch01208 {P : Nat → Prop} (L : Laws P) : AtRow P 30 48 :=
  splitTwo (r:=30) (h:=48) (branch01206 L) (branch01207 L)


theorem branch01209 {P : Nat → Prop} (L : Laws P) : AtRow P 6 24 :=
  splitTwo (r:=6) (h:=24) (branch00907 L) (branch01208 L)


theorem branch01210 {P : Nat → Prop} (L : Laws P) : AtRow P 6 12 :=
  splitTwo (r:=6) (h:=12) (branch01209 L) (l00004 L)


theorem branch01211 {P : Nat → Prop} (L : Laws P) : AtRow P 24214 41472 :=
  splitThree (r:=24214) (h:=41472) (l06797 L) (l06798 L) (l02173 L)


theorem branch01212 {P : Nat → Prop} (L : Laws P) : AtRow P 3478 20736 :=
  splitTwo (r:=3478) (h:=20736) (l00798 L) (branch01211 L)


theorem branch01213 {P : Nat → Prop} (L : Laws P) : AtRow P 13846 41472 :=
  splitThree (r:=13846) (h:=41472) (l02174 L) (l02175 L) (l02176 L)


theorem branch01214 {P : Nat → Prop} (L : Laws P) : AtRow P 34582 41472 :=
  splitThree (r:=34582) (h:=41472) (l02177 L) (l02178 L) (l02179 L)


theorem branch01215 {P : Nat → Prop} (L : Laws P) : AtRow P 13846 20736 :=
  splitTwo (r:=13846) (h:=20736) (branch01213 L) (branch01214 L)


theorem branch01216 {P : Nat → Prop} (L : Laws P) : AtRow P 3478 10368 :=
  splitTwo (r:=3478) (h:=10368) (branch01212 L) (branch01215 L)


theorem branch01217 {P : Nat → Prop} (L : Laws P) : AtRow P 6934 41472 :=
  splitThree (r:=6934) (h:=41472) (l06799 L) (l06800 L) (l02180 L)


theorem branch01218 {P : Nat → Prop} (L : Laws P) : AtRow P 27670 41472 :=
  splitThree (r:=27670) (h:=41472) (l06801 L) (l06802 L) (l06803 L)


theorem branch01219 {P : Nat → Prop} (L : Laws P) : AtRow P 6934 20736 :=
  splitTwo (r:=6934) (h:=20736) (branch01217 L) (branch01218 L)


theorem branch01220 {P : Nat → Prop} (L : Laws P) : AtRow P 38038 41472 :=
  splitThree (r:=38038) (h:=41472) (l02181 L) (l06804 L) (l06805 L)


theorem branch01221 {P : Nat → Prop} (L : Laws P) : AtRow P 17302 20736 :=
  splitTwo (r:=17302) (h:=20736) (l00799 L) (branch01220 L)


theorem branch01222 {P : Nat → Prop} (L : Laws P) : AtRow P 6934 10368 :=
  splitTwo (r:=6934) (h:=10368) (branch01219 L) (branch01221 L)


theorem branch01223 {P : Nat → Prop} (L : Laws P) : AtRow P 22 3456 :=
  splitThree (r:=22) (h:=3456) (l00206 L) (branch01216 L) (branch01222 L)


theorem branch01224 {P : Nat → Prop} (L : Laws P) : AtRow P 1174 13824 :=
  splitThree (r:=1174) (h:=13824) (l00800 L) (l00802 L) (l00805 L)


theorem branch01225 {P : Nat → Prop} (L : Laws P) : AtRow P 8086 13824 :=
  splitThree (r:=8086) (h:=13824) (l00804 L) (l00801 L) (l00803 L)


theorem branch01226 {P : Nat → Prop} (L : Laws P) : AtRow P 1174 6912 :=
  splitTwo (r:=1174) (h:=6912) (branch01224 L) (branch01225 L)


theorem branch01227 {P : Nat → Prop} (L : Laws P) : AtRow P 4630 41472 :=
  splitThree (r:=4630) (h:=41472) (l06815 L) (l02187 L) (l06816 L)


theorem branch01228 {P : Nat → Prop} (L : Laws P) : AtRow P 18454 41472 :=
  splitThree (r:=18454) (h:=41472) (l02189 L) (l02190 L) (l02191 L)


theorem branch01229 {P : Nat → Prop} (L : Laws P) : AtRow P 32278 41472 :=
  splitThree (r:=32278) (h:=41472) (l02186 L) (l01315 L) (l06814 L)


theorem branch01230 {P : Nat → Prop} (L : Laws P) : AtRow P 4630 13824 :=
  splitThree (r:=4630) (h:=13824) (branch01227 L) (branch01228 L) (branch01229 L)


theorem branch01231 {P : Nat → Prop} (L : Laws P) : AtRow P 11542 41472 :=
  splitThree (r:=11542) (h:=41472) (l01314 L) (l06813 L) (l02185 L)


theorem branch01232 {P : Nat → Prop} (L : Laws P) : AtRow P 25366 41472 :=
  splitThree (r:=25366) (h:=41472) (l06817 L) (l06818 L) (l02188 L)


theorem branch01233 {P : Nat → Prop} (L : Laws P) : AtRow P 39190 41472 :=
  splitThree (r:=39190) (h:=41472) (l02192 L) (l02193 L) (l02194 L)


theorem branch01234 {P : Nat → Prop} (L : Laws P) : AtRow P 11542 13824 :=
  splitThree (r:=11542) (h:=13824) (branch01231 L) (branch01232 L) (branch01233 L)


theorem branch01235 {P : Nat → Prop} (L : Laws P) : AtRow P 4630 6912 :=
  splitTwo (r:=4630) (h:=6912) (branch01230 L) (branch01234 L)


theorem branch01236 {P : Nat → Prop} (L : Laws P) : AtRow P 1174 3456 :=
  splitTwo (r:=1174) (h:=3456) (branch01226 L) (branch01235 L)


theorem branch01237 {P : Nat → Prop} (L : Laws P) : AtRow P 2326 41472 :=
  splitThree (r:=2326) (h:=41472) (l02213 L) (l02214 L) (l02215 L)


theorem branch01238 {P : Nat → Prop} (L : Laws P) : AtRow P 16150 41472 :=
  splitThree (r:=16150) (h:=41472) (l02225 L) (l02226 L) (l02227 L)


theorem branch01239 {P : Nat → Prop} (L : Laws P) : AtRow P 29974 41472 :=
  splitThree (r:=29974) (h:=41472) (l02234 L) (l02235 L) (l02236 L)


theorem branch01240 {P : Nat → Prop} (L : Laws P) : AtRow P 2326 13824 :=
  splitThree (r:=2326) (h:=13824) (branch01237 L) (branch01238 L) (branch01239 L)


theorem branch01241 {P : Nat → Prop} (L : Laws P) : AtRow P 9238 41472 :=
  splitThree (r:=9238) (h:=41472) (l02231 L) (l02232 L) (l02233 L)


theorem branch01242 {P : Nat → Prop} (L : Laws P) : AtRow P 23062 41472 :=
  splitThree (r:=23062) (h:=41472) (l02216 L) (l02217 L) (l02218 L)


theorem branch01243 {P : Nat → Prop} (L : Laws P) : AtRow P 36886 41472 :=
  splitThree (r:=36886) (h:=41472) (l02228 L) (l02229 L) (l02230 L)


theorem branch01244 {P : Nat → Prop} (L : Laws P) : AtRow P 9238 13824 :=
  splitThree (r:=9238) (h:=13824) (branch01241 L) (branch01242 L) (branch01243 L)


theorem branch01245 {P : Nat → Prop} (L : Laws P) : AtRow P 2326 6912 :=
  splitTwo (r:=2326) (h:=6912) (branch01240 L) (branch01244 L)


theorem branch01246 {P : Nat → Prop} (L : Laws P) : AtRow P 5782 41472 :=
  splitThree (r:=5782) (h:=41472) (l02222 L) (l02223 L) (l02224 L)


theorem branch01247 {P : Nat → Prop} (L : Laws P) : AtRow P 19606 41472 :=
  splitThree (r:=19606) (h:=41472) (l02237 L) (l02238 L) (l02239 L)


theorem branch01248 {P : Nat → Prop} (L : Laws P) : AtRow P 33430 41472 :=
  splitThree (r:=33430) (h:=41472) (l02219 L) (l02220 L) (l02221 L)


theorem branch01249 {P : Nat → Prop} (L : Laws P) : AtRow P 5782 13824 :=
  splitThree (r:=5782) (h:=13824) (branch01246 L) (branch01247 L) (branch01248 L)


theorem branch01250 {P : Nat → Prop} (L : Laws P) : AtRow P 12694 13824 :=
  splitThree (r:=12694) (h:=13824) (l00806 L) (l00807 L) (l00808 L)


theorem branch01251 {P : Nat → Prop} (L : Laws P) : AtRow P 5782 6912 :=
  splitTwo (r:=5782) (h:=6912) (branch01249 L) (branch01250 L)


theorem branch01252 {P : Nat → Prop} (L : Laws P) : AtRow P 2326 3456 :=
  splitTwo (r:=2326) (h:=3456) (branch01245 L) (branch01251 L)


theorem branch01253 {P : Nat → Prop} (L : Laws P) : AtRow P 22 1152 :=
  splitThree (r:=22) (h:=1152) (branch01223 L) (branch01236 L) (branch01252 L)


theorem branch01254 {P : Nat → Prop} (L : Laws P) : AtRow P 598 6912 :=
  splitThree (r:=598) (h:=6912) (l00390 L) (l00392 L) (l00391 L)


theorem branch01255 {P : Nat → Prop} (L : Laws P) : AtRow P 4054 41472 :=
  splitThree (r:=4054) (h:=41472) (l02201 L) (l02202 L) (l02203 L)


theorem branch01256 {P : Nat → Prop} (L : Laws P) : AtRow P 17878 41472 :=
  splitThree (r:=17878) (h:=41472) (l02207 L) (l02208 L) (l02209 L)


theorem branch01257 {P : Nat → Prop} (L : Laws P) : AtRow P 31702 41472 :=
  splitThree (r:=31702) (h:=41472) (l02198 L) (l02199 L) (l02200 L)


theorem branch01258 {P : Nat → Prop} (L : Laws P) : AtRow P 4054 13824 :=
  splitThree (r:=4054) (h:=13824) (branch01255 L) (branch01256 L) (branch01257 L)


theorem branch01259 {P : Nat → Prop} (L : Laws P) : AtRow P 10966 41472 :=
  splitThree (r:=10966) (h:=41472) (l02195 L) (l02196 L) (l02197 L)


theorem branch01260 {P : Nat → Prop} (L : Laws P) : AtRow P 24790 41472 :=
  splitThree (r:=24790) (h:=41472) (l02204 L) (l02205 L) (l02206 L)


theorem branch01261 {P : Nat → Prop} (L : Laws P) : AtRow P 38614 41472 :=
  splitThree (r:=38614) (h:=41472) (l02210 L) (l02211 L) (l02212 L)


theorem branch01262 {P : Nat → Prop} (L : Laws P) : AtRow P 10966 13824 :=
  splitThree (r:=10966) (h:=13824) (branch01259 L) (branch01260 L) (branch01261 L)


theorem branch01263 {P : Nat → Prop} (L : Laws P) : AtRow P 4054 6912 :=
  splitTwo (r:=4054) (h:=6912) (branch01258 L) (branch01262 L)


theorem branch01264 {P : Nat → Prop} (L : Laws P) : AtRow P 598 3456 :=
  splitTwo (r:=598) (h:=3456) (branch01254 L) (branch01263 L)


theorem branch01265 {P : Nat → Prop} (L : Laws P) : AtRow P 1750 41472 :=
  splitThree (r:=1750) (h:=41472) (l06806 L) (l06807 L) (l06808 L)


theorem branch01266 {P : Nat → Prop} (L : Laws P) : AtRow P 22486 41472 :=
  splitThree (r:=22486) (h:=41472) (l02182 L) (l06809 L) (l06810 L)


theorem branch01267 {P : Nat → Prop} (L : Laws P) : AtRow P 1750 20736 :=
  splitTwo (r:=1750) (h:=20736) (branch01265 L) (branch01266 L)


theorem branch01268 {P : Nat → Prop} (L : Laws P) : AtRow P 1750 10368 :=
  splitTwo (r:=1750) (h:=10368) (branch01267 L) (l00388 L)


theorem branch01269 {P : Nat → Prop} (L : Laws P) : AtRow P 8662 41472 :=
  splitThree (r:=8662) (h:=41472) (l06811 L) (l06812 L) (l02183 L)


theorem branch01270 {P : Nat → Prop} (L : Laws P) : AtRow P 70870 124416 :=
  splitTwo (r:=70870) (h:=124416) (l09391 L) (l09392 L)


theorem branch01271 {P : Nat → Prop} (L : Laws P) : AtRow P 112342 124416 :=
  splitTwo (r:=112342) (h:=124416) (l09393 L) (l09394 L)


theorem branch01272 {P : Nat → Prop} (L : Laws P) : AtRow P 29398 41472 :=
  splitThree (r:=29398) (h:=41472) (l02184 L) (branch01270 L) (branch01271 L)


theorem branch01273 {P : Nat → Prop} (L : Laws P) : AtRow P 8662 20736 :=
  splitTwo (r:=8662) (h:=20736) (branch01269 L) (branch01272 L)


theorem branch01274 {P : Nat → Prop} (L : Laws P) : AtRow P 8662 10368 :=
  splitTwo (r:=8662) (h:=10368) (branch01273 L) (l00389 L)


theorem branch01275 {P : Nat → Prop} (L : Laws P) : AtRow P 1750 3456 :=
  splitThree (r:=1750) (h:=3456) (branch01268 L) (l00207 L) (branch01274 L)


theorem branch01276 {P : Nat → Prop} (L : Laws P) : AtRow P 598 1152 :=
  splitThree (r:=598) (h:=1152) (branch01264 L) (branch01275 L) (l00130 L)


theorem branch01277 {P : Nat → Prop} (L : Laws P) : AtRow P 22 576 :=
  splitTwo (r:=22) (h:=576) (branch01253 L) (branch01276 L)


theorem branch01278 {P : Nat → Prop} (L : Laws P) : AtRow P 310 576 :=
  splitThree (r:=310) (h:=576) (l00052 L) (l00051 L) (l00053 L)


theorem branch01279 {P : Nat → Prop} (L : Laws P) : AtRow P 22 288 :=
  splitTwo (r:=22) (h:=288) (branch01277 L) (branch01278 L)


theorem branch01280 {P : Nat → Prop} (L : Laws P) : AtRow P 166 41472 :=
  splitThree (r:=166) (h:=41472) (l02240 L) (l02241 L) (l02242 L)


theorem branch01281 {P : Nat → Prop} (L : Laws P) : AtRow P 13990 41472 :=
  splitThree (r:=13990) (h:=41472) (l02246 L) (l02247 L) (l02248 L)


theorem branch01282 {P : Nat → Prop} (L : Laws P) : AtRow P 27814 41472 :=
  splitThree (r:=27814) (h:=41472) (l02255 L) (l02256 L) (l02257 L)


theorem branch01283 {P : Nat → Prop} (L : Laws P) : AtRow P 166 13824 :=
  splitThree (r:=166) (h:=13824) (branch01280 L) (branch01281 L) (branch01282 L)


theorem branch01284 {P : Nat → Prop} (L : Laws P) : AtRow P 7078 41472 :=
  splitThree (r:=7078) (h:=41472) (l02252 L) (l02253 L) (l02254 L)


theorem branch01285 {P : Nat → Prop} (L : Laws P) : AtRow P 20902 41472 :=
  splitThree (r:=20902) (h:=41472) (l02243 L) (l02244 L) (l02245 L)


theorem branch01286 {P : Nat → Prop} (L : Laws P) : AtRow P 34726 41472 :=
  splitThree (r:=34726) (h:=41472) (l02249 L) (l02250 L) (l02251 L)


theorem branch01287 {P : Nat → Prop} (L : Laws P) : AtRow P 7078 13824 :=
  splitThree (r:=7078) (h:=13824) (branch01284 L) (branch01285 L) (branch01286 L)


theorem branch01288 {P : Nat → Prop} (L : Laws P) : AtRow P 166 6912 :=
  splitTwo (r:=166) (h:=6912) (branch01283 L) (branch01287 L)


theorem branch01289 {P : Nat → Prop} (L : Laws P) : AtRow P 3622 13824 :=
  splitThree (r:=3622) (h:=13824) (l00811 L) (l00813 L) (l00810 L)


theorem branch01290 {P : Nat → Prop} (L : Laws P) : AtRow P 10534 13824 :=
  splitThree (r:=10534) (h:=13824) (l00809 L) (l00812 L) (l00814 L)


theorem branch01291 {P : Nat → Prop} (L : Laws P) : AtRow P 3622 6912 :=
  splitTwo (r:=3622) (h:=6912) (branch01289 L) (branch01290 L)


theorem branch01292 {P : Nat → Prop} (L : Laws P) : AtRow P 166 3456 :=
  splitTwo (r:=166) (h:=3456) (branch01288 L) (branch01291 L)


theorem branch01293 {P : Nat → Prop} (L : Laws P) : AtRow P 4774 41472 :=
  splitThree (r:=4774) (h:=41472) (l02296 L) (l02297 L) (l02298 L)


theorem branch01294 {P : Nat → Prop} (L : Laws P) : AtRow P 66982 124416 :=
  splitTwo (r:=66982) (h:=124416) (l09404 L) (l09405 L)


theorem branch01295 {P : Nat → Prop} (L : Laws P) : AtRow P 25510 41472 :=
  splitThree (r:=25510) (h:=41472) (l02299 L) (branch01294 L) (l06849 L)


theorem branch01296 {P : Nat → Prop} (L : Laws P) : AtRow P 4774 20736 :=
  splitTwo (r:=4774) (h:=20736) (branch01293 L) (branch01295 L)


theorem branch01297 {P : Nat → Prop} (L : Laws P) : AtRow P 15142 124416 :=
  splitTwo (r:=15142) (h:=124416) (l09406 L) (l09407 L)


theorem branch01298 {P : Nat → Prop} (L : Laws P) : AtRow P 98086 124416 :=
  splitTwo (r:=98086) (h:=124416) (l09408 L) (l09409 L)


theorem branch01299 {P : Nat → Prop} (L : Laws P) : AtRow P 15142 41472 :=
  splitThree (r:=15142) (h:=41472) (branch01297 L) (l02300 L) (branch01298 L)


theorem branch01300 {P : Nat → Prop} (L : Laws P) : AtRow P 15142 20736 :=
  splitTwo (r:=15142) (h:=20736) (branch01299 L) (l00820 L)


theorem branch01301 {P : Nat → Prop} (L : Laws P) : AtRow P 4774 10368 :=
  splitTwo (r:=4774) (h:=10368) (branch01296 L) (branch01300 L)


theorem branch01302 {P : Nat → Prop} (L : Laws P) : AtRow P 28966 41472 :=
  splitThree (r:=28966) (h:=41472) (l06850 L) (l02301 L) (l02302 L)


theorem branch01303 {P : Nat → Prop} (L : Laws P) : AtRow P 8230 20736 :=
  splitTwo (r:=8230) (h:=20736) (l00821 L) (branch01302 L)


theorem branch01304 {P : Nat → Prop} (L : Laws P) : AtRow P 18598 41472 :=
  splitThree (r:=18598) (h:=41472) (l06851 L) (l06852 L) (l06853 L)


theorem branch01305 {P : Nat → Prop} (L : Laws P) : AtRow P 39334 41472 :=
  splitThree (r:=39334) (h:=41472) (l06854 L) (l06855 L) (l06856 L)


theorem branch01306 {P : Nat → Prop} (L : Laws P) : AtRow P 18598 20736 :=
  splitTwo (r:=18598) (h:=20736) (branch01304 L) (branch01305 L)


theorem branch01307 {P : Nat → Prop} (L : Laws P) : AtRow P 8230 10368 :=
  splitTwo (r:=8230) (h:=10368) (branch01303 L) (branch01306 L)


theorem branch01308 {P : Nat → Prop} (L : Laws P) : AtRow P 1318 3456 :=
  splitThree (r:=1318) (h:=3456) (l00210 L) (branch01301 L) (branch01307 L)


theorem branch01309 {P : Nat → Prop} (L : Laws P) : AtRow P 2470 41472 :=
  splitThree (r:=2470) (h:=41472) (l06857 L) (l02303 L) (l01317 L)


theorem branch01310 {P : Nat → Prop} (L : Laws P) : AtRow P 16294 41472 :=
  splitThree (r:=16294) (h:=41472) (l06859 L) (l02305 L) (l06860 L)


theorem branch01311 {P : Nat → Prop} (L : Laws P) : AtRow P 30118 41472 :=
  splitThree (r:=30118) (h:=41472) (l06865 L) (l06866 L) (l02308 L)


theorem branch01312 {P : Nat → Prop} (L : Laws P) : AtRow P 2470 13824 :=
  splitThree (r:=2470) (h:=13824) (branch01309 L) (branch01310 L) (branch01311 L)


theorem branch01313 {P : Nat → Prop} (L : Laws P) : AtRow P 9382 41472 :=
  splitThree (r:=9382) (h:=41472) (l06863 L) (l02307 L) (l06864 L)


theorem branch01314 {P : Nat → Prop} (L : Laws P) : AtRow P 23206 41472 :=
  splitThree (r:=23206) (h:=41472) (l01318 L) (l06858 L) (l02304 L)


theorem branch01315 {P : Nat → Prop} (L : Laws P) : AtRow P 37030 41472 :=
  splitThree (r:=37030) (h:=41472) (l06861 L) (l06862 L) (l02306 L)


theorem branch01316 {P : Nat → Prop} (L : Laws P) : AtRow P 9382 13824 :=
  splitThree (r:=9382) (h:=13824) (branch01313 L) (branch01314 L) (branch01315 L)


theorem branch01317 {P : Nat → Prop} (L : Laws P) : AtRow P 2470 6912 :=
  splitTwo (r:=2470) (h:=6912) (branch01312 L) (branch01316 L)


theorem branch01318 {P : Nat → Prop} (L : Laws P) : AtRow P 5926 20736 :=
  splitTwo (r:=5926) (h:=20736) (l00822 L) (l00823 L)


theorem branch01319 {P : Nat → Prop} (L : Laws P) : AtRow P 19750 20736 :=
  splitTwo (r:=19750) (h:=20736) (l00824 L) (l00825 L)


theorem branch01320 {P : Nat → Prop} (L : Laws P) : AtRow P 5926 6912 :=
  splitThree (r:=5926) (h:=6912) (branch01318 L) (l00398 L) (branch01319 L)


theorem branch01321 {P : Nat → Prop} (L : Laws P) : AtRow P 2470 3456 :=
  splitTwo (r:=2470) (h:=3456) (branch01317 L) (branch01320 L)


theorem branch01322 {P : Nat → Prop} (L : Laws P) : AtRow P 166 1152 :=
  splitThree (r:=166) (h:=1152) (branch01292 L) (branch01308 L) (branch01321 L)


theorem branch01323 {P : Nat → Prop} (L : Laws P) : AtRow P 742 1152 :=
  splitThree (r:=742) (h:=1152) (l00133 L) (l00131 L) (l00132 L)


theorem branch01324 {P : Nat → Prop} (L : Laws P) : AtRow P 166 576 :=
  splitTwo (r:=166) (h:=576) (branch01322 L) (branch01323 L)


theorem branch01325 {P : Nat → Prop} (L : Laws P) : AtRow P 454 41472 :=
  splitThree (r:=454) (h:=41472) (l06826 L) (l06827 L) (l06828 L)


theorem branch01326 {P : Nat → Prop} (L : Laws P) : AtRow P 21190 41472 :=
  splitThree (r:=21190) (h:=41472) (l06829 L) (l06830 L) (l06831 L)


theorem branch01327 {P : Nat → Prop} (L : Laws P) : AtRow P 454 20736 :=
  splitTwo (r:=454) (h:=20736) (branch01325 L) (branch01326 L)


theorem branch01328 {P : Nat → Prop} (L : Laws P) : AtRow P 31558 41472 :=
  splitThree (r:=31558) (h:=41472) (l06832 L) (l06833 L) (l06834 L)


theorem branch01329 {P : Nat → Prop} (L : Laws P) : AtRow P 10822 20736 :=
  splitTwo (r:=10822) (h:=20736) (l00818 L) (branch01328 L)


theorem branch01330 {P : Nat → Prop} (L : Laws P) : AtRow P 454 10368 :=
  splitTwo (r:=454) (h:=10368) (branch01327 L) (branch01329 L)


theorem branch01331 {P : Nat → Prop} (L : Laws P) : AtRow P 1624774 8957952 :=
  splitThree (r:=1624774) (h:=8957952) (l12068 L) (l11989 L) (l11990 L)


theorem branch01332 {P : Nat → Prop} (L : Laws P) : AtRow P 1624774 4478976 :=
  splitTwo (r:=1624774) (h:=4478976) (branch01331 L) (l11905 L)


theorem branch01333 {P : Nat → Prop} (L : Laws P) : AtRow P 34470598 53747712 :=
  splitTwo (r:=34470598) (h:=53747712) (l12122 L) (l12123 L)


theorem branch01334 {P : Nat → Prop} (L : Laws P) : AtRow P 7596742 26873856 :=
  splitTwo (r:=7596742) (h:=26873856) (l12078 L) (branch01333 L)


theorem branch01335 {P : Nat → Prop} (L : Laws P) : AtRow P 52386502 53747712 :=
  splitTwo (r:=52386502) (h:=53747712) (l12124 L) (l12125 L)


theorem branch01336 {P : Nat → Prop} (L : Laws P) : AtRow P 25512646 26873856 :=
  splitTwo (r:=25512646) (h:=26873856) (l12079 L) (branch01335 L)


theorem branch01337 {P : Nat → Prop} (L : Laws P) : AtRow P 7596742 8957952 :=
  splitThree (r:=7596742) (h:=8957952) (branch01334 L) (l11991 L) (branch01336 L)


theorem branch01338 {P : Nat → Prop} (L : Laws P) : AtRow P 3117766 4478976 :=
  splitTwo (r:=3117766) (h:=4478976) (l11906 L) (branch01337 L)


theorem branch01339 {P : Nat → Prop} (L : Laws P) : AtRow P 131782 1492992 :=
  splitThree (r:=131782) (h:=1492992) (l11603 L) (branch01332 L) (branch01338 L)


theorem branch01340 {P : Nat → Prop} (L : Laws P) : AtRow P 131782 746496 :=
  splitTwo (r:=131782) (h:=746496) (branch01339 L) (l11184 L)


theorem branch01341 {P : Nat → Prop} (L : Laws P) : AtRow P 131782 248832 :=
  splitThree (r:=131782) (h:=248832) (branch01340 L) (l10139 L) (l10140 L)


theorem branch01342 {P : Nat → Prop} (L : Laws P) : AtRow P 7366 124416 :=
  splitTwo (r:=7366) (h:=124416) (l09403 L) (branch01341 L)


theorem branch01343 {P : Nat → Prop} (L : Laws P) : AtRow P 7366 41472 :=
  splitThree (r:=7366) (h:=41472) (branch01342 L) (l02291 L) (l06835 L)


theorem branch01344 {P : Nat → Prop} (L : Laws P) : AtRow P 28102 41472 :=
  splitThree (r:=28102) (h:=41472) (l06836 L) (l06837 L) (l02292 L)


theorem branch01345 {P : Nat → Prop} (L : Laws P) : AtRow P 7366 20736 :=
  splitTwo (r:=7366) (h:=20736) (branch01343 L) (branch01344 L)


theorem branch01346 {P : Nat → Prop} (L : Laws P) : AtRow P 17734 41472 :=
  splitThree (r:=17734) (h:=41472) (l02293 L) (l01316 L) (l06838 L)


theorem branch01347 {P : Nat → Prop} (L : Laws P) : AtRow P 17734 20736 :=
  splitTwo (r:=17734) (h:=20736) (branch01346 L) (l00819 L)


theorem branch01348 {P : Nat → Prop} (L : Laws P) : AtRow P 7366 10368 :=
  splitTwo (r:=7366) (h:=10368) (branch01345 L) (branch01347 L)


theorem branch01349 {P : Nat → Prop} (L : Laws P) : AtRow P 454 3456 :=
  splitThree (r:=454) (h:=3456) (branch01330 L) (l00208 L) (branch01348 L)


theorem branch01350 {P : Nat → Prop} (L : Laws P) : AtRow P 22342 41472 :=
  splitThree (r:=22342) (h:=41472) (l06867 L) (l02309 L) (l06868 L)


theorem branch01351 {P : Nat → Prop} (L : Laws P) : AtRow P 1606 20736 :=
  splitTwo (r:=1606) (h:=20736) (l00826 L) (branch01350 L)


theorem branch01352 {P : Nat → Prop} (L : Laws P) : AtRow P 11974 41472 :=
  splitThree (r:=11974) (h:=41472) (l02310 L) (l06869 L) (l02311 L)


theorem branch01353 {P : Nat → Prop} (L : Laws P) : AtRow P 74182 124416 :=
  splitTwo (r:=74182) (h:=124416) (l09410 L) (l09411 L)


theorem branch01354 {P : Nat → Prop} (L : Laws P) : AtRow P 32710 41472 :=
  splitThree (r:=32710) (h:=41472) (l02312 L) (branch01353 L) (l06870 L)


theorem branch01355 {P : Nat → Prop} (L : Laws P) : AtRow P 11974 20736 :=
  splitTwo (r:=11974) (h:=20736) (branch01352 L) (branch01354 L)


theorem branch01356 {P : Nat → Prop} (L : Laws P) : AtRow P 1606 10368 :=
  splitTwo (r:=1606) (h:=10368) (branch01351 L) (branch01355 L)


theorem branch01357 {P : Nat → Prop} (L : Laws P) : AtRow P 8518 41472 :=
  splitThree (r:=8518) (h:=41472) (l02313 L) (l02314 L) (l02315 L)


theorem branch01358 {P : Nat → Prop} (L : Laws P) : AtRow P 8518 20736 :=
  splitTwo (r:=8518) (h:=20736) (branch01357 L) (l00827 L)


theorem branch01359 {P : Nat → Prop} (L : Laws P) : AtRow P 18886 41472 :=
  splitThree (r:=18886) (h:=41472) (l02316 L) (l02317 L) (l02318 L)


theorem branch01360 {P : Nat → Prop} (L : Laws P) : AtRow P 39622 41472 :=
  splitThree (r:=39622) (h:=41472) (l02319 L) (l02320 L) (l02321 L)


theorem branch01361 {P : Nat → Prop} (L : Laws P) : AtRow P 18886 20736 :=
  splitTwo (r:=18886) (h:=20736) (branch01359 L) (branch01360 L)


theorem branch01362 {P : Nat → Prop} (L : Laws P) : AtRow P 8518 10368 :=
  splitTwo (r:=8518) (h:=10368) (branch01358 L) (branch01361 L)


theorem branch01363 {P : Nat → Prop} (L : Laws P) : AtRow P 1606 3456 :=
  splitThree (r:=1606) (h:=3456) (branch01356 L) (l00211 L) (branch01362 L)


theorem branch01364 {P : Nat → Prop} (L : Laws P) : AtRow P 2758 124416 :=
  splitTwo (r:=2758) (h:=124416) (l09395 L) (l09396 L)


theorem branch01365 {P : Nat → Prop} (L : Laws P) : AtRow P 2758 41472 :=
  splitThree (r:=2758) (h:=41472) (branch01364 L) (l02276 L) (l02277 L)


theorem branch01366 {P : Nat → Prop} (L : Laws P) : AtRow P 16582 41472 :=
  splitThree (r:=16582) (h:=41472) (l06820 L) (l06821 L) (l02286 L)


theorem branch01367 {P : Nat → Prop} (L : Laws P) : AtRow P 71878 124416 :=
  splitTwo (r:=71878) (h:=124416) (l09399 L) (l09400 L)


theorem branch01368 {P : Nat → Prop} (L : Laws P) : AtRow P 113350 124416 :=
  splitTwo (r:=113350) (h:=124416) (l09401 L) (l09402 L)


theorem branch01369 {P : Nat → Prop} (L : Laws P) : AtRow P 30406 41472 :=
  splitThree (r:=30406) (h:=41472) (l06825 L) (branch01367 L) (branch01368 L)


theorem branch01370 {P : Nat → Prop} (L : Laws P) : AtRow P 2758 13824 :=
  splitThree (r:=2758) (h:=13824) (branch01365 L) (branch01366 L) (branch01369 L)


theorem branch01371 {P : Nat → Prop} (L : Laws P) : AtRow P 9670 248832 :=
  splitThree (r:=9670) (h:=248832) (l10901 L) (l10902 L) (l10903 L)


theorem branch01372 {P : Nat → Prop} (L : Laws P) : AtRow P 9670 124416 :=
  splitTwo (r:=9670) (h:=124416) (branch01371 L) (l09397 L)


theorem branch01373 {P : Nat → Prop} (L : Laws P) : AtRow P 92989894 107495424 :=
  splitThree (r:=92989894) (h:=107495424) (l12176 L) (l12168 L) (l12169 L)


theorem branch01374 {P : Nat → Prop} (L : Laws P) : AtRow P 39242182 53747712 :=
  splitTwo (r:=39242182) (h:=53747712) (l12119 L) (branch01373 L)


theorem branch01375 {P : Nat → Prop} (L : Laws P) : AtRow P 12368326 26873856 :=
  splitTwo (r:=12368326) (h:=26873856) (l12076 L) (branch01374 L)


theorem branch01376 {P : Nat → Prop} (L : Laws P) : AtRow P 21326278 53747712 :=
  splitTwo (r:=21326278) (h:=53747712) (l12120 L) (l12121 L)


theorem branch01377 {P : Nat → Prop} (L : Laws P) : AtRow P 21326278 26873856 :=
  splitTwo (r:=21326278) (h:=26873856) (branch01376 L) (l12077 L)


theorem branch01378 {P : Nat → Prop} (L : Laws P) : AtRow P 3410374 8957952 :=
  splitThree (r:=3410374) (h:=8957952) (l11988 L) (branch01375 L) (branch01377 L)


theorem branch01379 {P : Nat → Prop} (L : Laws P) : AtRow P 3410374 4478976 :=
  splitTwo (r:=3410374) (h:=4478976) (branch01378 L) (l11902 L)


theorem branch01380 {P : Nat → Prop} (L : Laws P) : AtRow P 424390 1492992 :=
  splitThree (r:=424390) (h:=1492992) (l11599 L) (l11600 L) (branch01379 L)


theorem branch01381 {P : Nat → Prop} (L : Laws P) : AtRow P 1170886 4478976 :=
  splitTwo (r:=1170886) (h:=4478976) (l11903 L) (l11904 L)


theorem branch01382 {P : Nat → Prop} (L : Laws P) : AtRow P 1170886 1492992 :=
  splitThree (r:=1170886) (h:=1492992) (branch01381 L) (l11601 L) (l11602 L)


theorem branch01383 {P : Nat → Prop} (L : Laws P) : AtRow P 424390 746496 :=
  splitTwo (r:=424390) (h:=746496) (branch01380 L) (branch01382 L)


theorem branch01384 {P : Nat → Prop} (L : Laws P) : AtRow P 175558 248832 :=
  splitThree (r:=175558) (h:=248832) (l10137 L) (branch01383 L) (l10138 L)


theorem branch01385 {P : Nat → Prop} (L : Laws P) : AtRow P 51142 124416 :=
  splitTwo (r:=51142) (h:=124416) (l09398 L) (branch01384 L)


theorem branch01386 {P : Nat → Prop} (L : Laws P) : AtRow P 9670 41472 :=
  splitThree (r:=9670) (h:=41472) (branch01372 L) (branch01385 L) (l06824 L)


theorem branch01387 {P : Nat → Prop} (L : Laws P) : AtRow P 23494 41472 :=
  splitThree (r:=23494) (h:=41472) (l02278 L) (l06819 L) (l02279 L)


theorem branch01388 {P : Nat → Prop} (L : Laws P) : AtRow P 37318 41472 :=
  splitThree (r:=37318) (h:=41472) (l02287 L) (l06822 L) (l06823 L)


theorem branch01389 {P : Nat → Prop} (L : Laws P) : AtRow P 9670 13824 :=
  splitThree (r:=9670) (h:=13824) (branch01386 L) (branch01387 L) (branch01388 L)


theorem branch01390 {P : Nat → Prop} (L : Laws P) : AtRow P 2758 6912 :=
  splitTwo (r:=2758) (h:=6912) (branch01370 L) (branch01389 L)


theorem branch01391 {P : Nat → Prop} (L : Laws P) : AtRow P 6214 13824 :=
  splitThree (r:=6214) (h:=13824) (l00816 L) (l00817 L) (l00815 L)


theorem branch01392 {P : Nat → Prop} (L : Laws P) : AtRow P 13126 41472 :=
  splitThree (r:=13126) (h:=41472) (l02280 L) (l02281 L) (l02282 L)


theorem branch01393 {P : Nat → Prop} (L : Laws P) : AtRow P 26950 41472 :=
  splitThree (r:=26950) (h:=41472) (l02283 L) (l02284 L) (l02285 L)


theorem branch01394 {P : Nat → Prop} (L : Laws P) : AtRow P 40774 41472 :=
  splitThree (r:=40774) (h:=41472) (l02288 L) (l02289 L) (l02290 L)


theorem branch01395 {P : Nat → Prop} (L : Laws P) : AtRow P 13126 13824 :=
  splitThree (r:=13126) (h:=13824) (branch01392 L) (branch01393 L) (branch01394 L)


theorem branch01396 {P : Nat → Prop} (L : Laws P) : AtRow P 6214 6912 :=
  splitTwo (r:=6214) (h:=6912) (branch01391 L) (branch01395 L)


theorem branch01397 {P : Nat → Prop} (L : Laws P) : AtRow P 2758 3456 :=
  splitTwo (r:=2758) (h:=3456) (branch01390 L) (branch01396 L)


theorem branch01398 {P : Nat → Prop} (L : Laws P) : AtRow P 454 1152 :=
  splitThree (r:=454) (h:=1152) (branch01349 L) (branch01363 L) (branch01397 L)


theorem branch01399 {P : Nat → Prop} (L : Laws P) : AtRow P 1030 41472 :=
  splitThree (r:=1030) (h:=41472) (l02258 L) (l02259 L) (l02260 L)


theorem branch01400 {P : Nat → Prop} (L : Laws P) : AtRow P 14854 41472 :=
  splitThree (r:=14854) (h:=41472) (l02264 L) (l02265 L) (l02266 L)


theorem branch01401 {P : Nat → Prop} (L : Laws P) : AtRow P 28678 41472 :=
  splitThree (r:=28678) (h:=41472) (l02273 L) (l02274 L) (l02275 L)


theorem branch01402 {P : Nat → Prop} (L : Laws P) : AtRow P 1030 13824 :=
  splitThree (r:=1030) (h:=13824) (branch01399 L) (branch01400 L) (branch01401 L)


theorem branch01403 {P : Nat → Prop} (L : Laws P) : AtRow P 7942 41472 :=
  splitThree (r:=7942) (h:=41472) (l02270 L) (l02271 L) (l02272 L)


theorem branch01404 {P : Nat → Prop} (L : Laws P) : AtRow P 21766 41472 :=
  splitThree (r:=21766) (h:=41472) (l02261 L) (l02262 L) (l02263 L)


theorem branch01405 {P : Nat → Prop} (L : Laws P) : AtRow P 35590 41472 :=
  splitThree (r:=35590) (h:=41472) (l02267 L) (l02268 L) (l02269 L)


theorem branch01406 {P : Nat → Prop} (L : Laws P) : AtRow P 7942 13824 :=
  splitThree (r:=7942) (h:=13824) (branch01403 L) (branch01404 L) (branch01405 L)


theorem branch01407 {P : Nat → Prop} (L : Laws P) : AtRow P 1030 6912 :=
  splitTwo (r:=1030) (h:=6912) (branch01402 L) (branch01406 L)


theorem branch01408 {P : Nat → Prop} (L : Laws P) : AtRow P 4486 6912 :=
  splitThree (r:=4486) (h:=6912) (l00394 L) (l00393 L) (l00395 L)


theorem branch01409 {P : Nat → Prop} (L : Laws P) : AtRow P 1030 3456 :=
  splitTwo (r:=1030) (h:=3456) (branch01407 L) (branch01408 L)


theorem branch01410 {P : Nat → Prop} (L : Laws P) : AtRow P 12550 41472 :=
  splitThree (r:=12550) (h:=41472) (l06839 L) (l06840 L) (l02294 L)


theorem branch01411 {P : Nat → Prop} (L : Laws P) : AtRow P 33286 41472 :=
  splitThree (r:=33286) (h:=41472) (l02295 L) (l06841 L) (l06842 L)


theorem branch01412 {P : Nat → Prop} (L : Laws P) : AtRow P 12550 20736 :=
  splitTwo (r:=12550) (h:=20736) (branch01410 L) (branch01411 L)


theorem branch01413 {P : Nat → Prop} (L : Laws P) : AtRow P 2182 10368 :=
  splitTwo (r:=2182) (h:=10368) (l00396 L) (branch01412 L)


theorem branch01414 {P : Nat → Prop} (L : Laws P) : AtRow P 5638 41472 :=
  splitThree (r:=5638) (h:=41472) (l06843 L) (l06844 L) (l06845 L)


theorem branch01415 {P : Nat → Prop} (L : Laws P) : AtRow P 26374 41472 :=
  splitThree (r:=26374) (h:=41472) (l06846 L) (l06847 L) (l06848 L)


theorem branch01416 {P : Nat → Prop} (L : Laws P) : AtRow P 5638 20736 :=
  splitTwo (r:=5638) (h:=20736) (branch01414 L) (branch01415 L)


theorem branch01417 {P : Nat → Prop} (L : Laws P) : AtRow P 5638 10368 :=
  splitTwo (r:=5638) (h:=10368) (branch01416 L) (l00397 L)


theorem branch01418 {P : Nat → Prop} (L : Laws P) : AtRow P 2182 3456 :=
  splitThree (r:=2182) (h:=3456) (branch01413 L) (branch01417 L) (l00209 L)


theorem branch01419 {P : Nat → Prop} (L : Laws P) : AtRow P 3334 41472 :=
  splitThree (r:=3334) (h:=41472) (l02322 L) (l06871 L) (l06872 L)


theorem branch01420 {P : Nat → Prop} (L : Laws P) : AtRow P 17158 41472 :=
  splitThree (r:=17158) (h:=41472) (l06875 L) (l02324 L) (l06876 L)


theorem branch01421 {P : Nat → Prop} (L : Laws P) : AtRow P 30982 41472 :=
  splitThree (r:=30982) (h:=41472) (l01320 L) (l06880 L) (l06881 L)


theorem branch01422 {P : Nat → Prop} (L : Laws P) : AtRow P 3334 13824 :=
  splitThree (r:=3334) (h:=13824) (branch01419 L) (branch01420 L) (branch01421 L)


theorem branch01423 {P : Nat → Prop} (L : Laws P) : AtRow P 10246 41472 :=
  splitThree (r:=10246) (h:=41472) (l06878 L) (l06879 L) (l01319 L)


theorem branch01424 {P : Nat → Prop} (L : Laws P) : AtRow P 24070 41472 :=
  splitThree (r:=24070) (h:=41472) (l06873 L) (l02323 L) (l06874 L)


theorem branch01425 {P : Nat → Prop} (L : Laws P) : AtRow P 37894 41472 :=
  splitThree (r:=37894) (h:=41472) (l02325 L) (l06877 L) (l02326 L)


theorem branch01426 {P : Nat → Prop} (L : Laws P) : AtRow P 10246 13824 :=
  splitThree (r:=10246) (h:=13824) (branch01423 L) (branch01424 L) (branch01425 L)


theorem branch01427 {P : Nat → Prop} (L : Laws P) : AtRow P 3334 6912 :=
  splitTwo (r:=3334) (h:=6912) (branch01422 L) (branch01426 L)


theorem branch01428 {P : Nat → Prop} (L : Laws P) : AtRow P 6790 6912 :=
  splitThree (r:=6790) (h:=6912) (l00400 L) (l00399 L) (l00401 L)


theorem branch01429 {P : Nat → Prop} (L : Laws P) : AtRow P 3334 3456 :=
  splitTwo (r:=3334) (h:=3456) (branch01427 L) (branch01428 L)


theorem branch01430 {P : Nat → Prop} (L : Laws P) : AtRow P 1030 1152 :=
  splitThree (r:=1030) (h:=1152) (branch01409 L) (branch01418 L) (branch01429 L)


theorem branch01431 {P : Nat → Prop} (L : Laws P) : AtRow P 454 576 :=
  splitTwo (r:=454) (h:=576) (branch01398 L) (branch01430 L)


theorem branch01432 {P : Nat → Prop} (L : Laws P) : AtRow P 166 288 :=
  splitTwo (r:=166) (h:=288) (branch01324 L) (branch01431 L)


theorem branch01433 {P : Nat → Prop} (L : Laws P) : AtRow P 22 144 :=
  splitTwo (r:=22) (h:=144) (branch01279 L) (branch01432 L)


theorem branch01434 {P : Nat → Prop} (L : Laws P) : AtRow P 94 576 :=
  splitThree (r:=94) (h:=576) (l00054 L) (l00056 L) (l00055 L)


theorem branch01435 {P : Nat → Prop} (L : Laws P) : AtRow P 382 6912 :=
  splitThree (r:=382) (h:=6912) (l00404 L) (l00406 L) (l00405 L)


theorem branch01436 {P : Nat → Prop} (L : Laws P) : AtRow P 3838 13824 :=
  splitThree (r:=3838) (h:=13824) (l00831 L) (l00832 L) (l00830 L)


theorem branch01437 {P : Nat → Prop} (L : Laws P) : AtRow P 10750 41472 :=
  splitThree (r:=10750) (h:=41472) (l02344 L) (l02345 L) (l02346 L)


theorem branch01438 {P : Nat → Prop} (L : Laws P) : AtRow P 24574 41472 :=
  splitThree (r:=24574) (h:=41472) (l02347 L) (l02348 L) (l02349 L)


theorem branch01439 {P : Nat → Prop} (L : Laws P) : AtRow P 38398 41472 :=
  splitThree (r:=38398) (h:=41472) (l02350 L) (l02351 L) (l02352 L)


theorem branch01440 {P : Nat → Prop} (L : Laws P) : AtRow P 10750 13824 :=
  splitThree (r:=10750) (h:=13824) (branch01437 L) (branch01438 L) (branch01439 L)


theorem branch01441 {P : Nat → Prop} (L : Laws P) : AtRow P 3838 6912 :=
  splitTwo (r:=3838) (h:=6912) (branch01436 L) (branch01440 L)


theorem branch01442 {P : Nat → Prop} (L : Laws P) : AtRow P 382 3456 :=
  splitTwo (r:=382) (h:=3456) (branch01435 L) (branch01441 L)


theorem branch01443 {P : Nat → Prop} (L : Laws P) : AtRow P 1534 41472 :=
  splitThree (r:=1534) (h:=41472) (l02371 L) (l02372 L) (l02373 L)


theorem branch01444 {P : Nat → Prop} (L : Laws P) : AtRow P 22270 41472 :=
  splitThree (r:=22270) (h:=41472) (l02374 L) (l02375 L) (l02376 L)


theorem branch01445 {P : Nat → Prop} (L : Laws P) : AtRow P 1534 20736 :=
  splitTwo (r:=1534) (h:=20736) (branch01443 L) (branch01444 L)


theorem branch01446 {P : Nat → Prop} (L : Laws P) : AtRow P 1534 10368 :=
  splitTwo (r:=1534) (h:=10368) (branch01445 L) (l00410 L)


theorem branch01447 {P : Nat → Prop} (L : Laws P) : AtRow P 15358 41472 :=
  splitThree (r:=15358) (h:=41472) (l06889 L) (l06890 L) (l02377 L)


theorem branch01448 {P : Nat → Prop} (L : Laws P) : AtRow P 36094 124416 :=
  splitTwo (r:=36094) (h:=124416) (l09420 L) (l09421 L)


theorem branch01449 {P : Nat → Prop} (L : Laws P) : AtRow P 36094 41472 :=
  splitThree (r:=36094) (h:=41472) (branch01448 L) (l06891 L) (l02378 L)


theorem branch01450 {P : Nat → Prop} (L : Laws P) : AtRow P 15358 20736 :=
  splitTwo (r:=15358) (h:=20736) (branch01447 L) (branch01449 L)


theorem branch01451 {P : Nat → Prop} (L : Laws P) : AtRow P 4990 10368 :=
  splitTwo (r:=4990) (h:=10368) (l00411 L) (branch01450 L)


theorem branch01452 {P : Nat → Prop} (L : Laws P) : AtRow P 1534 3456 :=
  splitThree (r:=1534) (h:=3456) (branch01446 L) (branch01451 L) (l00214 L)


theorem branch01453 {P : Nat → Prop} (L : Laws P) : AtRow P 13054 41472 :=
  splitThree (r:=13054) (h:=41472) (l02336 L) (l06886 L) (l06887 L)


theorem branch01454 {P : Nat → Prop} (L : Laws P) : AtRow P 33790 124416 :=
  splitTwo (r:=33790) (h:=124416) (l09418 L) (l09419 L)


theorem branch01455 {P : Nat → Prop} (L : Laws P) : AtRow P 33790 41472 :=
  splitThree (r:=33790) (h:=41472) (branch01454 L) (l02337 L) (l06888 L)


theorem branch01456 {P : Nat → Prop} (L : Laws P) : AtRow P 13054 20736 :=
  splitTwo (r:=13054) (h:=20736) (branch01453 L) (branch01455 L)


theorem branch01457 {P : Nat → Prop} (L : Laws P) : AtRow P 2686 10368 :=
  splitTwo (r:=2686) (h:=10368) (l00402 L) (branch01456 L)


theorem branch01458 {P : Nat → Prop} (L : Laws P) : AtRow P 6142 41472 :=
  splitThree (r:=6142) (h:=41472) (l02338 L) (l02339 L) (l02340 L)


theorem branch01459 {P : Nat → Prop} (L : Laws P) : AtRow P 26878 41472 :=
  splitThree (r:=26878) (h:=41472) (l02341 L) (l02342 L) (l02343 L)


theorem branch01460 {P : Nat → Prop} (L : Laws P) : AtRow P 6142 20736 :=
  splitTwo (r:=6142) (h:=20736) (branch01458 L) (branch01459 L)


theorem branch01461 {P : Nat → Prop} (L : Laws P) : AtRow P 6142 10368 :=
  splitTwo (r:=6142) (h:=10368) (branch01460 L) (l00403 L)


theorem branch01462 {P : Nat → Prop} (L : Laws P) : AtRow P 2686 3456 :=
  splitThree (r:=2686) (h:=3456) (branch01457 L) (branch01461 L) (l00213 L)


theorem branch01463 {P : Nat → Prop} (L : Laws P) : AtRow P 382 1152 :=
  splitThree (r:=382) (h:=1152) (branch01442 L) (branch01452 L) (branch01462 L)


theorem branch01464 {P : Nat → Prop} (L : Laws P) : AtRow P 21694 41472 :=
  splitThree (r:=21694) (h:=41472) (l02327 L) (l02328 L) (l02329 L)


theorem branch01465 {P : Nat → Prop} (L : Laws P) : AtRow P 958 20736 :=
  splitTwo (r:=958) (h:=20736) (l00828 L) (branch01464 L)


theorem branch01466 {P : Nat → Prop} (L : Laws P) : AtRow P 11326 41472 :=
  splitThree (r:=11326) (h:=41472) (l02330 L) (l06882 L) (l06883 L)


theorem branch01467 {P : Nat → Prop} (L : Laws P) : AtRow P 32062 41472 :=
  splitThree (r:=32062) (h:=41472) (l06884 L) (l02331 L) (l06885 L)


theorem branch01468 {P : Nat → Prop} (L : Laws P) : AtRow P 11326 20736 :=
  splitTwo (r:=11326) (h:=20736) (branch01466 L) (branch01467 L)


theorem branch01469 {P : Nat → Prop} (L : Laws P) : AtRow P 958 10368 :=
  splitTwo (r:=958) (h:=10368) (branch01465 L) (branch01468 L)


theorem branch01470 {P : Nat → Prop} (L : Laws P) : AtRow P 505534 746496 :=
  splitTwo (r:=505534) (h:=746496) (l11185 L) (l11186 L)


theorem branch01471 {P : Nat → Prop} (L : Laws P) : AtRow P 7870 248832 :=
  splitThree (r:=7870) (h:=248832) (l10141 L) (l10142 L) (branch01470 L)


theorem branch01472 {P : Nat → Prop} (L : Laws P) : AtRow P 3864766 4478976 :=
  splitTwo (r:=3864766) (h:=4478976) (l11907 L) (l11908 L)


theorem branch01473 {P : Nat → Prop} (L : Laws P) : AtRow P 878782 1492992 :=
  splitThree (r:=878782) (h:=1492992) (l11604 L) (l11605 L) (branch01472 L)


theorem branch01474 {P : Nat → Prop} (L : Laws P) : AtRow P 132286 746496 :=
  splitTwo (r:=132286) (h:=746496) (l11187 L) (branch01473 L)


theorem branch01475 {P : Nat → Prop} (L : Laws P) : AtRow P 132286 248832 :=
  splitThree (r:=132286) (h:=248832) (branch01474 L) (l10143 L) (l10144 L)


theorem branch01476 {P : Nat → Prop} (L : Laws P) : AtRow P 7870 124416 :=
  splitTwo (r:=7870) (h:=124416) (branch01471 L) (branch01475 L)


theorem branch01477 {P : Nat → Prop} (L : Laws P) : AtRow P 7870 41472 :=
  splitThree (r:=7870) (h:=41472) (branch01476 L) (l02332 L) (l02333 L)


theorem branch01478 {P : Nat → Prop} (L : Laws P) : AtRow P 7870 20736 :=
  splitTwo (r:=7870) (h:=20736) (branch01477 L) (l00829 L)


theorem branch01479 {P : Nat → Prop} (L : Laws P) : AtRow P 18238 248832 :=
  splitThree (r:=18238) (h:=248832) (l10145 L) (l10146 L) (l10147 L)


theorem branch01480 {P : Nat → Prop} (L : Laws P) : AtRow P 18238 124416 :=
  splitTwo (r:=18238) (h:=124416) (branch01479 L) (l09412 L)


theorem branch01481 {P : Nat → Prop} (L : Laws P) : AtRow P 101182 248832 :=
  splitThree (r:=101182) (h:=248832) (l10148 L) (l10149 L) (l10150 L)


theorem branch01482 {P : Nat → Prop} (L : Laws P) : AtRow P 101182 124416 :=
  splitTwo (r:=101182) (h:=124416) (branch01481 L) (l09413 L)


theorem branch01483 {P : Nat → Prop} (L : Laws P) : AtRow P 18238 41472 :=
  splitThree (r:=18238) (h:=41472) (branch01480 L) (l02334 L) (branch01482 L)


theorem branch01484 {P : Nat → Prop} (L : Laws P) : AtRow P 38974 124416 :=
  splitTwo (r:=38974) (h:=124416) (l09414 L) (l09415 L)


theorem branch01485 {P : Nat → Prop} (L : Laws P) : AtRow P 80446 124416 :=
  splitTwo (r:=80446) (h:=124416) (l09416 L) (l09417 L)


theorem branch01486 {P : Nat → Prop} (L : Laws P) : AtRow P 38974 41472 :=
  splitThree (r:=38974) (h:=41472) (branch01484 L) (branch01485 L) (l02335 L)


theorem branch01487 {P : Nat → Prop} (L : Laws P) : AtRow P 18238 20736 :=
  splitTwo (r:=18238) (h:=20736) (branch01483 L) (branch01486 L)


theorem branch01488 {P : Nat → Prop} (L : Laws P) : AtRow P 7870 10368 :=
  splitTwo (r:=7870) (h:=10368) (branch01478 L) (branch01487 L)


theorem branch01489 {P : Nat → Prop} (L : Laws P) : AtRow P 958 3456 :=
  splitThree (r:=958) (h:=3456) (branch01469 L) (l00212 L) (branch01488 L)


theorem branch01490 {P : Nat → Prop} (L : Laws P) : AtRow P 2110 41472 :=
  splitThree (r:=2110) (h:=41472) (l02353 L) (l02354 L) (l02355 L)


theorem branch01491 {P : Nat → Prop} (L : Laws P) : AtRow P 15934 41472 :=
  splitThree (r:=15934) (h:=41472) (l02359 L) (l02360 L) (l02361 L)


theorem branch01492 {P : Nat → Prop} (L : Laws P) : AtRow P 29758 41472 :=
  splitThree (r:=29758) (h:=41472) (l02368 L) (l02369 L) (l02370 L)


theorem branch01493 {P : Nat → Prop} (L : Laws P) : AtRow P 2110 13824 :=
  splitThree (r:=2110) (h:=13824) (branch01490 L) (branch01491 L) (branch01492 L)


theorem branch01494 {P : Nat → Prop} (L : Laws P) : AtRow P 9022 41472 :=
  splitThree (r:=9022) (h:=41472) (l02365 L) (l02366 L) (l02367 L)


theorem branch01495 {P : Nat → Prop} (L : Laws P) : AtRow P 22846 41472 :=
  splitThree (r:=22846) (h:=41472) (l02356 L) (l02357 L) (l02358 L)


theorem branch01496 {P : Nat → Prop} (L : Laws P) : AtRow P 36670 41472 :=
  splitThree (r:=36670) (h:=41472) (l02362 L) (l02363 L) (l02364 L)


theorem branch01497 {P : Nat → Prop} (L : Laws P) : AtRow P 9022 13824 :=
  splitThree (r:=9022) (h:=13824) (branch01494 L) (branch01495 L) (branch01496 L)


theorem branch01498 {P : Nat → Prop} (L : Laws P) : AtRow P 2110 6912 :=
  splitTwo (r:=2110) (h:=6912) (branch01493 L) (branch01497 L)


theorem branch01499 {P : Nat → Prop} (L : Laws P) : AtRow P 5566 6912 :=
  splitThree (r:=5566) (h:=6912) (l00408 L) (l00407 L) (l00409 L)


theorem branch01500 {P : Nat → Prop} (L : Laws P) : AtRow P 2110 3456 :=
  splitTwo (r:=2110) (h:=3456) (branch01498 L) (branch01499 L)


theorem branch01501 {P : Nat → Prop} (L : Laws P) : AtRow P 6718 41472 :=
  splitThree (r:=6718) (h:=41472) (l02379 L) (l06892 L) (l06893 L)


theorem branch01502 {P : Nat → Prop} (L : Laws P) : AtRow P 27454 41472 :=
  splitThree (r:=27454) (h:=41472) (l06894 L) (l02380 L) (l02381 L)


theorem branch01503 {P : Nat → Prop} (L : Laws P) : AtRow P 6718 20736 :=
  splitTwo (r:=6718) (h:=20736) (branch01501 L) (branch01502 L)


theorem branch01504 {P : Nat → Prop} (L : Laws P) : AtRow P 17086 41472 :=
  splitThree (r:=17086) (h:=41472) (l02382 L) (l02383 L) (l02384 L)


theorem branch01505 {P : Nat → Prop} (L : Laws P) : AtRow P 17086 20736 :=
  splitTwo (r:=17086) (h:=20736) (branch01504 L) (l00833 L)


theorem branch01506 {P : Nat → Prop} (L : Laws P) : AtRow P 6718 10368 :=
  splitTwo (r:=6718) (h:=10368) (branch01503 L) (branch01505 L)


theorem branch01507 {P : Nat → Prop} (L : Laws P) : AtRow P 30910 41472 :=
  splitThree (r:=30910) (h:=41472) (l06895 L) (l06896 L) (l06897 L)


theorem branch01508 {P : Nat → Prop} (L : Laws P) : AtRow P 10174 20736 :=
  splitTwo (r:=10174) (h:=20736) (l00834 L) (branch01507 L)


theorem branch01509 {P : Nat → Prop} (L : Laws P) : AtRow P 20542 41472 :=
  splitThree (r:=20542) (h:=41472) (l06898 L) (l06899 L) (l06900 L)


theorem branch01510 {P : Nat → Prop} (L : Laws P) : AtRow P 41278 41472 :=
  splitThree (r:=41278) (h:=41472) (l02385 L) (l02386 L) (l02387 L)


theorem branch01511 {P : Nat → Prop} (L : Laws P) : AtRow P 20542 20736 :=
  splitTwo (r:=20542) (h:=20736) (branch01509 L) (branch01510 L)


theorem branch01512 {P : Nat → Prop} (L : Laws P) : AtRow P 10174 10368 :=
  splitTwo (r:=10174) (h:=10368) (branch01508 L) (branch01511 L)


theorem branch01513 {P : Nat → Prop} (L : Laws P) : AtRow P 3262 3456 :=
  splitThree (r:=3262) (h:=3456) (l00215 L) (branch01506 L) (branch01512 L)


theorem branch01514 {P : Nat → Prop} (L : Laws P) : AtRow P 958 1152 :=
  splitThree (r:=958) (h:=1152) (branch01489 L) (branch01500 L) (branch01513 L)


theorem branch01515 {P : Nat → Prop} (L : Laws P) : AtRow P 382 576 :=
  splitTwo (r:=382) (h:=576) (branch01463 L) (branch01514 L)


theorem branch01516 {P : Nat → Prop} (L : Laws P) : AtRow P 94 288 :=
  splitTwo (r:=94) (h:=288) (branch01434 L) (branch01515 L)


theorem branch01517 {P : Nat → Prop} (L : Laws P) : AtRow P 94 144 :=
  splitTwo (r:=94) (h:=144) (branch01516 L) (l00021 L)


theorem branch01518 {P : Nat → Prop} (L : Laws P) : AtRow P 22 72 :=
  splitTwo (r:=22) (h:=72) (branch01433 L) (branch01517 L)


theorem branch01519 {P : Nat → Prop} (L : Laws P) : AtRow P 190 41472 :=
  splitThree (r:=190) (h:=41472) (l02388 L) (l02389 L) (l02390 L)


theorem branch01520 {P : Nat → Prop} (L : Laws P) : AtRow P 14014 41472 :=
  splitThree (r:=14014) (h:=41472) (l02403 L) (l02404 L) (l02405 L)


theorem branch01521 {P : Nat → Prop} (L : Laws P) : AtRow P 27838 41472 :=
  splitThree (r:=27838) (h:=41472) (l02406 L) (l02407 L) (l02408 L)


theorem branch01522 {P : Nat → Prop} (L : Laws P) : AtRow P 190 13824 :=
  splitThree (r:=190) (h:=13824) (branch01519 L) (branch01520 L) (branch01521 L)


theorem branch01523 {P : Nat → Prop} (L : Laws P) : AtRow P 4798 41472 :=
  splitThree (r:=4798) (h:=41472) (l02436 L) (l06907 L) (l06908 L)


theorem branch01524 {P : Nat → Prop} (L : Laws P) : AtRow P 18622 41472 :=
  splitThree (r:=18622) (h:=41472) (l02439 L) (l06915 L) (l06916 L)


theorem branch01525 {P : Nat → Prop} (L : Laws P) : AtRow P 32446 41472 :=
  splitThree (r:=32446) (h:=41472) (l06904 L) (l06905 L) (l06906 L)


theorem branch01526 {P : Nat → Prop} (L : Laws P) : AtRow P 4798 13824 :=
  splitThree (r:=4798) (h:=13824) (branch01523 L) (branch01524 L) (branch01525 L)


theorem branch01527 {P : Nat → Prop} (L : Laws P) : AtRow P 9406 41472 :=
  splitThree (r:=9406) (h:=41472) (l02448 L) (l06957 L) (l06958 L)


theorem branch01528 {P : Nat → Prop} (L : Laws P) : AtRow P 23230 41472 :=
  splitThree (r:=23230) (h:=41472) (l02445 L) (l06946 L) (l06947 L)


theorem branch01529 {P : Nat → Prop} (L : Laws P) : AtRow P 37054 41472 :=
  splitThree (r:=37054) (h:=41472) (l02447 L) (l01325 L) (l06956 L)


theorem branch01530 {P : Nat → Prop} (L : Laws P) : AtRow P 9406 13824 :=
  splitThree (r:=9406) (h:=13824) (branch01527 L) (branch01528 L) (branch01529 L)


theorem branch01531 {P : Nat → Prop} (L : Laws P) : AtRow P 190 4608 :=
  splitThree (r:=190) (h:=4608) (branch01522 L) (branch01526 L) (branch01530 L)


theorem branch01532 {P : Nat → Prop} (L : Laws P) : AtRow P 2494 13824 :=
  splitThree (r:=2494) (h:=13824) (l00841 L) (l00842 L) (l00843 L)


theorem branch01533 {P : Nat → Prop} (L : Laws P) : AtRow P 7102 13824 :=
  splitThree (r:=7102) (h:=13824) (l00837 L) (l00835 L) (l00836 L)


theorem branch01534 {P : Nat → Prop} (L : Laws P) : AtRow P 11710 13824 :=
  splitThree (r:=11710) (h:=13824) (l00838 L) (l00839 L) (l00840 L)


theorem branch01535 {P : Nat → Prop} (L : Laws P) : AtRow P 2494 4608 :=
  splitThree (r:=2494) (h:=4608) (branch01532 L) (branch01533 L) (branch01534 L)


theorem branch01536 {P : Nat → Prop} (L : Laws P) : AtRow P 190 2304 :=
  splitTwo (r:=190) (h:=2304) (branch01531 L) (branch01535 L)


theorem branch01537 {P : Nat → Prop} (L : Laws P) : AtRow P 1342 41472 :=
  splitThree (r:=1342) (h:=41472) (l02430 L) (l02431 L) (l02432 L)


theorem branch01538 {P : Nat → Prop} (L : Laws P) : AtRow P 15166 124416 :=
  splitTwo (r:=15166) (h:=124416) (l09422 L) (l09423 L)


theorem branch01539 {P : Nat → Prop} (L : Laws P) : AtRow P 98110 124416 :=
  splitTwo (r:=98110) (h:=124416) (l09424 L) (l09425 L)


theorem branch01540 {P : Nat → Prop} (L : Laws P) : AtRow P 15166 41472 :=
  splitThree (r:=15166) (h:=41472) (branch01538 L) (l06909 L) (branch01539 L)


theorem branch01541 {P : Nat → Prop} (L : Laws P) : AtRow P 28990 41472 :=
  splitThree (r:=28990) (h:=41472) (l02438 L) (l06913 L) (l06914 L)


theorem branch01542 {P : Nat → Prop} (L : Laws P) : AtRow P 1342 13824 :=
  splitThree (r:=1342) (h:=13824) (branch01537 L) (branch01540 L) (branch01541 L)


theorem branch01543 {P : Nat → Prop} (L : Laws P) : AtRow P 5950 124416 :=
  splitTwo (r:=5950) (h:=124416) (l09428 L) (l09429 L)


theorem branch01544 {P : Nat → Prop} (L : Laws P) : AtRow P 5950 41472 :=
  splitThree (r:=5950) (h:=41472) (branch01543 L) (l01323 L) (l06953 L)


theorem branch01545 {P : Nat → Prop} (L : Laws P) : AtRow P 19774 41472 :=
  splitThree (r:=19774) (h:=41472) (l06959 L) (l02449 L) (l02450 L)


theorem branch01546 {P : Nat → Prop} (L : Laws P) : AtRow P 33598 41472 :=
  splitThree (r:=33598) (h:=41472) (l06950 L) (l06951 L) (l06952 L)


theorem branch01547 {P : Nat → Prop} (L : Laws P) : AtRow P 5950 13824 :=
  splitThree (r:=5950) (h:=13824) (branch01544 L) (branch01545 L) (branch01546 L)


theorem branch01548 {P : Nat → Prop} (L : Laws P) : AtRow P 10558 41472 :=
  splitThree (r:=10558) (h:=41472) (l02391 L) (l02392 L) (l02393 L)


theorem branch01549 {P : Nat → Prop} (L : Laws P) : AtRow P 24382 41472 :=
  splitThree (r:=24382) (h:=41472) (l02400 L) (l02401 L) (l02402 L)


theorem branch01550 {P : Nat → Prop} (L : Laws P) : AtRow P 38206 41472 :=
  splitThree (r:=38206) (h:=41472) (l02412 L) (l02413 L) (l02414 L)


theorem branch01551 {P : Nat → Prop} (L : Laws P) : AtRow P 10558 13824 :=
  splitThree (r:=10558) (h:=13824) (branch01548 L) (branch01549 L) (branch01550 L)


theorem branch01552 {P : Nat → Prop} (L : Laws P) : AtRow P 1342 4608 :=
  splitThree (r:=1342) (h:=4608) (branch01542 L) (branch01547 L) (branch01551 L)


theorem branch01553 {P : Nat → Prop} (L : Laws P) : AtRow P 3646 41472 :=
  splitThree (r:=3646) (h:=41472) (l02397 L) (l02398 L) (l02399 L)


theorem branch01554 {P : Nat → Prop} (L : Laws P) : AtRow P 17470 41472 :=
  splitThree (r:=17470) (h:=41472) (l02409 L) (l02410 L) (l02411 L)


theorem branch01555 {P : Nat → Prop} (L : Laws P) : AtRow P 31294 41472 :=
  splitThree (r:=31294) (h:=41472) (l02394 L) (l02395 L) (l02396 L)


theorem branch01556 {P : Nat → Prop} (L : Laws P) : AtRow P 3646 13824 :=
  splitThree (r:=3646) (h:=13824) (branch01553 L) (branch01554 L) (branch01555 L)


theorem branch01557 {P : Nat → Prop} (L : Laws P) : AtRow P 8254 41472 :=
  splitThree (r:=8254) (h:=41472) (l06911 L) (l06912 L) (l02437 L)


theorem branch01558 {P : Nat → Prop} (L : Laws P) : AtRow P 22078 41472 :=
  splitThree (r:=22078) (h:=41472) (l02433 L) (l02434 L) (l02435 L)


theorem branch01559 {P : Nat → Prop} (L : Laws P) : AtRow P 160318 746496 :=
  splitTwo (r:=160318) (h:=746496) (l11188 L) (l11189 L)


theorem branch01560 {P : Nat → Prop} (L : Laws P) : AtRow P 409150 746496 :=
  splitTwo (r:=409150) (h:=746496) (l11190 L) (l11191 L)


theorem branch01561 {P : Nat → Prop} (L : Laws P) : AtRow P 160318 248832 :=
  splitThree (r:=160318) (h:=248832) (branch01559 L) (branch01560 L) (l10151 L)


theorem branch01562 {P : Nat → Prop} (L : Laws P) : AtRow P 35902 124416 :=
  splitTwo (r:=35902) (h:=124416) (l09426 L) (branch01561 L)


theorem branch01563 {P : Nat → Prop} (L : Laws P) : AtRow P 77374 248832 :=
  splitThree (r:=77374) (h:=248832) (l10904 L) (l10905 L) (l10906 L)


theorem branch01564 {P : Nat → Prop} (L : Laws P) : AtRow P 77374 124416 :=
  splitTwo (r:=77374) (h:=124416) (branch01563 L) (l09427 L)


theorem branch01565 {P : Nat → Prop} (L : Laws P) : AtRow P 35902 41472 :=
  splitThree (r:=35902) (h:=41472) (branch01562 L) (branch01564 L) (l06910 L)


theorem branch01566 {P : Nat → Prop} (L : Laws P) : AtRow P 8254 13824 :=
  splitThree (r:=8254) (h:=13824) (branch01557 L) (branch01558 L) (branch01565 L)


theorem branch01567 {P : Nat → Prop} (L : Laws P) : AtRow P 12862 41472 :=
  splitThree (r:=12862) (h:=41472) (l06948 L) (l06949 L) (l02446 L)


theorem branch01568 {P : Nat → Prop} (L : Laws P) : AtRow P 26686 41472 :=
  splitThree (r:=26686) (h:=41472) (l06954 L) (l06955 L) (l01324 L)


theorem branch01569 {P : Nat → Prop} (L : Laws P) : AtRow P 40510 41472 :=
  splitThree (r:=40510) (h:=41472) (l02451 L) (l06960 L) (l02452 L)


theorem branch01570 {P : Nat → Prop} (L : Laws P) : AtRow P 12862 13824 :=
  splitThree (r:=12862) (h:=13824) (branch01567 L) (branch01568 L) (branch01569 L)


theorem branch01571 {P : Nat → Prop} (L : Laws P) : AtRow P 3646 4608 :=
  splitThree (r:=3646) (h:=4608) (branch01556 L) (branch01566 L) (branch01570 L)


theorem branch01572 {P : Nat → Prop} (L : Laws P) : AtRow P 1342 2304 :=
  splitTwo (r:=1342) (h:=2304) (branch01552 L) (branch01571 L)


theorem branch01573 {P : Nat → Prop} (L : Laws P) : AtRow P 190 1152 :=
  splitTwo (r:=190) (h:=1152) (branch01536 L) (branch01572 L)


theorem branch01574 {P : Nat → Prop} (L : Laws P) : AtRow P 766 41472 :=
  splitThree (r:=766) (h:=41472) (l01321 L) (l06932 L) (l06933 L)


theorem branch01575 {P : Nat → Prop} (L : Laws P) : AtRow P 14590 41472 :=
  splitThree (r:=14590) (h:=41472) (l06936 L) (l02443 L) (l06937 L)


theorem branch01576 {P : Nat → Prop} (L : Laws P) : AtRow P 28414 41472 :=
  splitThree (r:=28414) (h:=41472) (l06943 L) (l06944 L) (l06945 L)


theorem branch01577 {P : Nat → Prop} (L : Laws P) : AtRow P 766 13824 :=
  splitThree (r:=766) (h:=13824) (branch01574 L) (branch01575 L) (branch01576 L)


theorem branch01578 {P : Nat → Prop} (L : Laws P) : AtRow P 5374 41472 :=
  splitThree (r:=5374) (h:=41472) (l02419 L) (l02420 L) (l02421 L)


theorem branch01579 {P : Nat → Prop} (L : Laws P) : AtRow P 19198 41472 :=
  splitThree (r:=19198) (h:=41472) (l02425 L) (l06903 L) (l02426 L)


theorem branch01580 {P : Nat → Prop} (L : Laws P) : AtRow P 33022 41472 :=
  splitThree (r:=33022) (h:=41472) (l06901 L) (l06902 L) (l02418 L)


theorem branch01581 {P : Nat → Prop} (L : Laws P) : AtRow P 5374 13824 :=
  splitThree (r:=5374) (h:=13824) (branch01578 L) (branch01579 L) (branch01580 L)


theorem branch01582 {P : Nat → Prop} (L : Laws P) : AtRow P 9982 41472 :=
  splitThree (r:=9982) (h:=41472) (l06926 L) (l06927 L) (l06928 L)


theorem branch01583 {P : Nat → Prop} (L : Laws P) : AtRow P 23806 41472 :=
  splitThree (r:=23806) (h:=41472) (l06919 L) (l06920 L) (l02441 L)


theorem branch01584 {P : Nat → Prop} (L : Laws P) : AtRow P 37630 41472 :=
  splitThree (r:=37630) (h:=41472) (l02442 L) (l06924 L) (l06925 L)


theorem branch01585 {P : Nat → Prop} (L : Laws P) : AtRow P 9982 13824 :=
  splitThree (r:=9982) (h:=13824) (branch01582 L) (branch01583 L) (branch01584 L)


theorem branch01586 {P : Nat → Prop} (L : Laws P) : AtRow P 766 4608 :=
  splitThree (r:=766) (h:=4608) (branch01577 L) (branch01581 L) (branch01585 L)


theorem branch01587 {P : Nat → Prop} (L : Laws P) : AtRow P 3070 41472 :=
  splitThree (r:=3070) (h:=41472) (l02440 L) (l06917 L) (l06918 L)


theorem branch01588 {P : Nat → Prop} (L : Laws P) : AtRow P 16894 41472 :=
  splitThree (r:=16894) (h:=41472) (l06921 L) (l06922 L) (l06923 L)


theorem branch01589 {P : Nat → Prop} (L : Laws P) : AtRow P 30718 41472 :=
  splitThree (r:=30718) (h:=41472) (l06929 L) (l06930 L) (l06931 L)


theorem branch01590 {P : Nat → Prop} (L : Laws P) : AtRow P 3070 13824 :=
  splitThree (r:=3070) (h:=13824) (branch01587 L) (branch01588 L) (branch01589 L)


theorem branch01591 {P : Nat → Prop} (L : Laws P) : AtRow P 7678 41472 :=
  splitThree (r:=7678) (h:=41472) (l06940 L) (l06941 L) (l06942 L)


theorem branch01592 {P : Nat → Prop} (L : Laws P) : AtRow P 21502 41472 :=
  splitThree (r:=21502) (h:=41472) (l06934 L) (l01322 L) (l06935 L)


theorem branch01593 {P : Nat → Prop} (L : Laws P) : AtRow P 35326 41472 :=
  splitThree (r:=35326) (h:=41472) (l06938 L) (l06939 L) (l02444 L)


theorem branch01594 {P : Nat → Prop} (L : Laws P) : AtRow P 7678 13824 :=
  splitThree (r:=7678) (h:=13824) (branch01591 L) (branch01592 L) (branch01593 L)


theorem branch01595 {P : Nat → Prop} (L : Laws P) : AtRow P 12286 41472 :=
  splitThree (r:=12286) (h:=41472) (l02415 L) (l02416 L) (l02417 L)


theorem branch01596 {P : Nat → Prop} (L : Laws P) : AtRow P 26110 41472 :=
  splitThree (r:=26110) (h:=41472) (l02422 L) (l02423 L) (l02424 L)


theorem branch01597 {P : Nat → Prop} (L : Laws P) : AtRow P 39934 41472 :=
  splitThree (r:=39934) (h:=41472) (l02427 L) (l02428 L) (l02429 L)


theorem branch01598 {P : Nat → Prop} (L : Laws P) : AtRow P 12286 13824 :=
  splitThree (r:=12286) (h:=13824) (branch01595 L) (branch01596 L) (branch01597 L)


theorem branch01599 {P : Nat → Prop} (L : Laws P) : AtRow P 3070 4608 :=
  splitThree (r:=3070) (h:=4608) (branch01590 L) (branch01594 L) (branch01598 L)


theorem branch01600 {P : Nat → Prop} (L : Laws P) : AtRow P 766 2304 :=
  splitTwo (r:=766) (h:=2304) (branch01586 L) (branch01599 L)


theorem branch01601 {P : Nat → Prop} (L : Laws P) : AtRow P 1918 6912 :=
  splitThree (r:=1918) (h:=6912) (l00412 L) (l00414 L) (l00413 L)


theorem branch01602 {P : Nat → Prop} (L : Laws P) : AtRow P 4222 6912 :=
  splitThree (r:=4222) (h:=6912) (l00419 L) (l00418 L) (l00420 L)


theorem branch01603 {P : Nat → Prop} (L : Laws P) : AtRow P 6526 6912 :=
  splitThree (r:=6526) (h:=6912) (l00416 L) (l00415 L) (l00417 L)


theorem branch01604 {P : Nat → Prop} (L : Laws P) : AtRow P 1918 2304 :=
  splitThree (r:=1918) (h:=2304) (branch01601 L) (branch01602 L) (branch01603 L)


theorem branch01605 {P : Nat → Prop} (L : Laws P) : AtRow P 766 1152 :=
  splitTwo (r:=766) (h:=1152) (branch01600 L) (branch01604 L)


theorem branch01606 {P : Nat → Prop} (L : Laws P) : AtRow P 190 576 :=
  splitTwo (r:=190) (h:=576) (branch01573 L) (branch01605 L)


theorem branch01607 {P : Nat → Prop} (L : Laws P) : AtRow P 478 576 :=
  splitThree (r:=478) (h:=576) (l00058 L) (l00057 L) (l00059 L)


theorem branch01608 {P : Nat → Prop} (L : Laws P) : AtRow P 190 288 :=
  splitTwo (r:=190) (h:=288) (branch01606 L) (branch01607 L)


theorem branch01609 {P : Nat → Prop} (L : Laws P) : AtRow P 46 144 :=
  splitTwo (r:=46) (h:=144) (l00022 L) (branch01608 L)


theorem branch01610 {P : Nat → Prop} (L : Laws P) : AtRow P 118 576 :=
  splitThree (r:=118) (h:=576) (l00060 L) (l00062 L) (l00061 L)


theorem branch01611 {P : Nat → Prop} (L : Laws P) : AtRow P 406 13824 :=
  splitThree (r:=406) (h:=13824) (l00848 L) (l00850 L) (l00853 L)


theorem branch01612 {P : Nat → Prop} (L : Laws P) : AtRow P 5014 13824 :=
  splitThree (r:=5014) (h:=13824) (l00855 L) (l00856 L) (l00854 L)


theorem branch01613 {P : Nat → Prop} (L : Laws P) : AtRow P 9622 13824 :=
  splitThree (r:=9622) (h:=13824) (l00847 L) (l00845 L) (l00846 L)


theorem branch01614 {P : Nat → Prop} (L : Laws P) : AtRow P 406 4608 :=
  splitThree (r:=406) (h:=4608) (branch01611 L) (branch01612 L) (branch01613 L)


theorem branch01615 {P : Nat → Prop} (L : Laws P) : AtRow P 16534 41472 :=
  splitThree (r:=16534) (h:=41472) (l06981 L) (l06982 L) (l06983 L)


theorem branch01616 {P : Nat → Prop} (L : Laws P) : AtRow P 30358 41472 :=
  splitThree (r:=30358) (h:=41472) (l06984 L) (l06985 L) (l06986 L)


theorem branch01617 {P : Nat → Prop} (L : Laws P) : AtRow P 2710 13824 :=
  splitThree (r:=2710) (h:=13824) (l00844 L) (branch01615 L) (branch01616 L)


theorem branch01618 {P : Nat → Prop} (L : Laws P) : AtRow P 7318 13824 :=
  splitThree (r:=7318) (h:=13824) (l00852 L) (l00849 L) (l00851 L)


theorem branch01619 {P : Nat → Prop} (L : Laws P) : AtRow P 11926 41472 :=
  splitThree (r:=11926) (h:=41472) (l06997 L) (l02485 L) (l06998 L)


theorem branch01620 {P : Nat → Prop} (L : Laws P) : AtRow P 25750 41472 :=
  splitThree (r:=25750) (h:=41472) (l02486 L) (l02487 L) (l02488 L)


theorem branch01621 {P : Nat → Prop} (L : Laws P) : AtRow P 39574 41472 :=
  splitThree (r:=39574) (h:=41472) (l07008 L) (l07009 L) (l07010 L)


theorem branch01622 {P : Nat → Prop} (L : Laws P) : AtRow P 11926 13824 :=
  splitThree (r:=11926) (h:=13824) (branch01619 L) (branch01620 L) (branch01621 L)


theorem branch01623 {P : Nat → Prop} (L : Laws P) : AtRow P 2710 4608 :=
  splitThree (r:=2710) (h:=4608) (branch01617 L) (branch01618 L) (branch01622 L)


theorem branch01624 {P : Nat → Prop} (L : Laws P) : AtRow P 406 2304 :=
  splitTwo (r:=406) (h:=2304) (branch01614 L) (branch01623 L)


theorem branch01625 {P : Nat → Prop} (L : Laws P) : AtRow P 1558 41472 :=
  splitThree (r:=1558) (h:=41472) (l02479 L) (l02480 L) (l02481 L)


theorem branch01626 {P : Nat → Prop} (L : Laws P) : AtRow P 15382 41472 :=
  splitThree (r:=15382) (h:=41472) (l02489 L) (l06999 L) (l07000 L)


theorem branch01627 {P : Nat → Prop} (L : Laws P) : AtRow P 29206 41472 :=
  splitThree (r:=29206) (h:=41472) (l07006 L) (l02491 L) (l07007 L)


theorem branch01628 {P : Nat → Prop} (L : Laws P) : AtRow P 1558 13824 :=
  splitThree (r:=1558) (h:=13824) (branch01625 L) (branch01626 L) (branch01627 L)


theorem branch01629 {P : Nat → Prop} (L : Laws P) : AtRow P 6166 41472 :=
  splitThree (r:=6166) (h:=41472) (l06975 L) (l06976 L) (l06977 L)


theorem branch01630 {P : Nat → Prop} (L : Laws P) : AtRow P 19990 41472 :=
  splitThree (r:=19990) (h:=41472) (l06987 L) (l06988 L) (l06989 L)


theorem branch01631 {P : Nat → Prop} (L : Laws P) : AtRow P 33814 41472 :=
  splitThree (r:=33814) (h:=41472) (l01327 L) (l06973 L) (l06974 L)


theorem branch01632 {P : Nat → Prop} (L : Laws P) : AtRow P 6166 13824 :=
  splitThree (r:=6166) (h:=13824) (branch01629 L) (branch01630 L) (branch01631 L)


theorem branch01633 {P : Nat → Prop} (L : Laws P) : AtRow P 10774 41472 :=
  splitThree (r:=10774) (h:=41472) (l02453 L) (l02454 L) (l06993 L)


theorem branch01634 {P : Nat → Prop} (L : Laws P) : AtRow P 24598 41472 :=
  splitThree (r:=24598) (h:=41472) (l02459 L) (l02460 L) (l02461 L)


theorem branch01635 {P : Nat → Prop} (L : Laws P) : AtRow P 38422 41472 :=
  splitThree (r:=38422) (h:=41472) (l02465 L) (l02466 L) (l02467 L)


theorem branch01636 {P : Nat → Prop} (L : Laws P) : AtRow P 10774 13824 :=
  splitThree (r:=10774) (h:=13824) (branch01633 L) (branch01634 L) (branch01635 L)


theorem branch01637 {P : Nat → Prop} (L : Laws P) : AtRow P 1558 4608 :=
  splitThree (r:=1558) (h:=4608) (branch01628 L) (branch01632 L) (branch01636 L)


theorem branch01638 {P : Nat → Prop} (L : Laws P) : AtRow P 3862 41472 :=
  splitThree (r:=3862) (h:=41472) (l06994 L) (l06995 L) (l02458 L)


theorem branch01639 {P : Nat → Prop} (L : Laws P) : AtRow P 17686 41472 :=
  splitThree (r:=17686) (h:=41472) (l02462 L) (l02463 L) (l02464 L)


theorem branch01640 {P : Nat → Prop} (L : Laws P) : AtRow P 31510 41472 :=
  splitThree (r:=31510) (h:=41472) (l02455 L) (l02456 L) (l02457 L)


theorem branch01641 {P : Nat → Prop} (L : Laws P) : AtRow P 3862 13824 :=
  splitThree (r:=3862) (h:=13824) (branch01638 L) (branch01639 L) (branch01640 L)


theorem branch01642 {P : Nat → Prop} (L : Laws P) : AtRow P 8470 41472 :=
  splitThree (r:=8470) (h:=41472) (l07003 L) (l07004 L) (l07005 L)


theorem branch01643 {P : Nat → Prop} (L : Laws P) : AtRow P 22294 41472 :=
  splitThree (r:=22294) (h:=41472) (l02482 L) (l02483 L) (l02484 L)


theorem branch01644 {P : Nat → Prop} (L : Laws P) : AtRow P 36118 41472 :=
  splitThree (r:=36118) (h:=41472) (l07001 L) (l02490 L) (l07002 L)


theorem branch01645 {P : Nat → Prop} (L : Laws P) : AtRow P 8470 13824 :=
  splitThree (r:=8470) (h:=13824) (branch01642 L) (branch01643 L) (branch01644 L)


theorem branch01646 {P : Nat → Prop} (L : Laws P) : AtRow P 13078 41472 :=
  splitThree (r:=13078) (h:=41472) (l06971 L) (l06972 L) (l01326 L)


theorem branch01647 {P : Nat → Prop} (L : Laws P) : AtRow P 26902 41472 :=
  splitThree (r:=26902) (h:=41472) (l06978 L) (l06979 L) (l06980 L)


theorem branch01648 {P : Nat → Prop} (L : Laws P) : AtRow P 40726 41472 :=
  splitThree (r:=40726) (h:=41472) (l06990 L) (l06991 L) (l06992 L)


theorem branch01649 {P : Nat → Prop} (L : Laws P) : AtRow P 13078 13824 :=
  splitThree (r:=13078) (h:=13824) (branch01646 L) (branch01647 L) (branch01648 L)


theorem branch01650 {P : Nat → Prop} (L : Laws P) : AtRow P 3862 4608 :=
  splitThree (r:=3862) (h:=4608) (branch01641 L) (branch01645 L) (branch01649 L)


theorem branch01651 {P : Nat → Prop} (L : Laws P) : AtRow P 1558 2304 :=
  splitTwo (r:=1558) (h:=2304) (branch01637 L) (branch01650 L)


theorem branch01652 {P : Nat → Prop} (L : Laws P) : AtRow P 406 1152 :=
  splitTwo (r:=406) (h:=1152) (branch01624 L) (branch01651 L)


theorem branch01653 {P : Nat → Prop} (L : Laws P) : AtRow P 982 41472 :=
  splitThree (r:=982) (h:=41472) (l06961 L) (l06962 L) (l06963 L)


theorem branch01654 {P : Nat → Prop} (L : Laws P) : AtRow P 21718 41472 :=
  splitThree (r:=21718) (h:=41472) (l06964 L) (l06965 L) (l06966 L)


theorem branch01655 {P : Nat → Prop} (L : Laws P) : AtRow P 982 20736 :=
  splitTwo (r:=982) (h:=20736) (branch01653 L) (branch01654 L)


theorem branch01656 {P : Nat → Prop} (L : Laws P) : AtRow P 14806 41472 :=
  splitThree (r:=14806) (h:=41472) (l06967 L) (l06968 L) (l06969 L)


theorem branch01657 {P : Nat → Prop} (L : Laws P) : AtRow P 325846 746496 :=
  splitTwo (r:=325846) (h:=746496) (l11192 L) (l11193 L)


theorem branch01658 {P : Nat → Prop} (L : Laws P) : AtRow P 574678 746496 :=
  splitTwo (r:=574678) (h:=746496) (l11194 L) (l11195 L)


theorem branch01659 {P : Nat → Prop} (L : Laws P) : AtRow P 77014 248832 :=
  splitThree (r:=77014) (h:=248832) (l10152 L) (branch01657 L) (branch01658 L)


theorem branch01660 {P : Nat → Prop} (L : Laws P) : AtRow P 77014 124416 :=
  splitTwo (r:=77014) (h:=124416) (branch01659 L) (l09430 L)


theorem branch01661 {P : Nat → Prop} (L : Laws P) : AtRow P 242902 248832 :=
  splitThree (r:=242902) (h:=248832) (l10907 L) (l10908 L) (l10153 L)


theorem branch01662 {P : Nat → Prop} (L : Laws P) : AtRow P 118486 124416 :=
  splitTwo (r:=118486) (h:=124416) (l09431 L) (branch01661 L)


theorem branch01663 {P : Nat → Prop} (L : Laws P) : AtRow P 35542 41472 :=
  splitThree (r:=35542) (h:=41472) (l06970 L) (branch01660 L) (branch01662 L)


theorem branch01664 {P : Nat → Prop} (L : Laws P) : AtRow P 14806 20736 :=
  splitTwo (r:=14806) (h:=20736) (branch01656 L) (branch01663 L)


theorem branch01665 {P : Nat → Prop} (L : Laws P) : AtRow P 982 6912 :=
  splitThree (r:=982) (h:=6912) (branch01655 L) (l00423 L) (branch01664 L)


theorem branch01666 {P : Nat → Prop} (L : Laws P) : AtRow P 4438 6912 :=
  splitThree (r:=4438) (h:=6912) (l00422 L) (l00421 L) (l00424 L)


theorem branch01667 {P : Nat → Prop} (L : Laws P) : AtRow P 982 3456 :=
  splitTwo (r:=982) (h:=3456) (branch01665 L) (branch01666 L)


theorem branch01668 {P : Nat → Prop} (L : Laws P) : AtRow P 12502 41472 :=
  splitThree (r:=12502) (h:=41472) (l02468 L) (l02469 L) (l02470 L)


theorem branch01669 {P : Nat → Prop} (L : Laws P) : AtRow P 33238 41472 :=
  splitThree (r:=33238) (h:=41472) (l02471 L) (l02472 L) (l02473 L)


theorem branch01670 {P : Nat → Prop} (L : Laws P) : AtRow P 12502 20736 :=
  splitTwo (r:=12502) (h:=20736) (branch01668 L) (branch01669 L)


theorem branch01671 {P : Nat → Prop} (L : Laws P) : AtRow P 2134 10368 :=
  splitTwo (r:=2134) (h:=10368) (l00425 L) (branch01670 L)


theorem branch01672 {P : Nat → Prop} (L : Laws P) : AtRow P 5590 41472 :=
  splitThree (r:=5590) (h:=41472) (l02474 L) (l06996 L) (l02475 L)


theorem branch01673 {P : Nat → Prop} (L : Laws P) : AtRow P 26326 41472 :=
  splitThree (r:=26326) (h:=41472) (l02476 L) (l02477 L) (l02478 L)


theorem branch01674 {P : Nat → Prop} (L : Laws P) : AtRow P 5590 20736 :=
  splitTwo (r:=5590) (h:=20736) (branch01672 L) (branch01673 L)


theorem branch01675 {P : Nat → Prop} (L : Laws P) : AtRow P 5590 10368 :=
  splitTwo (r:=5590) (h:=10368) (branch01674 L) (l00426 L)


theorem branch01676 {P : Nat → Prop} (L : Laws P) : AtRow P 2134 3456 :=
  splitThree (r:=2134) (h:=3456) (branch01671 L) (branch01675 L) (l00286 L)


theorem branch01677 {P : Nat → Prop} (L : Laws P) : AtRow P 3286 41472 :=
  splitThree (r:=3286) (h:=41472) (l02492 L) (l02493 L) (l02494 L)


theorem branch01678 {P : Nat → Prop} (L : Laws P) : AtRow P 17110 41472 :=
  splitThree (r:=17110) (h:=41472) (l02496 L) (l02497 L) (l02498 L)


theorem branch01679 {P : Nat → Prop} (L : Laws P) : AtRow P 30934 41472 :=
  splitThree (r:=30934) (h:=41472) (l02504 L) (l02505 L) (l02506 L)


theorem branch01680 {P : Nat → Prop} (L : Laws P) : AtRow P 3286 13824 :=
  splitThree (r:=3286) (h:=13824) (branch01677 L) (branch01678 L) (branch01679 L)


theorem branch01681 {P : Nat → Prop} (L : Laws P) : AtRow P 10198 41472 :=
  splitThree (r:=10198) (h:=41472) (l02501 L) (l02502 L) (l02503 L)


theorem branch01682 {P : Nat → Prop} (L : Laws P) : AtRow P 24022 41472 :=
  splitThree (r:=24022) (h:=41472) (l02495 L) (l07011 L) (l07012 L)


theorem branch01683 {P : Nat → Prop} (L : Laws P) : AtRow P 37846 41472 :=
  splitThree (r:=37846) (h:=41472) (l02499 L) (l07013 L) (l02500 L)


theorem branch01684 {P : Nat → Prop} (L : Laws P) : AtRow P 10198 13824 :=
  splitThree (r:=10198) (h:=13824) (branch01681 L) (branch01682 L) (branch01683 L)


theorem branch01685 {P : Nat → Prop} (L : Laws P) : AtRow P 3286 6912 :=
  splitTwo (r:=3286) (h:=6912) (branch01680 L) (branch01684 L)


theorem branch01686 {P : Nat → Prop} (L : Laws P) : AtRow P 6742 6912 :=
  splitThree (r:=6742) (h:=6912) (l00428 L) (l00427 L) (l00429 L)


theorem branch01687 {P : Nat → Prop} (L : Laws P) : AtRow P 3286 3456 :=
  splitTwo (r:=3286) (h:=3456) (branch01685 L) (branch01686 L)


theorem branch01688 {P : Nat → Prop} (L : Laws P) : AtRow P 982 1152 :=
  splitThree (r:=982) (h:=1152) (branch01667 L) (branch01676 L) (branch01687 L)


theorem branch01689 {P : Nat → Prop} (L : Laws P) : AtRow P 406 576 :=
  splitTwo (r:=406) (h:=576) (branch01652 L) (branch01688 L)


theorem branch01690 {P : Nat → Prop} (L : Laws P) : AtRow P 118 288 :=
  splitTwo (r:=118) (h:=288) (branch01610 L) (branch01689 L)


theorem branch01691 {P : Nat → Prop} (L : Laws P) : AtRow P 262 41472 :=
  splitThree (r:=262) (h:=41472) (l07014 L) (l07015 L) (l07016 L)


theorem branch01692 {P : Nat → Prop} (L : Laws P) : AtRow P 14086 41472 :=
  splitThree (r:=14086) (h:=41472) (l07019 L) (l07020 L) (l02508 L)


theorem branch01693 {P : Nat → Prop} (L : Laws P) : AtRow P 27910 41472 :=
  splitThree (r:=27910) (h:=41472) (l02513 L) (l07023 L) (l02514 L)


theorem branch01694 {P : Nat → Prop} (L : Laws P) : AtRow P 262 13824 :=
  splitThree (r:=262) (h:=13824) (branch01691 L) (branch01692 L) (branch01693 L)


theorem branch01695 {P : Nat → Prop} (L : Laws P) : AtRow P 4870 41472 :=
  splitThree (r:=4870) (h:=41472) (l02565 L) (l02566 L) (l02567 L)


theorem branch01696 {P : Nat → Prop} (L : Laws P) : AtRow P 18694 41472 :=
  splitThree (r:=18694) (h:=41472) (l07045 L) (l07046 L) (l02571 L)


theorem branch01697 {P : Nat → Prop} (L : Laws P) : AtRow P 32518 41472 :=
  splitThree (r:=32518) (h:=41472) (l02563 L) (l02564 L) (l01332 L)


theorem branch01698 {P : Nat → Prop} (L : Laws P) : AtRow P 4870 13824 :=
  splitThree (r:=4870) (h:=13824) (branch01695 L) (branch01696 L) (branch01697 L)


theorem branch01699 {P : Nat → Prop} (L : Laws P) : AtRow P 9478 41472 :=
  splitThree (r:=9478) (h:=41472) (l07081 L) (l07082 L) (l02600 L)


theorem branch01700 {P : Nat → Prop} (L : Laws P) : AtRow P 23302 41472 :=
  splitThree (r:=23302) (h:=41472) (l07073 L) (l07074 L) (l02599 L)


theorem branch01701 {P : Nat → Prop} (L : Laws P) : AtRow P 37126 41472 :=
  splitThree (r:=37126) (h:=41472) (l07078 L) (l07079 L) (l07080 L)


theorem branch01702 {P : Nat → Prop} (L : Laws P) : AtRow P 9478 13824 :=
  splitThree (r:=9478) (h:=13824) (branch01699 L) (branch01700 L) (branch01701 L)


theorem branch01703 {P : Nat → Prop} (L : Laws P) : AtRow P 262 4608 :=
  splitThree (r:=262) (h:=4608) (branch01694 L) (branch01698 L) (branch01702 L)


theorem branch01704 {P : Nat → Prop} (L : Laws P) : AtRow P 2566 41472 :=
  splitThree (r:=2566) (h:=41472) (l01336 L) (l02598 L) (l07072 L)


theorem branch01705 {P : Nat → Prop} (L : Laws P) : AtRow P 16390 41472 :=
  splitThree (r:=16390) (h:=41472) (l07075 L) (l07076 L) (l07077 L)


theorem branch01706 {P : Nat → Prop} (L : Laws P) : AtRow P 30214 41472 :=
  splitThree (r:=30214) (h:=41472) (l02601 L) (l02602 L) (l02603 L)


theorem branch01707 {P : Nat → Prop} (L : Laws P) : AtRow P 2566 13824 :=
  splitThree (r:=2566) (h:=13824) (branch01704 L) (branch01705 L) (branch01706 L)


theorem branch01708 {P : Nat → Prop} (L : Laws P) : AtRow P 7174 41472 :=
  splitThree (r:=7174) (h:=41472) (l07022 L) (l02511 L) (l02512 L)


theorem branch01709 {P : Nat → Prop} (L : Laws P) : AtRow P 20998 41472 :=
  splitThree (r:=20998) (h:=41472) (l07017 L) (l02507 L) (l07018 L)


theorem branch01710 {P : Nat → Prop} (L : Laws P) : AtRow P 34822 41472 :=
  splitThree (r:=34822) (h:=41472) (l02509 L) (l07021 L) (l02510 L)


theorem branch01711 {P : Nat → Prop} (L : Laws P) : AtRow P 7174 13824 :=
  splitThree (r:=7174) (h:=13824) (branch01708 L) (branch01709 L) (branch01710 L)


theorem branch01712 {P : Nat → Prop} (L : Laws P) : AtRow P 11782 41472 :=
  splitThree (r:=11782) (h:=41472) (l02561 L) (l01331 L) (l02562 L)


theorem branch01713 {P : Nat → Prop} (L : Laws P) : AtRow P 25606 41472 :=
  splitThree (r:=25606) (h:=41472) (l02568 L) (l02569 L) (l02570 L)


theorem branch01714 {P : Nat → Prop} (L : Laws P) : AtRow P 39430 41472 :=
  splitThree (r:=39430) (h:=41472) (l02572 L) (l07047 L) (l07048 L)


theorem branch01715 {P : Nat → Prop} (L : Laws P) : AtRow P 11782 13824 :=
  splitThree (r:=11782) (h:=13824) (branch01712 L) (branch01713 L) (branch01714 L)


theorem branch01716 {P : Nat → Prop} (L : Laws P) : AtRow P 2566 4608 :=
  splitThree (r:=2566) (h:=4608) (branch01707 L) (branch01711 L) (branch01715 L)


theorem branch01717 {P : Nat → Prop} (L : Laws P) : AtRow P 262 2304 :=
  splitTwo (r:=262) (h:=2304) (branch01703 L) (branch01716 L)


theorem branch01718 {P : Nat → Prop} (L : Laws P) : AtRow P 1414 6912 :=
  splitThree (r:=1414) (h:=6912) (l00433 L) (l00435 L) (l00434 L)


theorem branch01719 {P : Nat → Prop} (L : Laws P) : AtRow P 3718 6912 :=
  splitThree (r:=3718) (h:=6912) (l00431 L) (l00430 L) (l00432 L)


theorem branch01720 {P : Nat → Prop} (L : Laws P) : AtRow P 6022 6912 :=
  splitThree (r:=6022) (h:=6912) (l00437 L) (l00436 L) (l00438 L)


theorem branch01721 {P : Nat → Prop} (L : Laws P) : AtRow P 1414 2304 :=
  splitThree (r:=1414) (h:=2304) (branch01718 L) (branch01719 L) (branch01720 L)


theorem branch01722 {P : Nat → Prop} (L : Laws P) : AtRow P 262 1152 :=
  splitTwo (r:=262) (h:=1152) (branch01717 L) (branch01721 L)


theorem branch01723 {P : Nat → Prop} (L : Laws P) : AtRow P 838 41472 :=
  splitThree (r:=838) (h:=41472) (l07058 L) (l07059 L) (l07060 L)


theorem branch01724 {P : Nat → Prop} (L : Laws P) : AtRow P 222022 248832 :=
  splitThree (r:=222022) (h:=248832) (l10918 L) (l10173 L) (l10174 L)


theorem branch01725 {P : Nat → Prop} (L : Laws P) : AtRow P 97606 124416 :=
  splitTwo (r:=97606) (h:=124416) (l09447 L) (branch01724 L)


theorem branch01726 {P : Nat → Prop} (L : Laws P) : AtRow P 14662 41472 :=
  splitThree (r:=14662) (h:=41472) (l02592 L) (l02593 L) (branch01725 L)


theorem branch01727 {P : Nat → Prop} (L : Laws P) : AtRow P 28486 41472 :=
  splitThree (r:=28486) (h:=41472) (l02594 L) (l02595 L) (l07069 L)


theorem branch01728 {P : Nat → Prop} (L : Laws P) : AtRow P 838 13824 :=
  splitThree (r:=838) (h:=13824) (branch01723 L) (branch01726 L) (branch01727 L)


theorem branch01729 {P : Nat → Prop} (L : Laws P) : AtRow P 129862 248832 :=
  splitThree (r:=129862) (h:=248832) (l10909 L) (l10910 L) (l10154 L)


theorem branch01730 {P : Nat → Prop} (L : Laws P) : AtRow P 5446 124416 :=
  splitTwo (r:=5446) (h:=124416) (l09432 L) (branch01729 L)


theorem branch01731 {P : Nat → Prop} (L : Laws P) : AtRow P 46918 248832 :=
  splitThree (r:=46918) (h:=248832) (l10155 L) (l10156 L) (l10157 L)


theorem branch01732 {P : Nat → Prop} (L : Laws P) : AtRow P 46918 124416 :=
  splitTwo (r:=46918) (h:=124416) (branch01731 L) (l09433 L)


theorem branch01733 {P : Nat → Prop} (L : Laws P) : AtRow P 5446 41472 :=
  splitThree (r:=5446) (h:=41472) (branch01730 L) (branch01732 L) (l07027 L)


theorem branch01734 {P : Nat → Prop} (L : Laws P) : AtRow P 19270 41472 :=
  splitThree (r:=19270) (h:=41472) (l02527 L) (l02528 L) (l02529 L)


theorem branch01735 {P : Nat → Prop} (L : Laws P) : AtRow P 33094 41472 :=
  splitThree (r:=33094) (h:=41472) (l02519 L) (l02520 L) (l07026 L)


theorem branch01736 {P : Nat → Prop} (L : Laws P) : AtRow P 5446 13824 :=
  splitThree (r:=5446) (h:=13824) (branch01733 L) (branch01734 L) (branch01735 L)


theorem branch01737 {P : Nat → Prop} (L : Laws P) : AtRow P 10054 41472 :=
  splitThree (r:=10054) (h:=41472) (l02587 L) (l02588 L) (l02589 L)


theorem branch01738 {P : Nat → Prop} (L : Laws P) : AtRow P 23878 41472 :=
  splitThree (r:=23878) (h:=41472) (l02573 L) (l02574 L) (l07049 L)


theorem branch01739 {P : Nat → Prop} (L : Laws P) : AtRow P 37702 41472 :=
  splitThree (r:=37702) (h:=41472) (l01333 L) (l02585 L) (l02586 L)


theorem branch01740 {P : Nat → Prop} (L : Laws P) : AtRow P 10054 13824 :=
  splitThree (r:=10054) (h:=13824) (branch01737 L) (branch01738 L) (branch01739 L)


theorem branch01741 {P : Nat → Prop} (L : Laws P) : AtRow P 838 4608 :=
  splitThree (r:=838) (h:=4608) (branch01728 L) (branch01736 L) (branch01740 L)


theorem branch01742 {P : Nat → Prop} (L : Laws P) : AtRow P 3142 13824 :=
  splitThree (r:=3142) (h:=13824) (l00866 L) (l00867 L) (l00868 L)


theorem branch01743 {P : Nat → Prop} (L : Laws P) : AtRow P 7750 13824 :=
  splitThree (r:=7750) (h:=13824) (l00871 L) (l00869 L) (l00870 L)


theorem branch01744 {P : Nat → Prop} (L : Laws P) : AtRow P 12358 13824 :=
  splitThree (r:=12358) (h:=13824) (l00857 L) (l00858 L) (l00859 L)


theorem branch01745 {P : Nat → Prop} (L : Laws P) : AtRow P 3142 4608 :=
  splitThree (r:=3142) (h:=4608) (branch01742 L) (branch01743 L) (branch01744 L)


theorem branch01746 {P : Nat → Prop} (L : Laws P) : AtRow P 838 2304 :=
  splitTwo (r:=838) (h:=2304) (branch01741 L) (branch01745 L)


theorem branch01747 {P : Nat → Prop} (L : Laws P) : AtRow P 1990 41472 :=
  splitThree (r:=1990) (h:=41472) (l02515 L) (l02516 L) (l07024 L)


theorem branch01748 {P : Nat → Prop} (L : Laws P) : AtRow P 15814 41472 :=
  splitThree (r:=15814) (h:=41472) (l02521 L) (l07028 L) (l07029 L)


theorem branch01749 {P : Nat → Prop} (L : Laws P) : AtRow P 29638 248832 :=
  splitThree (r:=29638) (h:=248832) (l10912 L) (l10160 L) (l10161 L)


theorem branch01750 {P : Nat → Prop} (L : Laws P) : AtRow P 154054 248832 :=
  splitThree (r:=154054) (h:=248832) (l10162 L) (l10913 L) (l10163 L)


theorem branch01751 {P : Nat → Prop} (L : Laws P) : AtRow P 29638 124416 :=
  splitTwo (r:=29638) (h:=124416) (branch01749 L) (branch01750 L)


theorem branch01752 {P : Nat → Prop} (L : Laws P) : AtRow P 29638 41472 :=
  splitThree (r:=29638) (h:=41472) (branch01751 L) (l02525 L) (l02526 L)


theorem branch01753 {P : Nat → Prop} (L : Laws P) : AtRow P 1990 13824 :=
  splitThree (r:=1990) (h:=13824) (branch01747 L) (branch01748 L) (branch01752 L)


theorem branch01754 {P : Nat → Prop} (L : Laws P) : AtRow P 6598 41472 :=
  splitThree (r:=6598) (h:=41472) (l02579 L) (l02580 L) (l02581 L)


theorem branch01755 {P : Nat → Prop} (L : Laws P) : AtRow P 20422 41472 :=
  splitThree (r:=20422) (h:=41472) (l07052 L) (l07053 L) (l07054 L)


theorem branch01756 {P : Nat → Prop} (L : Laws P) : AtRow P 34246 41472 :=
  splitThree (r:=34246) (h:=41472) (l02577 L) (l07051 L) (l02578 L)


theorem branch01757 {P : Nat → Prop} (L : Laws P) : AtRow P 6598 13824 :=
  splitThree (r:=6598) (h:=13824) (branch01754 L) (branch01755 L) (branch01756 L)


theorem branch01758 {P : Nat → Prop} (L : Laws P) : AtRow P 11206 41472 :=
  splitThree (r:=11206) (h:=41472) (l07061 L) (l07062 L) (l07063 L)


theorem branch01759 {P : Nat → Prop} (L : Laws P) : AtRow P 25030 41472 :=
  splitThree (r:=25030) (h:=41472) (l02591 L) (l07067 L) (l07068 L)


theorem branch01760 {P : Nat → Prop} (L : Laws P) : AtRow P 38854 41472 :=
  splitThree (r:=38854) (h:=41472) (l02597 L) (l01335 L) (l07071 L)


theorem branch01761 {P : Nat → Prop} (L : Laws P) : AtRow P 11206 13824 :=
  splitThree (r:=11206) (h:=13824) (branch01758 L) (branch01759 L) (branch01760 L)


theorem branch01762 {P : Nat → Prop} (L : Laws P) : AtRow P 1990 4608 :=
  splitThree (r:=1990) (h:=4608) (branch01753 L) (branch01757 L) (branch01761 L)


theorem branch01763 {P : Nat → Prop} (L : Laws P) : AtRow P 4294 124416 :=
  splitTwo (r:=4294) (h:=124416) (l09443 L) (l09444 L)


theorem branch01764 {P : Nat → Prop} (L : Laws P) : AtRow P 45766 124416 :=
  splitTwo (r:=45766) (h:=124416) (l09445 L) (l09446 L)


theorem branch01765 {P : Nat → Prop} (L : Laws P) : AtRow P 4294 41472 :=
  splitThree (r:=4294) (h:=41472) (branch01763 L) (branch01764 L) (l02590 L)


theorem branch01766 {P : Nat → Prop} (L : Laws P) : AtRow P 18118 41472 :=
  splitThree (r:=18118) (h:=41472) (l01334 L) (l07070 L) (l02596 L)


theorem branch01767 {P : Nat → Prop} (L : Laws P) : AtRow P 31942 41472 :=
  splitThree (r:=31942) (h:=41472) (l07064 L) (l07065 L) (l07066 L)


theorem branch01768 {P : Nat → Prop} (L : Laws P) : AtRow P 4294 13824 :=
  splitThree (r:=4294) (h:=13824) (branch01765 L) (branch01766 L) (branch01767 L)


theorem branch01769 {P : Nat → Prop} (L : Laws P) : AtRow P 91846 248832 :=
  splitThree (r:=91846) (h:=248832) (l10158 L) (l10911 L) (l10159 L)


theorem branch01770 {P : Nat → Prop} (L : Laws P) : AtRow P 91846 124416 :=
  splitTwo (r:=91846) (h:=124416) (branch01769 L) (l09434 L)


theorem branch01771 {P : Nat → Prop} (L : Laws P) : AtRow P 8902 41472 :=
  splitThree (r:=8902) (h:=41472) (l02523 L) (l02524 L) (branch01770 L)


theorem branch01772 {P : Nat → Prop} (L : Laws P) : AtRow P 22726 41472 :=
  splitThree (r:=22726) (h:=41472) (l07025 L) (l02517 L) (l02518 L)


theorem branch01773 {P : Nat → Prop} (L : Laws P) : AtRow P 36550 41472 :=
  splitThree (r:=36550) (h:=41472) (l07030 L) (l02522 L) (l07031 L)


theorem branch01774 {P : Nat → Prop} (L : Laws P) : AtRow P 8902 13824 :=
  splitThree (r:=8902) (h:=13824) (branch01771 L) (branch01772 L) (branch01773 L)


theorem branch01775 {P : Nat → Prop} (L : Laws P) : AtRow P 13510 41472 :=
  splitThree (r:=13510) (h:=41472) (l07050 L) (l02575 L) (l02576 L)


theorem branch01776 {P : Nat → Prop} (L : Laws P) : AtRow P 27334 41472 :=
  splitThree (r:=27334) (h:=41472) (l02582 L) (l02583 L) (l02584 L)


theorem branch01777 {P : Nat → Prop} (L : Laws P) : AtRow P 41158 41472 :=
  splitThree (r:=41158) (h:=41472) (l07055 L) (l07056 L) (l07057 L)


theorem branch01778 {P : Nat → Prop} (L : Laws P) : AtRow P 13510 13824 :=
  splitThree (r:=13510) (h:=13824) (branch01775 L) (branch01776 L) (branch01777 L)


theorem branch01779 {P : Nat → Prop} (L : Laws P) : AtRow P 4294 4608 :=
  splitThree (r:=4294) (h:=4608) (branch01768 L) (branch01774 L) (branch01778 L)


theorem branch01780 {P : Nat → Prop} (L : Laws P) : AtRow P 1990 2304 :=
  splitTwo (r:=1990) (h:=2304) (branch01762 L) (branch01779 L)


theorem branch01781 {P : Nat → Prop} (L : Laws P) : AtRow P 838 1152 :=
  splitTwo (r:=838) (h:=1152) (branch01746 L) (branch01780 L)


theorem branch01782 {P : Nat → Prop} (L : Laws P) : AtRow P 262 576 :=
  splitTwo (r:=262) (h:=576) (branch01722 L) (branch01781 L)


theorem branch01783 {P : Nat → Prop} (L : Laws P) : AtRow P 550 13824 :=
  splitThree (r:=550) (h:=13824) (l00863 L) (l00864 L) (l00865 L)


theorem branch01784 {P : Nat → Prop} (L : Laws P) : AtRow P 5158 13824 :=
  splitThree (r:=5158) (h:=13824) (l00873 L) (l00875 L) (l00872 L)


theorem branch01785 {P : Nat → Prop} (L : Laws P) : AtRow P 9766 13824 :=
  splitThree (r:=9766) (h:=13824) (l00862 L) (l00860 L) (l00861 L)


theorem branch01786 {P : Nat → Prop} (L : Laws P) : AtRow P 550 4608 :=
  splitThree (r:=550) (h:=4608) (branch01783 L) (branch01784 L) (branch01785 L)


theorem branch01787 {P : Nat → Prop} (L : Laws P) : AtRow P 2854 41472 :=
  splitThree (r:=2854) (h:=41472) (l02530 L) (l07032 L) (l07033 L)


theorem branch01788 {P : Nat → Prop} (L : Laws P) : AtRow P 99622 248832 :=
  splitThree (r:=99622) (h:=248832) (l10167 L) (l10916 L) (l10917 L)


theorem branch01789 {P : Nat → Prop} (L : Laws P) : AtRow P 99622 124416 :=
  splitTwo (r:=99622) (h:=124416) (branch01788 L) (l09437 L)


theorem branch01790 {P : Nat → Prop} (L : Laws P) : AtRow P 16678 41472 :=
  splitThree (r:=16678) (h:=41472) (l02535 L) (l02536 L) (branch01789 L)


theorem branch01791 {P : Nat → Prop} (L : Laws P) : AtRow P 30502 124416 :=
  splitTwo (r:=30502) (h:=124416) (l09438 L) (l09439 L)


theorem branch01792 {P : Nat → Prop} (L : Laws P) : AtRow P 30502 41472 :=
  splitThree (r:=30502) (h:=41472) (branch01791 L) (l02537 L) (l02538 L)


theorem branch01793 {P : Nat → Prop} (L : Laws P) : AtRow P 2854 13824 :=
  splitThree (r:=2854) (h:=13824) (branch01787 L) (branch01790 L) (branch01792 L)


theorem branch01794 {P : Nat → Prop} (L : Laws P) : AtRow P 7462 41472 :=
  splitThree (r:=7462) (h:=41472) (l02552 L) (l02553 L) (l02554 L)


theorem branch01795 {P : Nat → Prop} (L : Laws P) : AtRow P 21286 41472 :=
  splitThree (r:=21286) (h:=41472) (l07041 L) (l02543 L) (l07042 L)


theorem branch01796 {P : Nat → Prop} (L : Laws P) : AtRow P 35110 41472 :=
  splitThree (r:=35110) (h:=41472) (l02550 L) (l01330 L) (l02551 L)


theorem branch01797 {P : Nat → Prop} (L : Laws P) : AtRow P 7462 13824 :=
  splitThree (r:=7462) (h:=13824) (branch01794 L) (branch01795 L) (branch01796 L)


theorem branch01798 {P : Nat → Prop} (L : Laws P) : AtRow P 12070 41472 :=
  splitThree (r:=12070) (h:=41472) (l02607 L) (l02608 L) (l02609 L)


theorem branch01799 {P : Nat → Prop} (L : Laws P) : AtRow P 39718 41472 :=
  splitThree (r:=39718) (h:=41472) (l02619 L) (l02620 L) (l02621 L)


theorem branch01800 {P : Nat → Prop} (L : Laws P) : AtRow P 12070 13824 :=
  splitThree (r:=12070) (h:=13824) (branch01798 L) (l00874 L) (branch01799 L)


theorem branch01801 {P : Nat → Prop} (L : Laws P) : AtRow P 2854 4608 :=
  splitThree (r:=2854) (h:=4608) (branch01793 L) (branch01797 L) (branch01800 L)


theorem branch01802 {P : Nat → Prop} (L : Laws P) : AtRow P 550 2304 :=
  splitTwo (r:=550) (h:=2304) (branch01786 L) (branch01801 L)


theorem branch01803 {P : Nat → Prop} (L : Laws P) : AtRow P 1702 41472 :=
  splitThree (r:=1702) (h:=41472) (l07083 L) (l07084 L) (l02604 L)


theorem branch01804 {P : Nat → Prop} (L : Laws P) : AtRow P 15526 41472 :=
  splitThree (r:=15526) (h:=41472) (l07085 L) (l02610 L) (l02611 L)


theorem branch01805 {P : Nat → Prop} (L : Laws P) : AtRow P 29350 41472 :=
  splitThree (r:=29350) (h:=41472) (l02616 L) (l02617 L) (l02618 L)


theorem branch01806 {P : Nat → Prop} (L : Laws P) : AtRow P 1702 13824 :=
  splitThree (r:=1702) (h:=13824) (branch01803 L) (branch01804 L) (branch01805 L)


theorem branch01807 {P : Nat → Prop} (L : Laws P) : AtRow P 6310 41472 :=
  splitThree (r:=6310) (h:=41472) (l07038 L) (l07039 L) (l02533 L)


theorem branch01808 {P : Nat → Prop} (L : Laws P) : AtRow P 20134 41472 :=
  splitThree (r:=20134) (h:=41472) (l02539 L) (l07040 L) (l02540 L)


theorem branch01809 {P : Nat → Prop} (L : Laws P) : AtRow P 33958 41472 :=
  splitThree (r:=33958) (h:=41472) (l02532 L) (l07036 L) (l07037 L)


theorem branch01810 {P : Nat → Prop} (L : Laws P) : AtRow P 6310 13824 :=
  splitThree (r:=6310) (h:=13824) (branch01807 L) (branch01808 L) (branch01809 L)


theorem branch01811 {P : Nat → Prop} (L : Laws P) : AtRow P 10918 41472 :=
  splitThree (r:=10918) (h:=41472) (l07043 L) (l07044 L) (l02544 L)


theorem branch01812 {P : Nat → Prop} (L : Laws P) : AtRow P 24742 41472 :=
  splitThree (r:=24742) (h:=41472) (l02548 L) (l02549 L) (l01329 L)


theorem branch01813 {P : Nat → Prop} (L : Laws P) : AtRow P 38566 41472 :=
  splitThree (r:=38566) (h:=41472) (l02558 L) (l02559 L) (l02560 L)


theorem branch01814 {P : Nat → Prop} (L : Laws P) : AtRow P 10918 13824 :=
  splitThree (r:=10918) (h:=13824) (branch01811 L) (branch01812 L) (branch01813 L)


theorem branch01815 {P : Nat → Prop} (L : Laws P) : AtRow P 1702 4608 :=
  splitThree (r:=1702) (h:=4608) (branch01806 L) (branch01810 L) (branch01814 L)


theorem branch01816 {P : Nat → Prop} (L : Laws P) : AtRow P 4006 41472 :=
  splitThree (r:=4006) (h:=41472) (l02546 L) (l01328 L) (l02547 L)


theorem branch01817 {P : Nat → Prop} (L : Laws P) : AtRow P 17830 41472 :=
  splitThree (r:=17830) (h:=41472) (l02555 L) (l02556 L) (l02557 L)


theorem branch01818 {P : Nat → Prop} (L : Laws P) : AtRow P 570790 746496 :=
  splitTwo (r:=570790) (h:=746496) (l11200 L) (l11201 L)


theorem branch01819 {P : Nat → Prop} (L : Laws P) : AtRow P 73126 248832 :=
  splitThree (r:=73126) (h:=248832) (l10170 L) (l10171 L) (branch01818 L)


theorem branch01820 {P : Nat → Prop} (L : Laws P) : AtRow P 73126 124416 :=
  splitTwo (r:=73126) (h:=124416) (branch01819 L) (l09441 L)


theorem branch01821 {P : Nat → Prop} (L : Laws P) : AtRow P 239014 746496 :=
  splitTwo (r:=239014) (h:=746496) (l11202 L) (l11203 L)


theorem branch01822 {P : Nat → Prop} (L : Laws P) : AtRow P 736678 746496 :=
  splitTwo (r:=736678) (h:=746496) (l11204 L) (l11205 L)


theorem branch01823 {P : Nat → Prop} (L : Laws P) : AtRow P 239014 248832 :=
  splitThree (r:=239014) (h:=248832) (branch01821 L) (l10172 L) (branch01822 L)


theorem branch01824 {P : Nat → Prop} (L : Laws P) : AtRow P 114598 124416 :=
  splitTwo (r:=114598) (h:=124416) (l09442 L) (branch01823 L)


theorem branch01825 {P : Nat → Prop} (L : Laws P) : AtRow P 31654 41472 :=
  splitThree (r:=31654) (h:=41472) (l02545 L) (branch01820 L) (branch01824 L)


theorem branch01826 {P : Nat → Prop} (L : Laws P) : AtRow P 4006 13824 :=
  splitThree (r:=4006) (h:=13824) (branch01816 L) (branch01817 L) (branch01825 L)


theorem branch01827 {P : Nat → Prop} (L : Laws P) : AtRow P 8614 41472 :=
  splitThree (r:=8614) (h:=41472) (l02613 L) (l02614 L) (l02615 L)


theorem branch01828 {P : Nat → Prop} (L : Laws P) : AtRow P 229798 248832 :=
  splitThree (r:=229798) (h:=248832) (l10175 L) (l10176 L) (l10177 L)


theorem branch01829 {P : Nat → Prop} (L : Laws P) : AtRow P 105382 124416 :=
  splitTwo (r:=105382) (h:=124416) (l09448 L) (branch01828 L)


theorem branch01830 {P : Nat → Prop} (L : Laws P) : AtRow P 22438 41472 :=
  splitThree (r:=22438) (h:=41472) (l02605 L) (l02606 L) (branch01829 L)


theorem branch01831 {P : Nat → Prop} (L : Laws P) : AtRow P 36262 41472 :=
  splitThree (r:=36262) (h:=41472) (l02612 L) (l07086 L) (l07087 L)


theorem branch01832 {P : Nat → Prop} (L : Laws P) : AtRow P 8614 13824 :=
  splitThree (r:=8614) (h:=13824) (branch01827 L) (branch01830 L) (branch01831 L)


theorem branch01833 {P : Nat → Prop} (L : Laws P) : AtRow P 13222 41472 :=
  splitThree (r:=13222) (h:=41472) (l07034 L) (l07035 L) (l02531 L)


theorem branch01834 {P : Nat → Prop} (L : Laws P) : AtRow P 192934 248832 :=
  splitThree (r:=192934) (h:=248832) (l10164 L) (l10914 L) (l10915 L)


theorem branch01835 {P : Nat → Prop} (L : Laws P) : AtRow P 68518 124416 :=
  splitTwo (r:=68518) (h:=124416) (l09435 L) (branch01834 L)


theorem branch01836 {P : Nat → Prop} (L : Laws P) : AtRow P 358822 746496 :=
  splitTwo (r:=358822) (h:=746496) (l11196 L) (l11197 L)


theorem branch01837 {P : Nat → Prop} (L : Laws P) : AtRow P 109990 248832 :=
  splitThree (r:=109990) (h:=248832) (l10165 L) (branch01836 L) (l10166 L)


theorem branch01838 {P : Nat → Prop} (L : Laws P) : AtRow P 109990 124416 :=
  splitTwo (r:=109990) (h:=124416) (branch01837 L) (l09436 L)


theorem branch01839 {P : Nat → Prop} (L : Laws P) : AtRow P 27046 41472 :=
  splitThree (r:=27046) (h:=41472) (l02534 L) (branch01835 L) (branch01838 L)


theorem branch01840 {P : Nat → Prop} (L : Laws P) : AtRow P 497062 746496 :=
  splitTwo (r:=497062) (h:=746496) (l11198 L) (l11199 L)


theorem branch01841 {P : Nat → Prop} (L : Laws P) : AtRow P 248230 248832 :=
  splitThree (r:=248230) (h:=248832) (l10168 L) (branch01840 L) (l10169 L)


theorem branch01842 {P : Nat → Prop} (L : Laws P) : AtRow P 123814 124416 :=
  splitTwo (r:=123814) (h:=124416) (l09440 L) (branch01841 L)


theorem branch01843 {P : Nat → Prop} (L : Laws P) : AtRow P 40870 41472 :=
  splitThree (r:=40870) (h:=41472) (l02541 L) (l02542 L) (branch01842 L)


theorem branch01844 {P : Nat → Prop} (L : Laws P) : AtRow P 13222 13824 :=
  splitThree (r:=13222) (h:=13824) (branch01833 L) (branch01839 L) (branch01843 L)


theorem branch01845 {P : Nat → Prop} (L : Laws P) : AtRow P 4006 4608 :=
  splitThree (r:=4006) (h:=4608) (branch01826 L) (branch01832 L) (branch01844 L)


theorem branch01846 {P : Nat → Prop} (L : Laws P) : AtRow P 1702 2304 :=
  splitTwo (r:=1702) (h:=2304) (branch01815 L) (branch01845 L)


theorem branch01847 {P : Nat → Prop} (L : Laws P) : AtRow P 550 1152 :=
  splitTwo (r:=550) (h:=1152) (branch01802 L) (branch01846 L)


theorem branch01848 {P : Nat → Prop} (L : Laws P) : AtRow P 1126 1152 :=
  splitThree (r:=1126) (h:=1152) (l00134 L) (l00135 L) (l00136 L)


theorem branch01849 {P : Nat → Prop} (L : Laws P) : AtRow P 550 576 :=
  splitTwo (r:=550) (h:=576) (branch01847 L) (branch01848 L)


theorem branch01850 {P : Nat → Prop} (L : Laws P) : AtRow P 262 288 :=
  splitTwo (r:=262) (h:=288) (branch01782 L) (branch01849 L)


theorem branch01851 {P : Nat → Prop} (L : Laws P) : AtRow P 118 144 :=
  splitTwo (r:=118) (h:=144) (branch01690 L) (branch01850 L)


theorem branch01852 {P : Nat → Prop} (L : Laws P) : AtRow P 46 72 :=
  splitTwo (r:=46) (h:=72) (branch01609 L) (branch01851 L)


theorem branch01853 {P : Nat → Prop} (L : Laws P) : AtRow P 22 24 :=
  splitThree (r:=22) (h:=24) (branch01518 L) (branch01852 L) (l00008 L)


theorem branch01854 {P : Nat → Prop} (L : Laws P) : AtRow P 10 12 :=
  splitTwo (r:=10) (h:=12) (l00005 L) (branch01853 L)


theorem branch01855 {P : Nat → Prop} (L : Laws P) : AtRow P 2 4 :=
  splitThree (r:=2) (h:=4) (l00001 L) (branch01210 L) (branch01854 L)


theorem branch01856 {P : Nat → Prop} (L : Laws P) : AtRow P 0 2 :=
  splitTwo (r:=0) (h:=2) (l00000 L) (branch01855 L)


theorem branch01857 {P : Nat → Prop} (L : Laws P) : AtRow P 145 6912 :=
  splitThree (r:=145) (h:=6912) (l00439 L) (l00441 L) (l00440 L)


theorem branch01858 {P : Nat → Prop} (L : Laws P) : AtRow P 3601 41472 :=
  splitThree (r:=3601) (h:=41472) (l07092 L) (l07093 L) (l01337 L)


theorem branch01859 {P : Nat → Prop} (L : Laws P) : AtRow P 17425 41472 :=
  splitThree (r:=17425) (h:=41472) (l02623 L) (l07095 L) (l07096 L)


theorem branch01860 {P : Nat → Prop} (L : Laws P) : AtRow P 31249 41472 :=
  splitThree (r:=31249) (h:=41472) (l07089 L) (l07090 L) (l07091 L)


theorem branch01861 {P : Nat → Prop} (L : Laws P) : AtRow P 3601 13824 :=
  splitThree (r:=3601) (h:=13824) (branch01858 L) (branch01859 L) (branch01860 L)


theorem branch01862 {P : Nat → Prop} (L : Laws P) : AtRow P 51985 124416 :=
  splitTwo (r:=51985) (h:=124416) (l09449 L) (l09450 L)


theorem branch01863 {P : Nat → Prop} (L : Laws P) : AtRow P 93457 124416 :=
  splitTwo (r:=93457) (h:=124416) (l09451 L) (l09452 L)


theorem branch01864 {P : Nat → Prop} (L : Laws P) : AtRow P 10513 41472 :=
  splitThree (r:=10513) (h:=41472) (l07088 L) (branch01862 L) (branch01863 L)


theorem branch01865 {P : Nat → Prop} (L : Laws P) : AtRow P 24337 41472 :=
  splitThree (r:=24337) (h:=41472) (l01338 L) (l07094 L) (l02622 L)


theorem branch01866 {P : Nat → Prop} (L : Laws P) : AtRow P 38161 41472 :=
  splitThree (r:=38161) (h:=41472) (l07097 L) (l02624 L) (l07098 L)


theorem branch01867 {P : Nat → Prop} (L : Laws P) : AtRow P 10513 13824 :=
  splitThree (r:=10513) (h:=13824) (branch01864 L) (branch01865 L) (branch01866 L)


theorem branch01868 {P : Nat → Prop} (L : Laws P) : AtRow P 3601 6912 :=
  splitTwo (r:=3601) (h:=6912) (branch01861 L) (branch01867 L)


theorem branch01869 {P : Nat → Prop} (L : Laws P) : AtRow P 145 3456 :=
  splitTwo (r:=145) (h:=3456) (branch01857 L) (branch01868 L)


theorem branch01870 {P : Nat → Prop} (L : Laws P) : AtRow P 1297 41472 :=
  splitThree (r:=1297) (h:=41472) (l07121 L) (l07122 L) (l07123 L)


theorem branch01871 {P : Nat → Prop} (L : Laws P) : AtRow P 22033 41472 :=
  splitThree (r:=22033) (h:=41472) (l02629 L) (l02630 L) (l02631 L)


theorem branch01872 {P : Nat → Prop} (L : Laws P) : AtRow P 1297 20736 :=
  splitTwo (r:=1297) (h:=20736) (branch01870 L) (branch01871 L)


theorem branch01873 {P : Nat → Prop} (L : Laws P) : AtRow P 1297 10368 :=
  splitTwo (r:=1297) (h:=10368) (branch01872 L) (l00442 L)


theorem branch01874 {P : Nat → Prop} (L : Laws P) : AtRow P 8209 41472 :=
  splitThree (r:=8209) (h:=41472) (l02632 L) (l02633 L) (l02634 L)


theorem branch01875 {P : Nat → Prop} (L : Laws P) : AtRow P 28945 41472 :=
  splitThree (r:=28945) (h:=41472) (l07124 L) (l07125 L) (l07126 L)


theorem branch01876 {P : Nat → Prop} (L : Laws P) : AtRow P 8209 20736 :=
  splitTwo (r:=8209) (h:=20736) (branch01874 L) (branch01875 L)


theorem branch01877 {P : Nat → Prop} (L : Laws P) : AtRow P 8209 10368 :=
  splitTwo (r:=8209) (h:=10368) (branch01876 L) (l00443 L)


theorem branch01878 {P : Nat → Prop} (L : Laws P) : AtRow P 1297 3456 :=
  splitThree (r:=1297) (h:=3456) (branch01873 L) (l00216 L) (branch01877 L)


theorem branch01879 {P : Nat → Prop} (L : Laws P) : AtRow P 2449 6912 :=
  splitThree (r:=2449) (h:=6912) (l00444 L) (l00446 L) (l00445 L)


theorem branch01880 {P : Nat → Prop} (L : Laws P) : AtRow P 5905 41472 :=
  splitThree (r:=5905) (h:=41472) (l07154 L) (l07155 L) (l07156 L)


theorem branch01881 {P : Nat → Prop} (L : Laws P) : AtRow P 19729 41472 :=
  splitThree (r:=19729) (h:=41472) (l07160 L) (l01341 L) (l07161 L)


theorem branch01882 {P : Nat → Prop} (L : Laws P) : AtRow P 33553 41472 :=
  splitThree (r:=33553) (h:=41472) (l07152 L) (l02657 L) (l07153 L)


theorem branch01883 {P : Nat → Prop} (L : Laws P) : AtRow P 5905 13824 :=
  splitThree (r:=5905) (h:=13824) (branch01880 L) (branch01881 L) (branch01882 L)


theorem branch01884 {P : Nat → Prop} (L : Laws P) : AtRow P 12817 41472 :=
  splitThree (r:=12817) (h:=41472) (l02654 L) (l02655 L) (l02656 L)


theorem branch01885 {P : Nat → Prop} (L : Laws P) : AtRow P 26641 41472 :=
  splitThree (r:=26641) (h:=41472) (l07157 L) (l07158 L) (l07159 L)


theorem branch01886 {P : Nat → Prop} (L : Laws P) : AtRow P 40465 41472 :=
  splitThree (r:=40465) (h:=41472) (l02658 L) (l07162 L) (l01342 L)


theorem branch01887 {P : Nat → Prop} (L : Laws P) : AtRow P 12817 13824 :=
  splitThree (r:=12817) (h:=13824) (branch01884 L) (branch01885 L) (branch01886 L)


theorem branch01888 {P : Nat → Prop} (L : Laws P) : AtRow P 5905 6912 :=
  splitTwo (r:=5905) (h:=6912) (branch01883 L) (branch01887 L)


theorem branch01889 {P : Nat → Prop} (L : Laws P) : AtRow P 2449 3456 :=
  splitTwo (r:=2449) (h:=3456) (branch01879 L) (branch01888 L)


theorem branch01890 {P : Nat → Prop} (L : Laws P) : AtRow P 145 1152 :=
  splitThree (r:=145) (h:=1152) (branch01869 L) (branch01878 L) (branch01889 L)


theorem branch01891 {P : Nat → Prop} (L : Laws P) : AtRow P 721 41472 :=
  splitThree (r:=721) (h:=41472) (l07135 L) (l02645 L) (l07136 L)


theorem branch01892 {P : Nat → Prop} (L : Laws P) : AtRow P 14545 41472 :=
  splitThree (r:=14545) (h:=41472) (l01340 L) (l07144 L) (l07145 L)


theorem branch01893 {P : Nat → Prop} (L : Laws P) : AtRow P 28369 41472 :=
  splitThree (r:=28369) (h:=41472) (l02651 L) (l07146 L) (l07147 L)


theorem branch01894 {P : Nat → Prop} (L : Laws P) : AtRow P 721 13824 :=
  splitThree (r:=721) (h:=13824) (branch01891 L) (branch01892 L) (branch01893 L)


theorem branch01895 {P : Nat → Prop} (L : Laws P) : AtRow P 7633 13824 :=
  splitThree (r:=7633) (h:=13824) (l00883 L) (l00881 L) (l00882 L)


theorem branch01896 {P : Nat → Prop} (L : Laws P) : AtRow P 721 6912 :=
  splitTwo (r:=721) (h:=6912) (branch01894 L) (branch01895 L)


theorem branch01897 {P : Nat → Prop} (L : Laws P) : AtRow P 4177 41472 :=
  splitThree (r:=4177) (h:=41472) (l02648 L) (l02649 L) (l02650 L)


theorem branch01898 {P : Nat → Prop} (L : Laws P) : AtRow P 18001 41472 :=
  splitThree (r:=18001) (h:=41472) (l07148 L) (l02652 L) (l07149 L)


theorem branch01899 {P : Nat → Prop} (L : Laws P) : AtRow P 31825 41472 :=
  splitThree (r:=31825) (h:=41472) (l07139 L) (l07140 L) (l02647 L)


theorem branch01900 {P : Nat → Prop} (L : Laws P) : AtRow P 4177 13824 :=
  splitThree (r:=4177) (h:=13824) (branch01897 L) (branch01898 L) (branch01899 L)


theorem branch01901 {P : Nat → Prop} (L : Laws P) : AtRow P 11089 41472 :=
  splitThree (r:=11089) (h:=41472) (l07137 L) (l02646 L) (l07138 L)


theorem branch01902 {P : Nat → Prop} (L : Laws P) : AtRow P 24913 41472 :=
  splitThree (r:=24913) (h:=41472) (l07141 L) (l07142 L) (l07143 L)


theorem branch01903 {P : Nat → Prop} (L : Laws P) : AtRow P 38737 41472 :=
  splitThree (r:=38737) (h:=41472) (l07150 L) (l07151 L) (l02653 L)


theorem branch01904 {P : Nat → Prop} (L : Laws P) : AtRow P 11089 13824 :=
  splitThree (r:=11089) (h:=13824) (branch01901 L) (branch01902 L) (branch01903 L)


theorem branch01905 {P : Nat → Prop} (L : Laws P) : AtRow P 4177 6912 :=
  splitTwo (r:=4177) (h:=6912) (branch01900 L) (branch01904 L)


theorem branch01906 {P : Nat → Prop} (L : Laws P) : AtRow P 721 3456 :=
  splitTwo (r:=721) (h:=3456) (branch01896 L) (branch01905 L)


theorem branch01907 {P : Nat → Prop} (L : Laws P) : AtRow P 1873 41472 :=
  splitThree (r:=1873) (h:=41472) (l02625 L) (l07099 L) (l07100 L)


theorem branch01908 {P : Nat → Prop} (L : Laws P) : AtRow P 15697 41472 :=
  splitThree (r:=15697) (h:=41472) (l07109 L) (l07110 L) (l07111 L)


theorem branch01909 {P : Nat → Prop} (L : Laws P) : AtRow P 29521 41472 :=
  splitThree (r:=29521) (h:=41472) (l07118 L) (l07119 L) (l07120 L)


theorem branch01910 {P : Nat → Prop} (L : Laws P) : AtRow P 1873 13824 :=
  splitThree (r:=1873) (h:=13824) (branch01907 L) (branch01908 L) (branch01909 L)


theorem branch01911 {P : Nat → Prop} (L : Laws P) : AtRow P 8785 41472 :=
  splitThree (r:=8785) (h:=41472) (l07115 L) (l07116 L) (l07117 L)


theorem branch01912 {P : Nat → Prop} (L : Laws P) : AtRow P 22609 41472 :=
  splitThree (r:=22609) (h:=41472) (l07101 L) (l02626 L) (l07102 L)


theorem branch01913 {P : Nat → Prop} (L : Laws P) : AtRow P 36433 41472 :=
  splitThree (r:=36433) (h:=41472) (l07112 L) (l07113 L) (l07114 L)


theorem branch01914 {P : Nat → Prop} (L : Laws P) : AtRow P 8785 13824 :=
  splitThree (r:=8785) (h:=13824) (branch01911 L) (branch01912 L) (branch01913 L)


theorem branch01915 {P : Nat → Prop} (L : Laws P) : AtRow P 1873 6912 :=
  splitTwo (r:=1873) (h:=6912) (branch01910 L) (branch01914 L)


theorem branch01916 {P : Nat → Prop} (L : Laws P) : AtRow P 5329 41472 :=
  splitThree (r:=5329) (h:=41472) (l07106 L) (l07107 L) (l07108 L)


theorem branch01917 {P : Nat → Prop} (L : Laws P) : AtRow P 19153 41472 :=
  splitThree (r:=19153) (h:=41472) (l02627 L) (l02628 L) (l01339 L)


theorem branch01918 {P : Nat → Prop} (L : Laws P) : AtRow P 32977 41472 :=
  splitThree (r:=32977) (h:=41472) (l07103 L) (l07104 L) (l07105 L)


theorem branch01919 {P : Nat → Prop} (L : Laws P) : AtRow P 5329 13824 :=
  splitThree (r:=5329) (h:=13824) (branch01916 L) (branch01917 L) (branch01918 L)


theorem branch01920 {P : Nat → Prop} (L : Laws P) : AtRow P 12241 13824 :=
  splitThree (r:=12241) (h:=13824) (l00876 L) (l00877 L) (l00878 L)


theorem branch01921 {P : Nat → Prop} (L : Laws P) : AtRow P 5329 6912 :=
  splitTwo (r:=5329) (h:=6912) (branch01919 L) (branch01920 L)


theorem branch01922 {P : Nat → Prop} (L : Laws P) : AtRow P 1873 3456 :=
  splitTwo (r:=1873) (h:=3456) (branch01915 L) (branch01921 L)


theorem branch01923 {P : Nat → Prop} (L : Laws P) : AtRow P 23761 41472 :=
  splitThree (r:=23761) (h:=41472) (l02635 L) (l02636 L) (l02637 L)


theorem branch01924 {P : Nat → Prop} (L : Laws P) : AtRow P 3025 20736 :=
  splitTwo (r:=3025) (h:=20736) (l00879 L) (branch01923 L)


theorem branch01925 {P : Nat → Prop} (L : Laws P) : AtRow P 13393 41472 :=
  splitThree (r:=13393) (h:=41472) (l02638 L) (l02639 L) (l02640 L)


theorem branch01926 {P : Nat → Prop} (L : Laws P) : AtRow P 34129 41472 :=
  splitThree (r:=34129) (h:=41472) (l02641 L) (l02642 L) (l02643 L)


theorem branch01927 {P : Nat → Prop} (L : Laws P) : AtRow P 13393 20736 :=
  splitTwo (r:=13393) (h:=20736) (branch01925 L) (branch01926 L)


theorem branch01928 {P : Nat → Prop} (L : Laws P) : AtRow P 3025 10368 :=
  splitTwo (r:=3025) (h:=10368) (branch01924 L) (branch01927 L)


theorem branch01929 {P : Nat → Prop} (L : Laws P) : AtRow P 6481 41472 :=
  splitThree (r:=6481) (h:=41472) (l07127 L) (l07128 L) (l07129 L)


theorem branch01930 {P : Nat → Prop} (L : Laws P) : AtRow P 27217 41472 :=
  splitThree (r:=27217) (h:=41472) (l07130 L) (l07131 L) (l07132 L)


theorem branch01931 {P : Nat → Prop} (L : Laws P) : AtRow P 6481 20736 :=
  splitTwo (r:=6481) (h:=20736) (branch01929 L) (branch01930 L)


theorem branch01932 {P : Nat → Prop} (L : Laws P) : AtRow P 37585 41472 :=
  splitThree (r:=37585) (h:=41472) (l02644 L) (l07133 L) (l07134 L)


theorem branch01933 {P : Nat → Prop} (L : Laws P) : AtRow P 16849 20736 :=
  splitTwo (r:=16849) (h:=20736) (l00880 L) (branch01932 L)


theorem branch01934 {P : Nat → Prop} (L : Laws P) : AtRow P 6481 10368 :=
  splitTwo (r:=6481) (h:=10368) (branch01931 L) (branch01933 L)


theorem branch01935 {P : Nat → Prop} (L : Laws P) : AtRow P 3025 3456 :=
  splitThree (r:=3025) (h:=3456) (branch01928 L) (branch01934 L) (l00217 L)


theorem branch01936 {P : Nat → Prop} (L : Laws P) : AtRow P 721 1152 :=
  splitThree (r:=721) (h:=1152) (branch01906 L) (branch01922 L) (branch01935 L)


theorem branch01937 {P : Nat → Prop} (L : Laws P) : AtRow P 145 576 :=
  splitTwo (r:=145) (h:=576) (branch01890 L) (branch01936 L)


theorem branch01938 {P : Nat → Prop} (L : Laws P) : AtRow P 433 576 :=
  splitThree (r:=433) (h:=576) (l00064 L) (l00063 L) (l00065 L)


theorem branch01939 {P : Nat → Prop} (L : Laws P) : AtRow P 145 288 :=
  splitTwo (r:=145) (h:=288) (branch01937 L) (branch01938 L)


theorem branch01940 {P : Nat → Prop} (L : Laws P) : AtRow P 1 144 :=
  splitTwo (r:=1) (h:=144) (l00023 L) (branch01939 L)


theorem branch01941 {P : Nat → Prop} (L : Laws P) : AtRow P 73 576 :=
  splitThree (r:=73) (h:=576) (l00066 L) (l00068 L) (l00067 L)


theorem branch01942 {P : Nat → Prop} (L : Laws P) : AtRow P 361 6912 :=
  splitThree (r:=361) (h:=6912) (l00450 L) (l00452 L) (l00451 L)


theorem branch01943 {P : Nat → Prop} (L : Laws P) : AtRow P 3817 41472 :=
  splitThree (r:=3817) (h:=41472) (l07194 L) (l02676 L) (l07195 L)


theorem branch01944 {P : Nat → Prop} (L : Laws P) : AtRow P 17641 124416 :=
  splitTwo (r:=17641) (h:=124416) (l09454 L) (l09455 L)


theorem branch01945 {P : Nat → Prop} (L : Laws P) : AtRow P 17641 41472 :=
  splitThree (r:=17641) (h:=41472) (branch01944 L) (l02678 L) (l07197 L)


theorem branch01946 {P : Nat → Prop} (L : Laws P) : AtRow P 31465 41472 :=
  splitThree (r:=31465) (h:=41472) (l02673 L) (l02674 L) (l02675 L)


theorem branch01947 {P : Nat → Prop} (L : Laws P) : AtRow P 3817 13824 :=
  splitThree (r:=3817) (h:=13824) (branch01943 L) (branch01945 L) (branch01946 L)


theorem branch01948 {P : Nat → Prop} (L : Laws P) : AtRow P 314857 4478976 :=
  splitTwo (r:=314857) (h:=4478976) (l11909 L) (l11910 L)


theorem branch01949 {P : Nat → Prop} (L : Laws P) : AtRow P 314857 1492992 :=
  splitThree (r:=314857) (h:=1492992) (branch01948 L) (l11606 L) (l11607 L)


theorem branch01950 {P : Nat → Prop} (L : Laws P) : AtRow P 314857 746496 :=
  splitTwo (r:=314857) (h:=746496) (branch01949 L) (l11206 L)


theorem branch01951 {P : Nat → Prop} (L : Laws P) : AtRow P 66025 248832 :=
  splitThree (r:=66025) (h:=248832) (l10178 L) (branch01950 L) (l10179 L)


theorem branch01952 {P : Nat → Prop} (L : Laws P) : AtRow P 66025 124416 :=
  splitTwo (r:=66025) (h:=124416) (branch01951 L) (l09453 L)


theorem branch01953 {P : Nat → Prop} (L : Laws P) : AtRow P 24553 41472 :=
  splitThree (r:=24553) (h:=41472) (l07196 L) (branch01952 L) (l02677 L)


theorem branch01954 {P : Nat → Prop} (L : Laws P) : AtRow P 79849 124416 :=
  splitTwo (r:=79849) (h:=124416) (l09456 L) (l09457 L)


theorem branch01955 {P : Nat → Prop} (L : Laws P) : AtRow P 38377 41472 :=
  splitThree (r:=38377) (h:=41472) (l07198 L) (branch01954 L) (l02679 L)


theorem branch01956 {P : Nat → Prop} (L : Laws P) : AtRow P 10729 13824 :=
  splitThree (r:=10729) (h:=13824) (l00887 L) (branch01953 L) (branch01955 L)


theorem branch01957 {P : Nat → Prop} (L : Laws P) : AtRow P 3817 6912 :=
  splitTwo (r:=3817) (h:=6912) (branch01947 L) (branch01956 L)


theorem branch01958 {P : Nat → Prop} (L : Laws P) : AtRow P 361 3456 :=
  splitTwo (r:=361) (h:=3456) (branch01942 L) (branch01957 L)


theorem branch01959 {P : Nat → Prop} (L : Laws P) : AtRow P 15337 41472 :=
  splitThree (r:=15337) (h:=41472) (l07213 L) (l07214 L) (l02693 L)


theorem branch01960 {P : Nat → Prop} (L : Laws P) : AtRow P 36073 41472 :=
  splitThree (r:=36073) (h:=41472) (l07215 L) (l07216 L) (l07217 L)


theorem branch01961 {P : Nat → Prop} (L : Laws P) : AtRow P 15337 20736 :=
  splitTwo (r:=15337) (h:=20736) (branch01959 L) (branch01960 L)


theorem branch01962 {P : Nat → Prop} (L : Laws P) : AtRow P 4969 10368 :=
  splitTwo (r:=4969) (h:=10368) (l00453 L) (branch01961 L)


theorem branch01963 {P : Nat → Prop} (L : Laws P) : AtRow P 8425 124416 :=
  splitTwo (r:=8425) (h:=124416) (l09458 L) (l09459 L)


theorem branch01964 {P : Nat → Prop} (L : Laws P) : AtRow P 91369 124416 :=
  splitTwo (r:=91369) (h:=124416) (l09460 L) (l09461 L)


theorem branch01965 {P : Nat → Prop} (L : Laws P) : AtRow P 8425 41472 :=
  splitThree (r:=8425) (h:=41472) (branch01963 L) (l07218 L) (branch01964 L)


theorem branch01966 {P : Nat → Prop} (L : Laws P) : AtRow P 29161 124416 :=
  splitTwo (r:=29161) (h:=124416) (l09462 L) (l09463 L)


theorem branch01967 {P : Nat → Prop} (L : Laws P) : AtRow P 70633 124416 :=
  splitTwo (r:=70633) (h:=124416) (l09464 L) (l09465 L)


theorem branch01968 {P : Nat → Prop} (L : Laws P) : AtRow P 29161 41472 :=
  splitThree (r:=29161) (h:=41472) (branch01966 L) (branch01967 L) (l07219 L)


theorem branch01969 {P : Nat → Prop} (L : Laws P) : AtRow P 8425 20736 :=
  splitTwo (r:=8425) (h:=20736) (branch01965 L) (branch01968 L)


theorem branch01970 {P : Nat → Prop} (L : Laws P) : AtRow P 8425 10368 :=
  splitTwo (r:=8425) (h:=10368) (branch01969 L) (l00454 L)


theorem branch01971 {P : Nat → Prop} (L : Laws P) : AtRow P 1513 3456 :=
  splitThree (r:=1513) (h:=3456) (l00218 L) (branch01962 L) (branch01970 L)


theorem branch01972 {P : Nat → Prop} (L : Laws P) : AtRow P 2665 6912 :=
  splitThree (r:=2665) (h:=6912) (l00447 L) (l00449 L) (l00448 L)


theorem branch01973 {P : Nat → Prop} (L : Laws P) : AtRow P 6121 41472 :=
  splitThree (r:=6121) (h:=41472) (l02670 L) (l07185 L) (l07186 L)


theorem branch01974 {P : Nat → Prop} (L : Laws P) : AtRow P 19945 41472 :=
  splitThree (r:=19945) (h:=41472) (l07189 L) (l02672 L) (l07190 L)


theorem branch01975 {P : Nat → Prop} (L : Laws P) : AtRow P 33769 41472 :=
  splitThree (r:=33769) (h:=41472) (l07183 L) (l02669 L) (l07184 L)


theorem branch01976 {P : Nat → Prop} (L : Laws P) : AtRow P 6121 13824 :=
  splitThree (r:=6121) (h:=13824) (branch01973 L) (branch01974 L) (branch01975 L)


theorem branch01977 {P : Nat → Prop} (L : Laws P) : AtRow P 13033 41472 :=
  splitThree (r:=13033) (h:=41472) (l02668 L) (l07181 L) (l07182 L)


theorem branch01978 {P : Nat → Prop} (L : Laws P) : AtRow P 26857 41472 :=
  splitThree (r:=26857) (h:=41472) (l07187 L) (l02671 L) (l07188 L)


theorem branch01979 {P : Nat → Prop} (L : Laws P) : AtRow P 40681 41472 :=
  splitThree (r:=40681) (h:=41472) (l07191 L) (l07192 L) (l07193 L)


theorem branch01980 {P : Nat → Prop} (L : Laws P) : AtRow P 13033 13824 :=
  splitThree (r:=13033) (h:=13824) (branch01977 L) (branch01978 L) (branch01979 L)


theorem branch01981 {P : Nat → Prop} (L : Laws P) : AtRow P 6121 6912 :=
  splitTwo (r:=6121) (h:=6912) (branch01976 L) (branch01980 L)


theorem branch01982 {P : Nat → Prop} (L : Laws P) : AtRow P 2665 3456 :=
  splitTwo (r:=2665) (h:=3456) (branch01972 L) (branch01981 L)


theorem branch01983 {P : Nat → Prop} (L : Laws P) : AtRow P 361 1152 :=
  splitThree (r:=361) (h:=1152) (branch01958 L) (branch01971 L) (branch01982 L)


theorem branch01984 {P : Nat → Prop} (L : Laws P) : AtRow P 937 13824 :=
  splitThree (r:=937) (h:=13824) (l00884 L) (l00885 L) (l00886 L)


theorem branch01985 {P : Nat → Prop} (L : Laws P) : AtRow P 7849 41472 :=
  splitThree (r:=7849) (h:=41472) (l07174 L) (l07175 L) (l07176 L)


theorem branch01986 {P : Nat → Prop} (L : Laws P) : AtRow P 21673 41472 :=
  splitThree (r:=21673) (h:=41472) (l02659 L) (l07163 L) (l07164 L)


theorem branch01987 {P : Nat → Prop} (L : Laws P) : AtRow P 35497 41472 :=
  splitThree (r:=35497) (h:=41472) (l07171 L) (l07172 L) (l07173 L)


theorem branch01988 {P : Nat → Prop} (L : Laws P) : AtRow P 7849 13824 :=
  splitThree (r:=7849) (h:=13824) (branch01985 L) (branch01986 L) (branch01987 L)


theorem branch01989 {P : Nat → Prop} (L : Laws P) : AtRow P 937 6912 :=
  splitTwo (r:=937) (h:=6912) (branch01984 L) (branch01988 L)


theorem branch01990 {P : Nat → Prop} (L : Laws P) : AtRow P 4393 41472 :=
  splitThree (r:=4393) (h:=41472) (l07165 L) (l07166 L) (l07167 L)


theorem branch01991 {P : Nat → Prop} (L : Laws P) : AtRow P 18217 41472 :=
  splitThree (r:=18217) (h:=41472) (l07177 L) (l02666 L) (l07178 L)


theorem branch01992 {P : Nat → Prop} (L : Laws P) : AtRow P 32041 41472 :=
  splitThree (r:=32041) (h:=41472) (l02663 L) (l02664 L) (l02665 L)


theorem branch01993 {P : Nat → Prop} (L : Laws P) : AtRow P 4393 13824 :=
  splitThree (r:=4393) (h:=13824) (branch01990 L) (branch01991 L) (branch01992 L)


theorem branch01994 {P : Nat → Prop} (L : Laws P) : AtRow P 11305 41472 :=
  splitThree (r:=11305) (h:=41472) (l02660 L) (l02661 L) (l02662 L)


theorem branch01995 {P : Nat → Prop} (L : Laws P) : AtRow P 25129 41472 :=
  splitThree (r:=25129) (h:=41472) (l07168 L) (l07169 L) (l07170 L)


theorem branch01996 {P : Nat → Prop} (L : Laws P) : AtRow P 38953 41472 :=
  splitThree (r:=38953) (h:=41472) (l07179 L) (l07180 L) (l02667 L)


theorem branch01997 {P : Nat → Prop} (L : Laws P) : AtRow P 11305 13824 :=
  splitThree (r:=11305) (h:=13824) (branch01994 L) (branch01995 L) (branch01996 L)


theorem branch01998 {P : Nat → Prop} (L : Laws P) : AtRow P 4393 6912 :=
  splitTwo (r:=4393) (h:=6912) (branch01993 L) (branch01997 L)


theorem branch01999 {P : Nat → Prop} (L : Laws P) : AtRow P 937 3456 :=
  splitTwo (r:=937) (h:=3456) (branch01989 L) (branch01998 L)


theorem branch02000 {P : Nat → Prop} (L : Laws P) : AtRow P 2089 41472 :=
  splitThree (r:=2089) (h:=41472) (l02680 L) (l02681 L) (l02682 L)


theorem branch02001 {P : Nat → Prop} (L : Laws P) : AtRow P 15913 41472 :=
  splitThree (r:=15913) (h:=41472) (l02686 L) (l02687 L) (l02688 L)


theorem branch02002 {P : Nat → Prop} (L : Laws P) : AtRow P 29737 41472 :=
  splitThree (r:=29737) (h:=41472) (l07207 L) (l07208 L) (l07209 L)


theorem branch02003 {P : Nat → Prop} (L : Laws P) : AtRow P 2089 13824 :=
  splitThree (r:=2089) (h:=13824) (branch02000 L) (branch02001 L) (branch02002 L)


theorem branch02004 {P : Nat → Prop} (L : Laws P) : AtRow P 9001 41472 :=
  splitThree (r:=9001) (h:=41472) (l07205 L) (l07206 L) (l02692 L)


theorem branch02005 {P : Nat → Prop} (L : Laws P) : AtRow P 22825 41472 :=
  splitThree (r:=22825) (h:=41472) (l07199 L) (l07200 L) (l07201 L)


theorem branch02006 {P : Nat → Prop} (L : Laws P) : AtRow P 36649 41472 :=
  splitThree (r:=36649) (h:=41472) (l02689 L) (l02690 L) (l02691 L)


theorem branch02007 {P : Nat → Prop} (L : Laws P) : AtRow P 9001 13824 :=
  splitThree (r:=9001) (h:=13824) (branch02004 L) (branch02005 L) (branch02006 L)


theorem branch02008 {P : Nat → Prop} (L : Laws P) : AtRow P 2089 6912 :=
  splitTwo (r:=2089) (h:=6912) (branch02003 L) (branch02007 L)


theorem branch02009 {P : Nat → Prop} (L : Laws P) : AtRow P 5545 13824 :=
  splitThree (r:=5545) (h:=13824) (l00889 L) (l00890 L) (l00888 L)


theorem branch02010 {P : Nat → Prop} (L : Laws P) : AtRow P 12457 41472 :=
  splitThree (r:=12457) (h:=41472) (l07202 L) (l07203 L) (l07204 L)


theorem branch02011 {P : Nat → Prop} (L : Laws P) : AtRow P 26281 41472 :=
  splitThree (r:=26281) (h:=41472) (l02683 L) (l02684 L) (l02685 L)


theorem branch02012 {P : Nat → Prop} (L : Laws P) : AtRow P 40105 41472 :=
  splitThree (r:=40105) (h:=41472) (l07210 L) (l07211 L) (l07212 L)


theorem branch02013 {P : Nat → Prop} (L : Laws P) : AtRow P 12457 13824 :=
  splitThree (r:=12457) (h:=13824) (branch02010 L) (branch02011 L) (branch02012 L)


theorem branch02014 {P : Nat → Prop} (L : Laws P) : AtRow P 5545 6912 :=
  splitTwo (r:=5545) (h:=6912) (branch02009 L) (branch02013 L)


theorem branch02015 {P : Nat → Prop} (L : Laws P) : AtRow P 2089 3456 :=
  splitTwo (r:=2089) (h:=3456) (branch02008 L) (branch02014 L)


theorem branch02016 {P : Nat → Prop} (L : Laws P) : AtRow P 3241 41472 :=
  splitThree (r:=3241) (h:=41472) (l07220 L) (l07221 L) (l07222 L)


theorem branch02017 {P : Nat → Prop} (L : Laws P) : AtRow P 3241 20736 :=
  splitTwo (r:=3241) (h:=20736) (branch02016 L) (l00891 L)


theorem branch02018 {P : Nat → Prop} (L : Laws P) : AtRow P 13609 41472 :=
  splitThree (r:=13609) (h:=41472) (l07223 L) (l02694 L) (l07224 L)


theorem branch02019 {P : Nat → Prop} (L : Laws P) : AtRow P 34345 41472 :=
  splitThree (r:=34345) (h:=41472) (l02695 L) (l07225 L) (l02696 L)


theorem branch02020 {P : Nat → Prop} (L : Laws P) : AtRow P 13609 20736 :=
  splitTwo (r:=13609) (h:=20736) (branch02018 L) (branch02019 L)


theorem branch02021 {P : Nat → Prop} (L : Laws P) : AtRow P 3241 10368 :=
  splitTwo (r:=3241) (h:=10368) (branch02017 L) (branch02020 L)


theorem branch02022 {P : Nat → Prop} (L : Laws P) : AtRow P 30889 41472 :=
  splitThree (r:=30889) (h:=41472) (l07226 L) (l07227 L) (l07228 L)


theorem branch02023 {P : Nat → Prop} (L : Laws P) : AtRow P 10153 20736 :=
  splitTwo (r:=10153) (h:=20736) (l00892 L) (branch02022 L)


theorem branch02024 {P : Nat → Prop} (L : Laws P) : AtRow P 20521 41472 :=
  splitThree (r:=20521) (h:=41472) (l07229 L) (l07230 L) (l07231 L)


theorem branch02025 {P : Nat → Prop} (L : Laws P) : AtRow P 41257 41472 :=
  splitThree (r:=41257) (h:=41472) (l07232 L) (l07233 L) (l07234 L)


theorem branch02026 {P : Nat → Prop} (L : Laws P) : AtRow P 20521 20736 :=
  splitTwo (r:=20521) (h:=20736) (branch02024 L) (branch02025 L)


theorem branch02027 {P : Nat → Prop} (L : Laws P) : AtRow P 10153 10368 :=
  splitTwo (r:=10153) (h:=10368) (branch02023 L) (branch02026 L)


theorem branch02028 {P : Nat → Prop} (L : Laws P) : AtRow P 3241 3456 :=
  splitThree (r:=3241) (h:=3456) (branch02021 L) (l00219 L) (branch02027 L)


theorem branch02029 {P : Nat → Prop} (L : Laws P) : AtRow P 937 1152 :=
  splitThree (r:=937) (h:=1152) (branch01999 L) (branch02015 L) (branch02028 L)


theorem branch02030 {P : Nat → Prop} (L : Laws P) : AtRow P 361 576 :=
  splitTwo (r:=361) (h:=576) (branch01983 L) (branch02029 L)


theorem branch02031 {P : Nat → Prop} (L : Laws P) : AtRow P 73 288 :=
  splitTwo (r:=73) (h:=288) (branch01941 L) (branch02030 L)


theorem branch02032 {P : Nat → Prop} (L : Laws P) : AtRow P 217 41472 :=
  splitThree (r:=217) (h:=41472) (l02697 L) (l02698 L) (l02699 L)


theorem branch02033 {P : Nat → Prop} (L : Laws P) : AtRow P 14041 41472 :=
  splitThree (r:=14041) (h:=41472) (l02706 L) (l02707 L) (l07235 L)


theorem branch02034 {P : Nat → Prop} (L : Laws P) : AtRow P 27865 1492992 :=
  splitThree (r:=27865) (h:=1492992) (l11608 L) (l11609 L) (l11854 L)


theorem branch02035 {P : Nat → Prop} (L : Laws P) : AtRow P 27865 746496 :=
  splitTwo (r:=27865) (h:=746496) (branch02034 L) (l11207 L)


theorem branch02036 {P : Nat → Prop} (L : Laws P) : AtRow P 27865 248832 :=
  splitThree (r:=27865) (h:=248832) (branch02035 L) (l10180 L) (l10181 L)


theorem branch02037 {P : Nat → Prop} (L : Laws P) : AtRow P 857305 1492992 :=
  splitThree (r:=857305) (h:=1492992) (l11613 L) (l11855 L) (l11614 L)


theorem branch02038 {P : Nat → Prop} (L : Laws P) : AtRow P 110809 746496 :=
  splitTwo (r:=110809) (h:=746496) (l11209 L) (branch02037 L)


theorem branch02039 {P : Nat → Prop} (L : Laws P) : AtRow P 110809 248832 :=
  splitThree (r:=110809) (h:=248832) (branch02038 L) (l10184 L) (l10185 L)


theorem branch02040 {P : Nat → Prop} (L : Laws P) : AtRow P 691417 1492992 :=
  splitThree (r:=691417) (h:=1492992) (l11610 L) (l11611 L) (l11612 L)


theorem branch02041 {P : Nat → Prop} (L : Laws P) : AtRow P 691417 746496 :=
  splitTwo (r:=691417) (h:=746496) (branch02040 L) (l11208 L)


theorem branch02042 {P : Nat → Prop} (L : Laws P) : AtRow P 193753 248832 :=
  splitThree (r:=193753) (h:=248832) (l10182 L) (l10183 L) (branch02041 L)


theorem branch02043 {P : Nat → Prop} (L : Laws P) : AtRow P 27865 82944 :=
  splitThree (r:=27865) (h:=82944) (branch02036 L) (branch02039 L) (branch02042 L)


theorem branch02044 {P : Nat → Prop} (L : Laws P) : AtRow P 69337 82944 :=
  splitThree (r:=69337) (h:=82944) (l09467 L) (l09466 L) (l09468 L)


theorem branch02045 {P : Nat → Prop} (L : Laws P) : AtRow P 27865 41472 :=
  splitTwo (r:=27865) (h:=41472) (branch02043 L) (branch02044 L)


theorem branch02046 {P : Nat → Prop} (L : Laws P) : AtRow P 217 13824 :=
  splitThree (r:=217) (h:=13824) (branch02032 L) (branch02033 L) (branch02045 L)


theorem branch02047 {P : Nat → Prop} (L : Laws P) : AtRow P 4825 41472 :=
  splitThree (r:=4825) (h:=41472) (l02740 L) (l02741 L) (l02742 L)


theorem branch02048 {P : Nat → Prop} (L : Laws P) : AtRow P 60121 124416 :=
  splitTwo (r:=60121) (h:=124416) (l09473 L) (l09474 L)


theorem branch02049 {P : Nat → Prop} (L : Laws P) : AtRow P 18649 41472 :=
  splitThree (r:=18649) (h:=41472) (l02752 L) (branch02048 L) (l07273 L)


theorem branch02050 {P : Nat → Prop} (L : Laws P) : AtRow P 32473 41472 :=
  splitThree (r:=32473) (h:=41472) (l07270 L) (l07271 L) (l07272 L)


theorem branch02051 {P : Nat → Prop} (L : Laws P) : AtRow P 4825 13824 :=
  splitThree (r:=4825) (h:=13824) (branch02047 L) (branch02049 L) (branch02050 L)


theorem branch02052 {P : Nat → Prop} (L : Laws P) : AtRow P 9433 41472 :=
  splitThree (r:=9433) (h:=41472) (l02790 L) (l02791 L) (l02792 L)


theorem branch02053 {P : Nat → Prop} (L : Laws P) : AtRow P 23257 41472 :=
  splitThree (r:=23257) (h:=41472) (l02775 L) (l02776 L) (l02777 L)


theorem branch02054 {P : Nat → Prop} (L : Laws P) : AtRow P 37081 41472 :=
  splitThree (r:=37081) (h:=41472) (l02787 L) (l02788 L) (l02789 L)


theorem branch02055 {P : Nat → Prop} (L : Laws P) : AtRow P 9433 13824 :=
  splitThree (r:=9433) (h:=13824) (branch02052 L) (branch02053 L) (branch02054 L)


theorem branch02056 {P : Nat → Prop} (L : Laws P) : AtRow P 217 4608 :=
  splitThree (r:=217) (h:=4608) (branch02046 L) (branch02051 L) (branch02055 L)


theorem branch02057 {P : Nat → Prop} (L : Laws P) : AtRow P 2521 41472 :=
  splitThree (r:=2521) (h:=41472) (l02772 L) (l02773 L) (l02774 L)


theorem branch02058 {P : Nat → Prop} (L : Laws P) : AtRow P 16345 41472 :=
  splitThree (r:=16345) (h:=41472) (l02784 L) (l02785 L) (l02786 L)


theorem branch02059 {P : Nat → Prop} (L : Laws P) : AtRow P 30169 41472 :=
  splitThree (r:=30169) (h:=41472) (l02793 L) (l02794 L) (l02795 L)


theorem branch02060 {P : Nat → Prop} (L : Laws P) : AtRow P 2521 13824 :=
  splitThree (r:=2521) (h:=13824) (branch02057 L) (branch02058 L) (branch02059 L)


theorem branch02061 {P : Nat → Prop} (L : Laws P) : AtRow P 7129 41472 :=
  splitThree (r:=7129) (h:=41472) (l07237 L) (l07238 L) (l07239 L)


theorem branch02062 {P : Nat → Prop} (L : Laws P) : AtRow P 20953 41472 :=
  splitThree (r:=20953) (h:=41472) (l02700 L) (l02701 L) (l02702 L)


theorem branch02063 {P : Nat → Prop} (L : Laws P) : AtRow P 34777 41472 :=
  splitThree (r:=34777) (h:=41472) (l07236 L) (l02708 L) (l02709 L)


theorem branch02064 {P : Nat → Prop} (L : Laws P) : AtRow P 7129 13824 :=
  splitThree (r:=7129) (h:=13824) (branch02061 L) (branch02062 L) (branch02063 L)


theorem branch02065 {P : Nat → Prop} (L : Laws P) : AtRow P 11737 41472 :=
  splitThree (r:=11737) (h:=41472) (l02737 L) (l02738 L) (l02739 L)


theorem branch02066 {P : Nat → Prop} (L : Laws P) : AtRow P 25561 41472 :=
  splitThree (r:=25561) (h:=41472) (l02743 L) (l02744 L) (l02745 L)


theorem branch02067 {P : Nat → Prop} (L : Laws P) : AtRow P 39385 41472 :=
  splitThree (r:=39385) (h:=41472) (l02753 L) (l02754 L) (l02755 L)


theorem branch02068 {P : Nat → Prop} (L : Laws P) : AtRow P 11737 13824 :=
  splitThree (r:=11737) (h:=13824) (branch02065 L) (branch02066 L) (branch02067 L)


theorem branch02069 {P : Nat → Prop} (L : Laws P) : AtRow P 2521 4608 :=
  splitThree (r:=2521) (h:=4608) (branch02060 L) (branch02064 L) (branch02068 L)


theorem branch02070 {P : Nat → Prop} (L : Laws P) : AtRow P 217 2304 :=
  splitTwo (r:=217) (h:=2304) (branch02056 L) (branch02069 L)


theorem branch02071 {P : Nat → Prop} (L : Laws P) : AtRow P 1369 41472 :=
  splitThree (r:=1369) (h:=41472) (l02734 L) (l02735 L) (l02736 L)


theorem branch02072 {P : Nat → Prop} (L : Laws P) : AtRow P 15193 41472 :=
  splitThree (r:=15193) (h:=41472) (l02746 L) (l02747 L) (l02748 L)


theorem branch02073 {P : Nat → Prop} (L : Laws P) : AtRow P 29017 41472 :=
  splitThree (r:=29017) (h:=41472) (l02749 L) (l02750 L) (l02751 L)


theorem branch02074 {P : Nat → Prop} (L : Laws P) : AtRow P 1369 13824 :=
  splitThree (r:=1369) (h:=13824) (branch02071 L) (branch02072 L) (branch02073 L)


theorem branch02075 {P : Nat → Prop} (L : Laws P) : AtRow P 5977 41472 :=
  splitThree (r:=5977) (h:=41472) (l02781 L) (l02782 L) (l02783 L)


theorem branch02076 {P : Nat → Prop} (L : Laws P) : AtRow P 19801 41472 :=
  splitThree (r:=19801) (h:=41472) (l02796 L) (l02797 L) (l02798 L)


theorem branch02077 {P : Nat → Prop} (L : Laws P) : AtRow P 33625 41472 :=
  splitThree (r:=33625) (h:=41472) (l02778 L) (l02779 L) (l02780 L)


theorem branch02078 {P : Nat → Prop} (L : Laws P) : AtRow P 5977 13824 :=
  splitThree (r:=5977) (h:=13824) (branch02075 L) (branch02076 L) (branch02077 L)


theorem branch02079 {P : Nat → Prop} (L : Laws P) : AtRow P 24409 41472 :=
  splitThree (r:=24409) (h:=41472) (l02703 L) (l02704 L) (l02705 L)


theorem branch02080 {P : Nat → Prop} (L : Laws P) : AtRow P 38233 248832 :=
  splitThree (r:=38233) (h:=248832) (l10919 L) (l10186 L) (l10187 L)


theorem branch02081 {P : Nat → Prop} (L : Laws P) : AtRow P 38233 124416 :=
  splitTwo (r:=38233) (h:=124416) (branch02080 L) (l09469 L)


theorem branch02082 {P : Nat → Prop} (L : Laws P) : AtRow P 121177 746496 :=
  splitTwo (r:=121177) (h:=746496) (l11210 L) (l11211 L)


theorem branch02083 {P : Nat → Prop} (L : Laws P) : AtRow P 370009 746496 :=
  splitTwo (r:=370009) (h:=746496) (l11212 L) (l11213 L)


theorem branch02084 {P : Nat → Prop} (L : Laws P) : AtRow P 121177 248832 :=
  splitThree (r:=121177) (h:=248832) (branch02082 L) (branch02083 L) (l10188 L)


theorem branch02085 {P : Nat → Prop} (L : Laws P) : AtRow P 121177 124416 :=
  splitTwo (r:=121177) (h:=124416) (branch02084 L) (l09470 L)


theorem branch02086 {P : Nat → Prop} (L : Laws P) : AtRow P 38233 41472 :=
  splitThree (r:=38233) (h:=41472) (branch02081 L) (l02710 L) (branch02085 L)


theorem branch02087 {P : Nat → Prop} (L : Laws P) : AtRow P 10585 13824 :=
  splitThree (r:=10585) (h:=13824) (l00893 L) (branch02079 L) (branch02086 L)


theorem branch02088 {P : Nat → Prop} (L : Laws P) : AtRow P 1369 4608 :=
  splitThree (r:=1369) (h:=4608) (branch02074 L) (branch02078 L) (branch02087 L)


theorem branch02089 {P : Nat → Prop} (L : Laws P) : AtRow P 3673 13824 :=
  splitThree (r:=3673) (h:=13824) (l00895 L) (l00896 L) (l00894 L)


theorem branch02090 {P : Nat → Prop} (L : Laws P) : AtRow P 8281 13824 :=
  splitThree (r:=8281) (h:=13824) (l00904 L) (l00902 L) (l00903 L)


theorem branch02091 {P : Nat → Prop} (L : Laws P) : AtRow P 12889 13824 :=
  splitThree (r:=12889) (h:=13824) (l00905 L) (l00906 L) (l00907 L)


theorem branch02092 {P : Nat → Prop} (L : Laws P) : AtRow P 3673 4608 :=
  splitThree (r:=3673) (h:=4608) (branch02089 L) (branch02090 L) (branch02091 L)


theorem branch02093 {P : Nat → Prop} (L : Laws P) : AtRow P 1369 2304 :=
  splitTwo (r:=1369) (h:=2304) (branch02088 L) (branch02092 L)


theorem branch02094 {P : Nat → Prop} (L : Laws P) : AtRow P 217 1152 :=
  splitTwo (r:=217) (h:=1152) (branch02070 L) (branch02093 L)


theorem branch02095 {P : Nat → Prop} (L : Laws P) : AtRow P 793 41472 :=
  splitThree (r:=793) (h:=41472) (l02764 L) (l07284 L) (l07285 L)


theorem branch02096 {P : Nat → Prop} (L : Laws P) : AtRow P 14617 41472 :=
  splitThree (r:=14617) (h:=41472) (l02766 L) (l02767 L) (l02768 L)


theorem branch02097 {P : Nat → Prop} (L : Laws P) : AtRow P 28441 41472 :=
  splitThree (r:=28441) (h:=41472) (l07291 L) (l07292 L) (l07293 L)


theorem branch02098 {P : Nat → Prop} (L : Laws P) : AtRow P 793 13824 :=
  splitThree (r:=793) (h:=13824) (branch02095 L) (branch02096 L) (branch02097 L)


theorem branch02099 {P : Nat → Prop} (L : Laws P) : AtRow P 7705 41472 :=
  splitThree (r:=7705) (h:=41472) (l07288 L) (l07289 L) (l07290 L)


theorem branch02100 {P : Nat → Prop} (L : Laws P) : AtRow P 21529 41472 :=
  splitThree (r:=21529) (h:=41472) (l07286 L) (l02765 L) (l07287 L)


theorem branch02101 {P : Nat → Prop} (L : Laws P) : AtRow P 35353 41472 :=
  splitThree (r:=35353) (h:=41472) (l02769 L) (l02770 L) (l02771 L)


theorem branch02102 {P : Nat → Prop} (L : Laws P) : AtRow P 7705 13824 :=
  splitThree (r:=7705) (h:=13824) (branch02099 L) (branch02100 L) (branch02101 L)


theorem branch02103 {P : Nat → Prop} (L : Laws P) : AtRow P 793 6912 :=
  splitTwo (r:=793) (h:=6912) (branch02098 L) (branch02102 L)


theorem branch02104 {P : Nat → Prop} (L : Laws P) : AtRow P 3097 41472 :=
  splitThree (r:=3097) (h:=41472) (l02756 L) (l07274 L) (l07275 L)


theorem branch02105 {P : Nat → Prop} (L : Laws P) : AtRow P 16921 41472 :=
  splitThree (r:=16921) (h:=41472) (l02758 L) (l07278 L) (l07279 L)


theorem branch02106 {P : Nat → Prop} (L : Laws P) : AtRow P 30745 41472 :=
  splitThree (r:=30745) (h:=41472) (l02762 L) (l02763 L) (l07283 L)


theorem branch02107 {P : Nat → Prop} (L : Laws P) : AtRow P 3097 13824 :=
  splitThree (r:=3097) (h:=13824) (branch02104 L) (branch02105 L) (branch02106 L)


theorem branch02108 {P : Nat → Prop} (L : Laws P) : AtRow P 10009 41472 :=
  splitThree (r:=10009) (h:=41472) (l02760 L) (l07282 L) (l02761 L)


theorem branch02109 {P : Nat → Prop} (L : Laws P) : AtRow P 23833 41472 :=
  splitThree (r:=23833) (h:=41472) (l07276 L) (l02757 L) (l07277 L)


theorem branch02110 {P : Nat → Prop} (L : Laws P) : AtRow P 37657 41472 :=
  splitThree (r:=37657) (h:=41472) (l07280 L) (l02759 L) (l07281 L)


theorem branch02111 {P : Nat → Prop} (L : Laws P) : AtRow P 10009 13824 :=
  splitThree (r:=10009) (h:=13824) (branch02108 L) (branch02109 L) (branch02110 L)


theorem branch02112 {P : Nat → Prop} (L : Laws P) : AtRow P 3097 6912 :=
  splitTwo (r:=3097) (h:=6912) (branch02107 L) (branch02111 L)


theorem branch02113 {P : Nat → Prop} (L : Laws P) : AtRow P 12313 41472 :=
  splitThree (r:=12313) (h:=41472) (l02711 L) (l07240 L) (l07241 L)


theorem branch02114 {P : Nat → Prop} (L : Laws P) : AtRow P 74521 248832 :=
  splitThree (r:=74521) (h:=248832) (l10920 L) (l10921 L) (l10189 L)


theorem branch02115 {P : Nat → Prop} (L : Laws P) : AtRow P 198937 248832 :=
  splitThree (r:=198937) (h:=248832) (l10190 L) (l10922 L) (l10923 L)


theorem branch02116 {P : Nat → Prop} (L : Laws P) : AtRow P 74521 124416 :=
  splitTwo (r:=74521) (h:=124416) (branch02114 L) (branch02115 L)


theorem branch02117 {P : Nat → Prop} (L : Laws P) : AtRow P 115993 248832 :=
  splitThree (r:=115993) (h:=248832) (l10924 L) (l10925 L) (l10191 L)


theorem branch02118 {P : Nat → Prop} (L : Laws P) : AtRow P 240409 248832 :=
  splitThree (r:=240409) (h:=248832) (l10192 L) (l10926 L) (l10927 L)


theorem branch02119 {P : Nat → Prop} (L : Laws P) : AtRow P 115993 124416 :=
  splitTwo (r:=115993) (h:=124416) (branch02117 L) (branch02118 L)


theorem branch02120 {P : Nat → Prop} (L : Laws P) : AtRow P 33049 41472 :=
  splitThree (r:=33049) (h:=41472) (l07242 L) (branch02116 L) (branch02119 L)


theorem branch02121 {P : Nat → Prop} (L : Laws P) : AtRow P 12313 20736 :=
  splitTwo (r:=12313) (h:=20736) (branch02113 L) (branch02120 L)


theorem branch02122 {P : Nat → Prop} (L : Laws P) : AtRow P 19225 41472 :=
  splitThree (r:=19225) (h:=41472) (l07243 L) (l02712 L) (l07244 L)


theorem branch02123 {P : Nat → Prop} (L : Laws P) : AtRow P 39961 41472 :=
  splitThree (r:=39961) (h:=41472) (l07245 L) (l07246 L) (l02713 L)


theorem branch02124 {P : Nat → Prop} (L : Laws P) : AtRow P 19225 20736 :=
  splitTwo (r:=19225) (h:=20736) (branch02122 L) (branch02123 L)


theorem branch02125 {P : Nat → Prop} (L : Laws P) : AtRow P 5401 6912 :=
  splitThree (r:=5401) (h:=6912) (l00456 L) (branch02121 L) (branch02124 L)


theorem branch02126 {P : Nat → Prop} (L : Laws P) : AtRow P 793 2304 :=
  splitThree (r:=793) (h:=2304) (branch02103 L) (branch02112 L) (branch02125 L)


theorem branch02127 {P : Nat → Prop} (L : Laws P) : AtRow P 1945 6912 :=
  splitThree (r:=1945) (h:=6912) (l00455 L) (l00458 L) (l00457 L)


theorem branch02128 {P : Nat → Prop} (L : Laws P) : AtRow P 4249 6912 :=
  splitThree (r:=4249) (h:=6912) (l00463 L) (l00462 L) (l00464 L)


theorem branch02129 {P : Nat → Prop} (L : Laws P) : AtRow P 6553 6912 :=
  splitThree (r:=6553) (h:=6912) (l00460 L) (l00459 L) (l00461 L)


theorem branch02130 {P : Nat → Prop} (L : Laws P) : AtRow P 1945 2304 :=
  splitThree (r:=1945) (h:=2304) (branch02127 L) (branch02128 L) (branch02129 L)


theorem branch02131 {P : Nat → Prop} (L : Laws P) : AtRow P 793 1152 :=
  splitTwo (r:=793) (h:=1152) (branch02126 L) (branch02130 L)


theorem branch02132 {P : Nat → Prop} (L : Laws P) : AtRow P 217 576 :=
  splitTwo (r:=217) (h:=576) (branch02094 L) (branch02131 L)


theorem branch02133 {P : Nat → Prop} (L : Laws P) : AtRow P 505 1152 :=
  splitThree (r:=505) (h:=1152) (l00138 L) (l00139 L) (l00137 L)


theorem branch02134 {P : Nat → Prop} (L : Laws P) : AtRow P 21817 41472 :=
  splitThree (r:=21817) (h:=41472) (l02714 L) (l07247 L) (l07248 L)


theorem branch02135 {P : Nat → Prop} (L : Laws P) : AtRow P 1081 20736 :=
  splitTwo (r:=1081) (h:=20736) (l00897 L) (branch02134 L)


theorem branch02136 {P : Nat → Prop} (L : Laws P) : AtRow P 94393 124416 :=
  splitTwo (r:=94393) (h:=124416) (l09471 L) (l09472 L)


theorem branch02137 {P : Nat → Prop} (L : Laws P) : AtRow P 11449 41472 :=
  splitThree (r:=11449) (h:=41472) (l07249 L) (l02715 L) (branch02136 L)


theorem branch02138 {P : Nat → Prop} (L : Laws P) : AtRow P 529849 746496 :=
  splitTwo (r:=529849) (h:=746496) (l11214 L) (l11215 L)


theorem branch02139 {P : Nat → Prop} (L : Laws P) : AtRow P 32185 248832 :=
  splitThree (r:=32185) (h:=248832) (l10193 L) (l10928 L) (branch02138 L)


theorem branch02140 {P : Nat → Prop} (L : Laws P) : AtRow P 156601 1492992 :=
  splitThree (r:=156601) (h:=1492992) (l11615 L) (l11616 L) (l11617 L)


theorem branch02141 {P : Nat → Prop} (L : Laws P) : AtRow P 156601 746496 :=
  splitTwo (r:=156601) (h:=746496) (branch02140 L) (l11216 L)


theorem branch02142 {P : Nat → Prop} (L : Laws P) : AtRow P 156601 248832 :=
  splitThree (r:=156601) (h:=248832) (branch02141 L) (l10194 L) (l10929 L)


theorem branch02143 {P : Nat → Prop} (L : Laws P) : AtRow P 32185 124416 :=
  splitTwo (r:=32185) (h:=124416) (branch02139 L) (branch02142 L)


theorem branch02144 {P : Nat → Prop} (L : Laws P) : AtRow P 32185 41472 :=
  splitThree (r:=32185) (h:=41472) (branch02143 L) (l07250 L) (l02716 L)


theorem branch02145 {P : Nat → Prop} (L : Laws P) : AtRow P 11449 20736 :=
  splitTwo (r:=11449) (h:=20736) (branch02137 L) (branch02144 L)


theorem branch02146 {P : Nat → Prop} (L : Laws P) : AtRow P 1081 10368 :=
  splitTwo (r:=1081) (h:=10368) (branch02135 L) (branch02145 L)


theorem branch02147 {P : Nat → Prop} (L : Laws P) : AtRow P 4537 41472 :=
  splitThree (r:=4537) (h:=41472) (l02717 L) (l07251 L) (l07252 L)


theorem branch02148 {P : Nat → Prop} (L : Laws P) : AtRow P 25273 41472 :=
  splitThree (r:=25273) (h:=41472) (l07253 L) (l02718 L) (l07254 L)


theorem branch02149 {P : Nat → Prop} (L : Laws P) : AtRow P 4537 20736 :=
  splitTwo (r:=4537) (h:=20736) (branch02147 L) (branch02148 L)


theorem branch02150 {P : Nat → Prop} (L : Laws P) : AtRow P 35641 41472 :=
  splitThree (r:=35641) (h:=41472) (l02719 L) (l07255 L) (l07256 L)


theorem branch02151 {P : Nat → Prop} (L : Laws P) : AtRow P 14905 20736 :=
  splitTwo (r:=14905) (h:=20736) (l00898 L) (branch02150 L)


theorem branch02152 {P : Nat → Prop} (L : Laws P) : AtRow P 4537 10368 :=
  splitTwo (r:=4537) (h:=10368) (branch02149 L) (branch02151 L)


theorem branch02153 {P : Nat → Prop} (L : Laws P) : AtRow P 1081 3456 :=
  splitThree (r:=1081) (h:=3456) (branch02146 L) (branch02152 L) (l00220 L)


theorem branch02154 {P : Nat → Prop} (L : Laws P) : AtRow P 2233 41472 :=
  splitThree (r:=2233) (h:=41472) (l02720 L) (l07257 L) (l02721 L)


theorem branch02155 {P : Nat → Prop} (L : Laws P) : AtRow P 16057 41472 :=
  splitThree (r:=16057) (h:=41472) (l07260 L) (l02729 L) (l07261 L)


theorem branch02156 {P : Nat → Prop} (L : Laws P) : AtRow P 29881 41472 :=
  splitThree (r:=29881) (h:=41472) (l07267 L) (l02731 L) (l07268 L)


theorem branch02157 {P : Nat → Prop} (L : Laws P) : AtRow P 2233 13824 :=
  splitThree (r:=2233) (h:=13824) (branch02154 L) (branch02155 L) (branch02156 L)


theorem branch02158 {P : Nat → Prop} (L : Laws P) : AtRow P 9145 41472 :=
  splitThree (r:=9145) (h:=41472) (l02730 L) (l07265 L) (l07266 L)


theorem branch02159 {P : Nat → Prop} (L : Laws P) : AtRow P 22969 41472 :=
  splitThree (r:=22969) (h:=41472) (l02722 L) (l02723 L) (l07258 L)


theorem branch02160 {P : Nat → Prop} (L : Laws P) : AtRow P 36793 41472 :=
  splitThree (r:=36793) (h:=41472) (l07262 L) (l07263 L) (l07264 L)


theorem branch02161 {P : Nat → Prop} (L : Laws P) : AtRow P 9145 13824 :=
  splitThree (r:=9145) (h:=13824) (branch02158 L) (branch02159 L) (branch02160 L)


theorem branch02162 {P : Nat → Prop} (L : Laws P) : AtRow P 2233 6912 :=
  splitTwo (r:=2233) (h:=6912) (branch02157 L) (branch02161 L)


theorem branch02163 {P : Nat → Prop} (L : Laws P) : AtRow P 5689 13824 :=
  splitThree (r:=5689) (h:=13824) (l00900 L) (l00901 L) (l00899 L)


theorem branch02164 {P : Nat → Prop} (L : Laws P) : AtRow P 12601 41472 :=
  splitThree (r:=12601) (h:=41472) (l07259 L) (l02724 L) (l02725 L)


theorem branch02165 {P : Nat → Prop} (L : Laws P) : AtRow P 26425 41472 :=
  splitThree (r:=26425) (h:=41472) (l02726 L) (l02727 L) (l02728 L)


theorem branch02166 {P : Nat → Prop} (L : Laws P) : AtRow P 40249 41472 :=
  splitThree (r:=40249) (h:=41472) (l02732 L) (l02733 L) (l07269 L)


theorem branch02167 {P : Nat → Prop} (L : Laws P) : AtRow P 12601 13824 :=
  splitThree (r:=12601) (h:=13824) (branch02164 L) (branch02165 L) (branch02166 L)


theorem branch02168 {P : Nat → Prop} (L : Laws P) : AtRow P 5689 6912 :=
  splitTwo (r:=5689) (h:=6912) (branch02163 L) (branch02167 L)


theorem branch02169 {P : Nat → Prop} (L : Laws P) : AtRow P 2233 3456 :=
  splitTwo (r:=2233) (h:=3456) (branch02162 L) (branch02168 L)


theorem branch02170 {P : Nat → Prop} (L : Laws P) : AtRow P 3385 41472 :=
  splitThree (r:=3385) (h:=41472) (l02799 L) (l02800 L) (l02801 L)


theorem branch02171 {P : Nat → Prop} (L : Laws P) : AtRow P 17209 41472 :=
  splitThree (r:=17209) (h:=41472) (l02804 L) (l02805 L) (l02806 L)


theorem branch02172 {P : Nat → Prop} (L : Laws P) : AtRow P 31033 41472 :=
  splitThree (r:=31033) (h:=41472) (l02807 L) (l02808 L) (l02809 L)


theorem branch02173 {P : Nat → Prop} (L : Laws P) : AtRow P 3385 13824 :=
  splitThree (r:=3385) (h:=13824) (branch02170 L) (branch02171 L) (branch02172 L)


theorem branch02174 {P : Nat → Prop} (L : Laws P) : AtRow P 10297 13824 :=
  splitThree (r:=10297) (h:=13824) (l00910 L) (l00908 L) (l00909 L)


theorem branch02175 {P : Nat → Prop} (L : Laws P) : AtRow P 3385 6912 :=
  splitTwo (r:=3385) (h:=6912) (branch02173 L) (branch02174 L)


theorem branch02176 {P : Nat → Prop} (L : Laws P) : AtRow P 6841 41472 :=
  splitThree (r:=6841) (h:=41472) (l02802 L) (l07300 L) (l07301 L)


theorem branch02177 {P : Nat → Prop} (L : Laws P) : AtRow P 20665 41472 :=
  splitThree (r:=20665) (h:=41472) (l07304 L) (l07305 L) (l02810 L)


theorem branch02178 {P : Nat → Prop} (L : Laws P) : AtRow P 34489 41472 :=
  splitThree (r:=34489) (h:=41472) (l07297 L) (l07298 L) (l07299 L)


theorem branch02179 {P : Nat → Prop} (L : Laws P) : AtRow P 6841 13824 :=
  splitThree (r:=6841) (h:=13824) (branch02176 L) (branch02177 L) (branch02178 L)


theorem branch02180 {P : Nat → Prop} (L : Laws P) : AtRow P 13753 41472 :=
  splitThree (r:=13753) (h:=41472) (l07294 L) (l07295 L) (l07296 L)


theorem branch02181 {P : Nat → Prop} (L : Laws P) : AtRow P 27577 41472 :=
  splitThree (r:=27577) (h:=41472) (l07302 L) (l02803 L) (l07303 L)


theorem branch02182 {P : Nat → Prop} (L : Laws P) : AtRow P 41401 41472 :=
  splitThree (r:=41401) (h:=41472) (l02811 L) (l07306 L) (l07307 L)


theorem branch02183 {P : Nat → Prop} (L : Laws P) : AtRow P 13753 13824 :=
  splitThree (r:=13753) (h:=13824) (branch02180 L) (branch02181 L) (branch02182 L)


theorem branch02184 {P : Nat → Prop} (L : Laws P) : AtRow P 6841 6912 :=
  splitTwo (r:=6841) (h:=6912) (branch02179 L) (branch02183 L)


theorem branch02185 {P : Nat → Prop} (L : Laws P) : AtRow P 3385 3456 :=
  splitTwo (r:=3385) (h:=3456) (branch02175 L) (branch02184 L)


theorem branch02186 {P : Nat → Prop} (L : Laws P) : AtRow P 1081 1152 :=
  splitThree (r:=1081) (h:=1152) (branch02153 L) (branch02169 L) (branch02185 L)


theorem branch02187 {P : Nat → Prop} (L : Laws P) : AtRow P 505 576 :=
  splitTwo (r:=505) (h:=576) (branch02133 L) (branch02186 L)


theorem branch02188 {P : Nat → Prop} (L : Laws P) : AtRow P 217 288 :=
  splitTwo (r:=217) (h:=288) (branch02132 L) (branch02187 L)


theorem branch02189 {P : Nat → Prop} (L : Laws P) : AtRow P 73 144 :=
  splitTwo (r:=73) (h:=144) (branch02031 L) (branch02188 L)


theorem branch02190 {P : Nat → Prop} (L : Laws P) : AtRow P 1 72 :=
  splitTwo (r:=1) (h:=72) (branch01940 L) (branch02189 L)


theorem branch02191 {P : Nat → Prop} (L : Laws P) : AtRow P 49 576 :=
  splitThree (r:=49) (h:=576) (l00069 L) (l00071 L) (l00070 L)


theorem branch02192 {P : Nat → Prop} (L : Laws P) : AtRow P 337 41472 :=
  splitThree (r:=337) (h:=41472) (l07309 L) (l07310 L) (l07311 L)


theorem branch02193 {P : Nat → Prop} (L : Laws P) : AtRow P 14161 41472 :=
  splitThree (r:=14161) (h:=41472) (l02845 L) (l02846 L) (l02847 L)


theorem branch02194 {P : Nat → Prop} (L : Laws P) : AtRow P 27985 41472 :=
  splitThree (r:=27985) (h:=41472) (l02852 L) (l07317 L) (l07318 L)


theorem branch02195 {P : Nat → Prop} (L : Laws P) : AtRow P 337 13824 :=
  splitThree (r:=337) (h:=13824) (branch02192 L) (branch02193 L) (branch02194 L)


theorem branch02196 {P : Nat → Prop} (L : Laws P) : AtRow P 7249 41472 :=
  splitThree (r:=7249) (h:=41472) (l07315 L) (l07316 L) (l02851 L)


theorem branch02197 {P : Nat → Prop} (L : Laws P) : AtRow P 21073 41472 :=
  splitThree (r:=21073) (h:=41472) (l07312 L) (l07313 L) (l07314 L)


theorem branch02198 {P : Nat → Prop} (L : Laws P) : AtRow P 34897 41472 :=
  splitThree (r:=34897) (h:=41472) (l02848 L) (l02849 L) (l02850 L)


theorem branch02199 {P : Nat → Prop} (L : Laws P) : AtRow P 7249 13824 :=
  splitThree (r:=7249) (h:=13824) (branch02196 L) (branch02197 L) (branch02198 L)


theorem branch02200 {P : Nat → Prop} (L : Laws P) : AtRow P 337 6912 :=
  splitTwo (r:=337) (h:=6912) (branch02195 L) (branch02199 L)


theorem branch02201 {P : Nat → Prop} (L : Laws P) : AtRow P 3793 41472 :=
  splitThree (r:=3793) (h:=41472) (l02842 L) (l02843 L) (l02844 L)


theorem branch02202 {P : Nat → Prop} (L : Laws P) : AtRow P 31441 41472 :=
  splitThree (r:=31441) (h:=41472) (l02839 L) (l02840 L) (l02841 L)


theorem branch02203 {P : Nat → Prop} (L : Laws P) : AtRow P 3793 13824 :=
  splitThree (r:=3793) (h:=13824) (branch02201 L) (l00915 L) (branch02202 L)


theorem branch02204 {P : Nat → Prop} (L : Laws P) : AtRow P 10705 13824 :=
  splitThree (r:=10705) (h:=13824) (l00913 L) (l00914 L) (l00916 L)


theorem branch02205 {P : Nat → Prop} (L : Laws P) : AtRow P 3793 6912 :=
  splitTwo (r:=3793) (h:=6912) (branch02203 L) (branch02204 L)


theorem branch02206 {P : Nat → Prop} (L : Laws P) : AtRow P 337 3456 :=
  splitTwo (r:=337) (h:=3456) (branch02200 L) (branch02205 L)


theorem branch02207 {P : Nat → Prop} (L : Laws P) : AtRow P 1489 13824 :=
  splitThree (r:=1489) (h:=13824) (l00917 L) (l00918 L) (l00919 L)


theorem branch02208 {P : Nat → Prop} (L : Laws P) : AtRow P 8401 41472 :=
  splitThree (r:=8401) (h:=41472) (l02873 L) (l02874 L) (l07326 L)


theorem branch02209 {P : Nat → Prop} (L : Laws P) : AtRow P 22225 41472 :=
  splitThree (r:=22225) (h:=41472) (l01343 L) (l02860 L) (l02861 L)


theorem branch02210 {P : Nat → Prop} (L : Laws P) : AtRow P 36049 41472 :=
  splitThree (r:=36049) (h:=41472) (l02870 L) (l02871 L) (l02872 L)


theorem branch02211 {P : Nat → Prop} (L : Laws P) : AtRow P 8401 13824 :=
  splitThree (r:=8401) (h:=13824) (branch02208 L) (branch02209 L) (branch02210 L)


theorem branch02212 {P : Nat → Prop} (L : Laws P) : AtRow P 1489 6912 :=
  splitTwo (r:=1489) (h:=6912) (branch02207 L) (branch02211 L)


theorem branch02213 {P : Nat → Prop} (L : Laws P) : AtRow P 4945 41472 :=
  splitThree (r:=4945) (h:=41472) (l02866 L) (l07324 L) (l02867 L)


theorem branch02214 {P : Nat → Prop} (L : Laws P) : AtRow P 18769 41472 :=
  splitThree (r:=18769) (h:=41472) (l07327 L) (l07328 L) (l02875 L)


theorem branch02215 {P : Nat → Prop} (L : Laws P) : AtRow P 32593 41472 :=
  splitThree (r:=32593) (h:=41472) (l02864 L) (l02865 L) (l01345 L)


theorem branch02216 {P : Nat → Prop} (L : Laws P) : AtRow P 4945 13824 :=
  splitThree (r:=4945) (h:=13824) (branch02213 L) (branch02214 L) (branch02215 L)


theorem branch02217 {P : Nat → Prop} (L : Laws P) : AtRow P 11857 41472 :=
  splitThree (r:=11857) (h:=41472) (l02862 L) (l01344 L) (l02863 L)


theorem branch02218 {P : Nat → Prop} (L : Laws P) : AtRow P 25681 41472 :=
  splitThree (r:=25681) (h:=41472) (l02868 L) (l02869 L) (l07325 L)


theorem branch02219 {P : Nat → Prop} (L : Laws P) : AtRow P 39505 41472 :=
  splitThree (r:=39505) (h:=41472) (l02876 L) (l07329 L) (l07330 L)


theorem branch02220 {P : Nat → Prop} (L : Laws P) : AtRow P 11857 13824 :=
  splitThree (r:=11857) (h:=13824) (branch02217 L) (branch02218 L) (branch02219 L)


theorem branch02221 {P : Nat → Prop} (L : Laws P) : AtRow P 4945 6912 :=
  splitTwo (r:=4945) (h:=6912) (branch02216 L) (branch02220 L)


theorem branch02222 {P : Nat → Prop} (L : Laws P) : AtRow P 1489 3456 :=
  splitTwo (r:=1489) (h:=3456) (branch02212 L) (branch02221 L)


theorem branch02223 {P : Nat → Prop} (L : Laws P) : AtRow P 2641 41472 :=
  splitThree (r:=2641) (h:=41472) (l02824 L) (l02825 L) (l02826 L)


theorem branch02224 {P : Nat → Prop} (L : Laws P) : AtRow P 23377 41472 :=
  splitThree (r:=23377) (h:=41472) (l02827 L) (l02828 L) (l02829 L)


theorem branch02225 {P : Nat → Prop} (L : Laws P) : AtRow P 2641 20736 :=
  splitTwo (r:=2641) (h:=20736) (branch02223 L) (branch02224 L)


theorem branch02226 {P : Nat → Prop} (L : Laws P) : AtRow P 13009 41472 :=
  splitThree (r:=13009) (h:=41472) (l02830 L) (l02831 L) (l02832 L)


theorem branch02227 {P : Nat → Prop} (L : Laws P) : AtRow P 13009 20736 :=
  splitTwo (r:=13009) (h:=20736) (branch02226 L) (l00911 L)


theorem branch02228 {P : Nat → Prop} (L : Laws P) : AtRow P 2641 10368 :=
  splitTwo (r:=2641) (h:=10368) (branch02225 L) (branch02227 L)


theorem branch02229 {P : Nat → Prop} (L : Laws P) : AtRow P 9553 41472 :=
  splitThree (r:=9553) (h:=41472) (l02833 L) (l02834 L) (l02835 L)


theorem branch02230 {P : Nat → Prop} (L : Laws P) : AtRow P 30289 41472 :=
  splitThree (r:=30289) (h:=41472) (l02836 L) (l02837 L) (l02838 L)


theorem branch02231 {P : Nat → Prop} (L : Laws P) : AtRow P 9553 20736 :=
  splitTwo (r:=9553) (h:=20736) (branch02229 L) (branch02230 L)


theorem branch02232 {P : Nat → Prop} (L : Laws P) : AtRow P 40657 248832 :=
  splitThree (r:=40657) (h:=248832) (l10195 L) (l10196 L) (l10197 L)


theorem branch02233 {P : Nat → Prop} (L : Laws P) : AtRow P 165073 248832 :=
  splitThree (r:=165073) (h:=248832) (l10198 L) (l10199 L) (l10200 L)


theorem branch02234 {P : Nat → Prop} (L : Laws P) : AtRow P 40657 124416 :=
  splitTwo (r:=40657) (h:=124416) (branch02232 L) (branch02233 L)


theorem branch02235 {P : Nat → Prop} (L : Laws P) : AtRow P 295736017 322486272 :=
  splitTwo (r:=295736017) (h:=322486272) (l12180 L) (l12181 L)


theorem branch02236 {P : Nat → Prop} (L : Laws P) : AtRow P 80745169 107495424 :=
  splitThree (r:=80745169) (h:=107495424) (l12177 L) (l12170 L) (branch02235 L)


theorem branch02237 {P : Nat → Prop} (L : Laws P) : AtRow P 26997457 53747712 :=
  splitTwo (r:=26997457) (h:=53747712) (l12126 L) (branch02236 L)


theorem branch02238 {P : Nat → Prop} (L : Laws P) : AtRow P 123601 26873856 :=
  splitTwo (r:=123601) (h:=26873856) (l12080 L) (branch02237 L)


theorem branch02239 {P : Nat → Prop} (L : Laws P) : AtRow P 123601 8957952 :=
  splitThree (r:=123601) (h:=8957952) (branch02238 L) (l11992 L) (l11993 L)


theorem branch02240 {P : Nat → Prop} (L : Laws P) : AtRow P 94182097 644972544 :=
  splitThree (r:=94182097) (h:=644972544) (l12185 L) (l12186 L) (l12187 L)


theorem branch02241 {P : Nat → Prop} (L : Laws P) : AtRow P 94182097 322486272 :=
  splitTwo (r:=94182097) (h:=322486272) (branch02240 L) (l12182 L)


theorem branch02242 {P : Nat → Prop} (L : Laws P) : AtRow P 94182097 107495424 :=
  splitThree (r:=94182097) (h:=107495424) (branch02241 L) (l12178 L) (l12171 L)


theorem branch02243 {P : Nat → Prop} (L : Laws P) : AtRow P 40434385 53747712 :=
  splitTwo (r:=40434385) (h:=53747712) (l12127 L) (branch02242 L)


theorem branch02244 {P : Nat → Prop} (L : Laws P) : AtRow P 13560529 26873856 :=
  splitTwo (r:=13560529) (h:=26873856) (l12081 L) (branch02243 L)


theorem branch02245 {P : Nat → Prop} (L : Laws P) : AtRow P 4602577 8957952 :=
  splitThree (r:=4602577) (h:=8957952) (l11994 L) (branch02244 L) (l11995 L)


theorem branch02246 {P : Nat → Prop} (L : Laws P) : AtRow P 123601 4478976 :=
  splitTwo (r:=123601) (h:=4478976) (branch02239 L) (branch02245 L)


theorem branch02247 {P : Nat → Prop} (L : Laws P) : AtRow P 123601 1492992 :=
  splitThree (r:=123601) (h:=1492992) (branch02246 L) (l11618 L) (l11619 L)


theorem branch02248 {P : Nat → Prop} (L : Laws P) : AtRow P 123601 746496 :=
  splitTwo (r:=123601) (h:=746496) (branch02247 L) (l11217 L)


theorem branch02249 {P : Nat → Prop} (L : Laws P) : AtRow P 123601 248832 :=
  splitThree (r:=123601) (h:=248832) (branch02248 L) (l10201 L) (l10202 L)


theorem branch02250 {P : Nat → Prop} (L : Laws P) : AtRow P 225192145 322486272 :=
  splitTwo (r:=225192145) (h:=322486272) (l12183 L) (l12184 L)


theorem branch02251 {P : Nat → Prop} (L : Laws P) : AtRow P 10201297 107495424 :=
  splitThree (r:=10201297) (h:=107495424) (l12179 L) (l12172 L) (branch02250 L)


theorem branch02252 {P : Nat → Prop} (L : Laws P) : AtRow P 10201297 53747712 :=
  splitTwo (r:=10201297) (h:=53747712) (branch02251 L) (l12128 L)


theorem branch02253 {P : Nat → Prop} (L : Laws P) : AtRow P 10201297 26873856 :=
  splitTwo (r:=10201297) (h:=26873856) (branch02252 L) (l12082 L)


theorem branch02254 {P : Nat → Prop} (L : Laws P) : AtRow P 1243345 8957952 :=
  splitThree (r:=1243345) (h:=8957952) (l11996 L) (branch02253 L) (l11997 L)


theorem branch02255 {P : Nat → Prop} (L : Laws P) : AtRow P 1243345 4478976 :=
  splitTwo (r:=1243345) (h:=4478976) (branch02254 L) (l11911 L)


theorem branch02256 {P : Nat → Prop} (L : Laws P) : AtRow P 1243345 1492992 :=
  splitThree (r:=1243345) (h:=1492992) (branch02255 L) (l11620 L) (l11621 L)


theorem branch02257 {P : Nat → Prop} (L : Laws P) : AtRow P 496849 746496 :=
  splitTwo (r:=496849) (h:=746496) (l11218 L) (branch02256 L)


theorem branch02258 {P : Nat → Prop} (L : Laws P) : AtRow P 248017 248832 :=
  splitThree (r:=248017) (h:=248832) (l10203 L) (branch02257 L) (l10204 L)


theorem branch02259 {P : Nat → Prop} (L : Laws P) : AtRow P 123601 124416 :=
  splitTwo (r:=123601) (h:=124416) (branch02249 L) (branch02258 L)


theorem branch02260 {P : Nat → Prop} (L : Laws P) : AtRow P 40657 41472 :=
  splitThree (r:=40657) (h:=41472) (branch02234 L) (l07308 L) (branch02259 L)


theorem branch02261 {P : Nat → Prop} (L : Laws P) : AtRow P 19921 20736 :=
  splitTwo (r:=19921) (h:=20736) (l00912 L) (branch02260 L)


theorem branch02262 {P : Nat → Prop} (L : Laws P) : AtRow P 9553 10368 :=
  splitTwo (r:=9553) (h:=10368) (branch02231 L) (branch02261 L)


theorem branch02263 {P : Nat → Prop} (L : Laws P) : AtRow P 2641 3456 :=
  splitThree (r:=2641) (h:=3456) (branch02228 L) (l00222 L) (branch02262 L)


theorem branch02264 {P : Nat → Prop} (L : Laws P) : AtRow P 337 1152 :=
  splitThree (r:=337) (h:=1152) (branch02206 L) (branch02222 L) (branch02263 L)


theorem branch02265 {P : Nat → Prop} (L : Laws P) : AtRow P 4369 41472 :=
  splitThree (r:=4369) (h:=41472) (l02812 L) (l02813 L) (l02814 L)


theorem branch02266 {P : Nat → Prop} (L : Laws P) : AtRow P 25105 41472 :=
  splitThree (r:=25105) (h:=41472) (l02815 L) (l02816 L) (l02817 L)


theorem branch02267 {P : Nat → Prop} (L : Laws P) : AtRow P 4369 20736 :=
  splitTwo (r:=4369) (h:=20736) (branch02265 L) (branch02266 L)


theorem branch02268 {P : Nat → Prop} (L : Laws P) : AtRow P 4369 10368 :=
  splitTwo (r:=4369) (h:=10368) (branch02267 L) (l00465 L)


theorem branch02269 {P : Nat → Prop} (L : Laws P) : AtRow P 18193 41472 :=
  splitThree (r:=18193) (h:=41472) (l02818 L) (l02819 L) (l02820 L)


theorem branch02270 {P : Nat → Prop} (L : Laws P) : AtRow P 38929 41472 :=
  splitThree (r:=38929) (h:=41472) (l02821 L) (l02822 L) (l02823 L)


theorem branch02271 {P : Nat → Prop} (L : Laws P) : AtRow P 18193 20736 :=
  splitTwo (r:=18193) (h:=20736) (branch02269 L) (branch02270 L)


theorem branch02272 {P : Nat → Prop} (L : Laws P) : AtRow P 7825 10368 :=
  splitTwo (r:=7825) (h:=10368) (l00466 L) (branch02271 L)


theorem branch02273 {P : Nat → Prop} (L : Laws P) : AtRow P 913 3456 :=
  splitThree (r:=913) (h:=3456) (l00221 L) (branch02268 L) (branch02272 L)


theorem branch02274 {P : Nat → Prop} (L : Laws P) : AtRow P 15889 41472 :=
  splitThree (r:=15889) (h:=41472) (l02853 L) (l07319 L) (l07320 L)


theorem branch02275 {P : Nat → Prop} (L : Laws P) : AtRow P 36625 41472 :=
  splitThree (r:=36625) (h:=41472) (l07321 L) (l07322 L) (l07323 L)


theorem branch02276 {P : Nat → Prop} (L : Laws P) : AtRow P 15889 20736 :=
  splitTwo (r:=15889) (h:=20736) (branch02274 L) (branch02275 L)


theorem branch02277 {P : Nat → Prop} (L : Laws P) : AtRow P 5521 10368 :=
  splitTwo (r:=5521) (h:=10368) (l00467 L) (branch02276 L)


theorem branch02278 {P : Nat → Prop} (L : Laws P) : AtRow P 8977 41472 :=
  splitThree (r:=8977) (h:=41472) (l02854 L) (l02855 L) (l02856 L)


theorem branch02279 {P : Nat → Prop} (L : Laws P) : AtRow P 29713 41472 :=
  splitThree (r:=29713) (h:=41472) (l02857 L) (l02858 L) (l02859 L)


theorem branch02280 {P : Nat → Prop} (L : Laws P) : AtRow P 8977 20736 :=
  splitTwo (r:=8977) (h:=20736) (branch02278 L) (branch02279 L)


theorem branch02281 {P : Nat → Prop} (L : Laws P) : AtRow P 8977 10368 :=
  splitTwo (r:=8977) (h:=10368) (branch02280 L) (l00468 L)


theorem branch02282 {P : Nat → Prop} (L : Laws P) : AtRow P 2065 3456 :=
  splitThree (r:=2065) (h:=3456) (l00223 L) (branch02277 L) (branch02281 L)


theorem branch02283 {P : Nat → Prop} (L : Laws P) : AtRow P 3217 6912 :=
  splitThree (r:=3217) (h:=6912) (l00469 L) (l00471 L) (l00470 L)


theorem branch02284 {P : Nat → Prop} (L : Laws P) : AtRow P 6673 41472 :=
  splitThree (r:=6673) (h:=41472) (l01346 L) (l07332 L) (l02882 L)


theorem branch02285 {P : Nat → Prop} (L : Laws P) : AtRow P 20497 41472 :=
  splitThree (r:=20497) (h:=41472) (l02884 L) (l07334 L) (l02885 L)


theorem branch02286 {P : Nat → Prop} (L : Laws P) : AtRow P 34321 41472 :=
  splitThree (r:=34321) (h:=41472) (l02879 L) (l02880 L) (l02881 L)


theorem branch02287 {P : Nat → Prop} (L : Laws P) : AtRow P 6673 13824 :=
  splitThree (r:=6673) (h:=13824) (branch02284 L) (branch02285 L) (branch02286 L)


theorem branch02288 {P : Nat → Prop} (L : Laws P) : AtRow P 13585 41472 :=
  splitThree (r:=13585) (h:=41472) (l07331 L) (l02877 L) (l02878 L)


theorem branch02289 {P : Nat → Prop} (L : Laws P) : AtRow P 27409 41472 :=
  splitThree (r:=27409) (h:=41472) (l02883 L) (l01347 L) (l07333 L)


theorem branch02290 {P : Nat → Prop} (L : Laws P) : AtRow P 41233 41472 :=
  splitThree (r:=41233) (h:=41472) (l02886 L) (l02887 L) (l07335 L)


theorem branch02291 {P : Nat → Prop} (L : Laws P) : AtRow P 13585 13824 :=
  splitThree (r:=13585) (h:=13824) (branch02288 L) (branch02289 L) (branch02290 L)


theorem branch02292 {P : Nat → Prop} (L : Laws P) : AtRow P 6673 6912 :=
  splitTwo (r:=6673) (h:=6912) (branch02287 L) (branch02291 L)


theorem branch02293 {P : Nat → Prop} (L : Laws P) : AtRow P 3217 3456 :=
  splitTwo (r:=3217) (h:=3456) (branch02283 L) (branch02292 L)


theorem branch02294 {P : Nat → Prop} (L : Laws P) : AtRow P 913 1152 :=
  splitThree (r:=913) (h:=1152) (branch02273 L) (branch02282 L) (branch02293 L)


theorem branch02295 {P : Nat → Prop} (L : Laws P) : AtRow P 337 576 :=
  splitTwo (r:=337) (h:=576) (branch02264 L) (branch02294 L)


theorem branch02296 {P : Nat → Prop} (L : Laws P) : AtRow P 49 288 :=
  splitTwo (r:=49) (h:=288) (branch02191 L) (branch02295 L)


theorem branch02297 {P : Nat → Prop} (L : Laws P) : AtRow P 49 144 :=
  splitTwo (r:=49) (h:=144) (branch02296 L) (l00024 L)


theorem branch02298 {P : Nat → Prop} (L : Laws P) : AtRow P 121 1152 :=
  splitThree (r:=121) (h:=1152) (l00140 L) (l00141 L) (l00142 L)


theorem branch02299 {P : Nat → Prop} (L : Laws P) : AtRow P 697 41472 :=
  splitThree (r:=697) (h:=41472) (l02950 L) (l02951 L) (l02952 L)


theorem branch02300 {P : Nat → Prop} (L : Laws P) : AtRow P 21433 41472 :=
  splitThree (r:=21433) (h:=41472) (l02953 L) (l02954 L) (l02955 L)


theorem branch02301 {P : Nat → Prop} (L : Laws P) : AtRow P 697 20736 :=
  splitTwo (r:=697) (h:=20736) (branch02299 L) (branch02300 L)


theorem branch02302 {P : Nat → Prop} (L : Laws P) : AtRow P 11065 41472 :=
  splitThree (r:=11065) (h:=41472) (l02956 L) (l02957 L) (l02958 L)


theorem branch02303 {P : Nat → Prop} (L : Laws P) : AtRow P 11065 20736 :=
  splitTwo (r:=11065) (h:=20736) (branch02302 L) (l00930 L)


theorem branch02304 {P : Nat → Prop} (L : Laws P) : AtRow P 697 10368 :=
  splitTwo (r:=697) (h:=10368) (branch02301 L) (branch02303 L)


theorem branch02305 {P : Nat → Prop} (L : Laws P) : AtRow P 7609 41472 :=
  splitThree (r:=7609) (h:=41472) (l07382 L) (l02959 L) (l07383 L)


theorem branch02306 {P : Nat → Prop} (L : Laws P) : AtRow P 28345 41472 :=
  splitThree (r:=28345) (h:=41472) (l02960 L) (l02961 L) (l02962 L)


theorem branch02307 {P : Nat → Prop} (L : Laws P) : AtRow P 7609 20736 :=
  splitTwo (r:=7609) (h:=20736) (branch02305 L) (branch02306 L)


theorem branch02308 {P : Nat → Prop} (L : Laws P) : AtRow P 38713 41472 :=
  splitThree (r:=38713) (h:=41472) (l07384 L) (l02963 L) (l07385 L)


theorem branch02309 {P : Nat → Prop} (L : Laws P) : AtRow P 17977 20736 :=
  splitTwo (r:=17977) (h:=20736) (l00931 L) (branch02308 L)


theorem branch02310 {P : Nat → Prop} (L : Laws P) : AtRow P 7609 10368 :=
  splitTwo (r:=7609) (h:=10368) (branch02307 L) (branch02309 L)


theorem branch02311 {P : Nat → Prop} (L : Laws P) : AtRow P 697 3456 :=
  splitThree (r:=697) (h:=3456) (branch02304 L) (l00227 L) (branch02310 L)


theorem branch02312 {P : Nat → Prop} (L : Laws P) : AtRow P 1849 41472 :=
  splitThree (r:=1849) (h:=41472) (l07336 L) (l02888 L) (l02889 L)


theorem branch02313 {P : Nat → Prop} (L : Laws P) : AtRow P 1849 20736 :=
  splitTwo (r:=1849) (h:=20736) (branch02312 L) (l00920 L)


theorem branch02314 {P : Nat → Prop} (L : Laws P) : AtRow P 12217 41472 :=
  splitThree (r:=12217) (h:=41472) (l02890 L) (l02891 L) (l07337 L)


theorem branch02315 {P : Nat → Prop} (L : Laws P) : AtRow P 32953 41472 :=
  splitThree (r:=32953) (h:=41472) (l07338 L) (l02892 L) (l02893 L)


theorem branch02316 {P : Nat → Prop} (L : Laws P) : AtRow P 12217 20736 :=
  splitTwo (r:=12217) (h:=20736) (branch02314 L) (branch02315 L)


theorem branch02317 {P : Nat → Prop} (L : Laws P) : AtRow P 1849 10368 :=
  splitTwo (r:=1849) (h:=10368) (branch02313 L) (branch02316 L)


theorem branch02318 {P : Nat → Prop} (L : Laws P) : AtRow P 29497 41472 :=
  splitThree (r:=29497) (h:=41472) (l07339 L) (l02894 L) (l02895 L)


theorem branch02319 {P : Nat → Prop} (L : Laws P) : AtRow P 8761 20736 :=
  splitTwo (r:=8761) (h:=20736) (l00921 L) (branch02318 L)


theorem branch02320 {P : Nat → Prop} (L : Laws P) : AtRow P 19129 41472 :=
  splitThree (r:=19129) (h:=41472) (l07340 L) (l07341 L) (l02896 L)


theorem branch02321 {P : Nat → Prop} (L : Laws P) : AtRow P 39865 41472 :=
  splitThree (r:=39865) (h:=41472) (l02897 L) (l07342 L) (l07343 L)


theorem branch02322 {P : Nat → Prop} (L : Laws P) : AtRow P 19129 20736 :=
  splitTwo (r:=19129) (h:=20736) (branch02320 L) (branch02321 L)


theorem branch02323 {P : Nat → Prop} (L : Laws P) : AtRow P 8761 10368 :=
  splitTwo (r:=8761) (h:=10368) (branch02319 L) (branch02322 L)


theorem branch02324 {P : Nat → Prop} (L : Laws P) : AtRow P 1849 3456 :=
  splitThree (r:=1849) (h:=3456) (branch02317 L) (l00224 L) (branch02323 L)


theorem branch02325 {P : Nat → Prop} (L : Laws P) : AtRow P 3001 41472 :=
  splitThree (r:=3001) (h:=41472) (l07375 L) (l02933 L) (l07376 L)


theorem branch02326 {P : Nat → Prop} (L : Laws P) : AtRow P 16825 41472 :=
  splitThree (r:=16825) (h:=41472) (l02940 L) (l02941 L) (l02942 L)


theorem branch02327 {P : Nat → Prop} (L : Laws P) : AtRow P 30649 41472 :=
  splitThree (r:=30649) (h:=41472) (l07380 L) (l02948 L) (l01352 L)


theorem branch02328 {P : Nat → Prop} (L : Laws P) : AtRow P 3001 13824 :=
  splitThree (r:=3001) (h:=13824) (branch02325 L) (branch02326 L) (branch02327 L)


theorem branch02329 {P : Nat → Prop} (L : Laws P) : AtRow P 9913 41472 :=
  splitThree (r:=9913) (h:=41472) (l02946 L) (l01351 L) (l02947 L)


theorem branch02330 {P : Nat → Prop} (L : Laws P) : AtRow P 23737 41472 :=
  splitThree (r:=23737) (h:=41472) (l07377 L) (l07378 L) (l07379 L)


theorem branch02331 {P : Nat → Prop} (L : Laws P) : AtRow P 37561 41472 :=
  splitThree (r:=37561) (h:=41472) (l02943 L) (l02944 L) (l02945 L)


theorem branch02332 {P : Nat → Prop} (L : Laws P) : AtRow P 9913 13824 :=
  splitThree (r:=9913) (h:=13824) (branch02329 L) (branch02330 L) (branch02331 L)


theorem branch02333 {P : Nat → Prop} (L : Laws P) : AtRow P 3001 6912 :=
  splitTwo (r:=3001) (h:=6912) (branch02328 L) (branch02332 L)


theorem branch02334 {P : Nat → Prop} (L : Laws P) : AtRow P 6457 41472 :=
  splitThree (r:=6457) (h:=41472) (l02937 L) (l02938 L) (l02939 L)


theorem branch02335 {P : Nat → Prop} (L : Laws P) : AtRow P 20281 41472 :=
  splitThree (r:=20281) (h:=41472) (l01353 L) (l07381 L) (l02949 L)


theorem branch02336 {P : Nat → Prop} (L : Laws P) : AtRow P 34105 41472 :=
  splitThree (r:=34105) (h:=41472) (l02934 L) (l02935 L) (l02936 L)


theorem branch02337 {P : Nat → Prop} (L : Laws P) : AtRow P 6457 13824 :=
  splitThree (r:=6457) (h:=13824) (branch02334 L) (branch02335 L) (branch02336 L)


theorem branch02338 {P : Nat → Prop} (L : Laws P) : AtRow P 13369 13824 :=
  splitThree (r:=13369) (h:=13824) (l00927 L) (l00928 L) (l00929 L)


theorem branch02339 {P : Nat → Prop} (L : Laws P) : AtRow P 6457 6912 :=
  splitTwo (r:=6457) (h:=6912) (branch02337 L) (branch02338 L)


theorem branch02340 {P : Nat → Prop} (L : Laws P) : AtRow P 3001 3456 :=
  splitTwo (r:=3001) (h:=3456) (branch02333 L) (branch02339 L)


theorem branch02341 {P : Nat → Prop} (L : Laws P) : AtRow P 697 1152 :=
  splitThree (r:=697) (h:=1152) (branch02311 L) (branch02324 L) (branch02340 L)


theorem branch02342 {P : Nat → Prop} (L : Laws P) : AtRow P 121 576 :=
  splitTwo (r:=121) (h:=576) (branch02298 L) (branch02341 L)


theorem branch02343 {P : Nat → Prop} (L : Laws P) : AtRow P 409 6912 :=
  splitThree (r:=409) (h:=6912) (l00474 L) (l00476 L) (l00475 L)


theorem branch02344 {P : Nat → Prop} (L : Laws P) : AtRow P 3865 746496 :=
  splitTwo (r:=3865) (h:=746496) (l11221 L) (l11222 L)


theorem branch02345 {P : Nat → Prop} (L : Laws P) : AtRow P 3865 248832 :=
  splitThree (r:=3865) (h:=248832) (branch02344 L) (l10213 L) (l10214 L)


theorem branch02346 {P : Nat → Prop} (L : Laws P) : AtRow P 3865 124416 :=
  splitTwo (r:=3865) (h:=124416) (branch02345 L) (l09477 L)


theorem branch02347 {P : Nat → Prop} (L : Laws P) : AtRow P 86809 248832 :=
  splitThree (r:=86809) (h:=248832) (l10215 L) (l10216 L) (l10217 L)


theorem branch02348 {P : Nat → Prop} (L : Laws P) : AtRow P 211225 248832 :=
  splitThree (r:=211225) (h:=248832) (l10218 L) (l10219 L) (l10220 L)


theorem branch02349 {P : Nat → Prop} (L : Laws P) : AtRow P 86809 124416 :=
  splitTwo (r:=86809) (h:=124416) (branch02347 L) (branch02348 L)


theorem branch02350 {P : Nat → Prop} (L : Laws P) : AtRow P 3865 41472 :=
  splitThree (r:=3865) (h:=41472) (branch02346 L) (l02908 L) (branch02349 L)


theorem branch02351 {P : Nat → Prop} (L : Laws P) : AtRow P 17689 41472 :=
  splitThree (r:=17689) (h:=41472) (l02910 L) (l01348 L) (l02911 L)


theorem branch02352 {P : Nat → Prop} (L : Laws P) : AtRow P 778009 1492992 :=
  splitThree (r:=778009) (h:=1492992) (l11622 L) (l11623 L) (l11624 L)


theorem branch02353 {P : Nat → Prop} (L : Laws P) : AtRow P 31513 746496 :=
  splitTwo (r:=31513) (h:=746496) (l11219 L) (branch02352 L)


theorem branch02354 {P : Nat → Prop} (L : Laws P) : AtRow P 31513 248832 :=
  splitThree (r:=31513) (h:=248832) (branch02353 L) (l10211 L) (l10930 L)


theorem branch02355 {P : Nat → Prop} (L : Laws P) : AtRow P 1151257 1492992 :=
  splitThree (r:=1151257) (h:=1492992) (l11625 L) (l11626 L) (l11627 L)


theorem branch02356 {P : Nat → Prop} (L : Laws P) : AtRow P 404761 746496 :=
  splitTwo (r:=404761) (h:=746496) (l11220 L) (branch02355 L)


theorem branch02357 {P : Nat → Prop} (L : Laws P) : AtRow P 155929 248832 :=
  splitThree (r:=155929) (h:=248832) (l10931 L) (branch02356 L) (l10212 L)


theorem branch02358 {P : Nat → Prop} (L : Laws P) : AtRow P 31513 124416 :=
  splitTwo (r:=31513) (h:=124416) (branch02354 L) (branch02357 L)


theorem branch02359 {P : Nat → Prop} (L : Laws P) : AtRow P 31513 41472 :=
  splitThree (r:=31513) (h:=41472) (branch02358 L) (l07366 L) (l02907 L)


theorem branch02360 {P : Nat → Prop} (L : Laws P) : AtRow P 3865 13824 :=
  splitThree (r:=3865) (h:=13824) (branch02350 L) (branch02351 L) (branch02359 L)


theorem branch02361 {P : Nat → Prop} (L : Laws P) : AtRow P 10777 41472 :=
  splitThree (r:=10777) (h:=41472) (l07364 L) (l02906 L) (l07365 L)


theorem branch02362 {P : Nat → Prop} (L : Laws P) : AtRow P 190489 248832 :=
  splitThree (r:=190489) (h:=248832) (l10221 L) (l10222 L) (l10223 L)


theorem branch02363 {P : Nat → Prop} (L : Laws P) : AtRow P 66073 124416 :=
  splitTwo (r:=66073) (h:=124416) (l09478 L) (branch02362 L)


theorem branch02364 {P : Nat → Prop} (L : Laws P) : AtRow P 24601 41472 :=
  splitThree (r:=24601) (h:=41472) (l07367 L) (branch02363 L) (l02909 L)


theorem branch02365 {P : Nat → Prop} (L : Laws P) : AtRow P 38425 41472 :=
  splitThree (r:=38425) (h:=41472) (l02912 L) (l02913 L) (l01349 L)


theorem branch02366 {P : Nat → Prop} (L : Laws P) : AtRow P 10777 13824 :=
  splitThree (r:=10777) (h:=13824) (branch02361 L) (branch02364 L) (branch02365 L)


theorem branch02367 {P : Nat → Prop} (L : Laws P) : AtRow P 3865 6912 :=
  splitTwo (r:=3865) (h:=6912) (branch02360 L) (branch02366 L)


theorem branch02368 {P : Nat → Prop} (L : Laws P) : AtRow P 409 3456 :=
  splitTwo (r:=409) (h:=3456) (branch02343 L) (branch02367 L)


theorem branch02369 {P : Nat → Prop} (L : Laws P) : AtRow P 15385 41472 :=
  splitThree (r:=15385) (h:=41472) (l02964 L) (l02965 L) (l02966 L)


theorem branch02370 {P : Nat → Prop} (L : Laws P) : AtRow P 36121 41472 :=
  splitThree (r:=36121) (h:=41472) (l02967 L) (l02968 L) (l02969 L)


theorem branch02371 {P : Nat → Prop} (L : Laws P) : AtRow P 15385 20736 :=
  splitTwo (r:=15385) (h:=20736) (branch02369 L) (branch02370 L)


theorem branch02372 {P : Nat → Prop} (L : Laws P) : AtRow P 5017 10368 :=
  splitTwo (r:=5017) (h:=10368) (l00477 L) (branch02371 L)


theorem branch02373 {P : Nat → Prop} (L : Laws P) : AtRow P 8473 41472 :=
  splitThree (r:=8473) (h:=41472) (l02970 L) (l02971 L) (l02972 L)


theorem branch02374 {P : Nat → Prop} (L : Laws P) : AtRow P 29209 41472 :=
  splitThree (r:=29209) (h:=41472) (l02973 L) (l02974 L) (l02975 L)


theorem branch02375 {P : Nat → Prop} (L : Laws P) : AtRow P 8473 20736 :=
  splitTwo (r:=8473) (h:=20736) (branch02373 L) (branch02374 L)


theorem branch02376 {P : Nat → Prop} (L : Laws P) : AtRow P 8473 10368 :=
  splitTwo (r:=8473) (h:=10368) (branch02375 L) (l00478 L)


theorem branch02377 {P : Nat → Prop} (L : Laws P) : AtRow P 1561 3456 :=
  splitThree (r:=1561) (h:=3456) (l00228 L) (branch02372 L) (branch02376 L)


theorem branch02378 {P : Nat → Prop} (L : Laws P) : AtRow P 6169 41472 :=
  splitThree (r:=6169) (h:=41472) (l07354 L) (l07355 L) (l07356 L)


theorem branch02379 {P : Nat → Prop} (L : Laws P) : AtRow P 26905 41472 :=
  splitThree (r:=26905) (h:=41472) (l07357 L) (l07358 L) (l07359 L)


end PrincipiaOneFamily
