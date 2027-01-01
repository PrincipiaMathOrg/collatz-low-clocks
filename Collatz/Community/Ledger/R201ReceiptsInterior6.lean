-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R201ReceiptsInteriorCore

namespace CollatzConjecture.R201ReceiptsInterior6
open CollatzConjecture.R201ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_1056 (z : Nat) :
    Floor LowDonors (1813451970758804173359154 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6005008918572809) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1057 (z : Nat) :
    Floor LowDonors (402989326835287370844466 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1303170338229) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1059 (z : Nat) :
    Floor LowDonors (2417935961011738348080946 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558097077) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1061 (z : Nat) :
    Floor LowDonors (537319102447047641174578 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449832) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1062 (z : Nat) :
    Floor LowDonors (3223914614682291234705970 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852699003) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1063 (z : Nat) :
    Floor LowDonors (50373665854410837970738 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293686) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1064 (z : Nat) :
    Floor LowDonors (3223914614682303314301490 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852699013) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1066 (z : Nat) :
    Floor LowDonors (805978653670576711569970 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174753) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1068 (z : Nat) :
    Floor LowDonors (1020066733551818682176050 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 844454379174293) (alpha := 2137450604396544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1069 (z : Nat) :
    Floor LowDonors (4722531173851013616178 + 11953490159763789447168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3909511014694) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1070 (z : Nat) :
    Floor LowDonors (453362992689698848728370 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821595) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1072 (z : Nat) :
    Floor LowDonors (201494663417644237343026 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587375) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1073 (z : Nat) :
    Floor LowDonors (113340748172423713654834 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 375313057410794) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1074 (z : Nat) :
    Floor LowDonors (2417935961011708149092146 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558096977) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1076 (z : Nat) :
    Floor LowDonors (134329775611761887318578 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862457) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1077 (z : Nat) :
    Floor LowDonors (453362992689698292201778 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1303170338229) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1078 (z : Nat) :
    Floor LowDonors (1891145448708289141042 + 4786794979138807529472 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 195696272027) (alpha := 495338913792)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1079 (z : Nat) :
    Floor LowDonors (4197805487867582571826 + 10625324586456701730816 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803901) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1080 (z : Nat) :
    Floor LowDonors (37780249390808422403890 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470265) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1082 (z : Nat) :
    Floor LowDonors (21251390282329738332466 + 53790705718937052512256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235131) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1083 (z : Nat) :
    Floor LowDonors (12593416463602485596722 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362705854) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1084 (z : Nat) :
    Floor LowDonors (100747331708821508493874 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646842) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1086 (z : Nat) :
    Floor LowDonors (2040133467103637596312114 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1688908758348587) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1088 (z : Nat) :
    Floor LowDonors (3782290897416578282290 + 9573589958277615058944 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 195696272027) (alpha := 495338913792)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1089 (z : Nat) :
    Floor LowDonors (598370239630357111090 + 1514571848868138319872 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 195696272027) (alpha := 495338913792)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1091 (z : Nat) :
    Floor LowDonors (4298552819576410536186418 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803598689) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1092 (z : Nat) :
    Floor LowDonors (1208967980505869149889842 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639524267) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1094 (z : Nat) :
    Floor LowDonors (3223914614682254995919410 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852698973) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1097 (z : Nat) :
    Floor LowDonors (3223914614682317809816114 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852699025) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1098 (z : Nat) :
    Floor LowDonors (2417935961011739136772402 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279048538) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1100 (z : Nat) :
    Floor LowDonors (1020066733551827664009010 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1688908758348601) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1101 (z : Nat) :
    Floor LowDonors (3223914614682294035040562 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705398011) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1102 (z : Nat) :
    Floor LowDonors (2720177956138188059838514 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9007513377859154) (alpha := 22799473113563136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1104 (z : Nat) :
    Floor LowDonors (340022244517274313909298 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_49842)
    .b124416_49842Path
    (r := Row314JointInterior.b124416_49842[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2199099945764) (alpha := 5566277615616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1105 (z : Nat) :
    Floor LowDonors (102121854230247726944818 + 258486928873495606591488 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 84540789516639) (alpha := 213986410758144)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1106 (z : Nat) :
    Floor LowDonors (537319102447041440265010 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215612) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1107 (z : Nat) :
    Floor LowDonors (11953907033810431414834 + 30257271966902092038144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9895949755947) (alpha := 25048249270272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1108 (z : Nat) :
    Floor LowDonors (1208967980505869568853810 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117565) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1109 (z : Nat) :
    Floor LowDonors (4298552819576331716825650 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803598624) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1110 (z : Nat) :
    Floor LowDonors (3223914614685366861558322 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213175386) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1111 (z : Nat) :
    Floor LowDonors (268659551224742274491698 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475451848) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1112 (z : Nat) :
    Floor LowDonors (4611846849648783922 + 11673330234144325632 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 954470461) (alpha := 2415919104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1113 (z : Nat) :
    Floor LowDonors (498079459741921099570 + 1260719665287587168256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12885351242) (alpha := 32614907904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1114 (z : Nat) :
    Floor LowDonors (1681018176630808154674 + 4254928870345606692864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1391617934430) (alpha := 3522410053632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1116 (z : Nat) :
    Floor LowDonors (45387490769027316958258 + 114883079499331380707328 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21744030223) (alpha := 55037657088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1117 (z : Nat) :
    Floor LowDonors (88647442908093483058 + 224381014647131602944 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 293544408042) (alpha := 743008370688)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1124 (z : Nat) :
    Floor LowDonors (1147575075244409851480882 + 2904698108822600835661824 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 29687849267808) (alpha := 75144747810816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1125 (z : Nat) :
    Floor LowDonors (10625695141151874615346 + 26895352859468526256128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 35185599132218) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1127 (z : Nat) :
    Floor LowDonors (7969271355863881763122 + 20171514644601394692096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_35506)
    .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2545254564) (alpha := 6442450944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1129 (z : Nat) :
    Floor LowDonors (340022244516858967564594 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8796399783052) (alpha := 22265110462464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1130 (z : Nat) :
    Floor LowDonors (17930860550693733975346 + 45385907950353138057216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_35506)
    .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2545254564) (alpha := 6442450944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1131 (z : Nat) :
    Floor LowDonors (49193033063518849330 + 124515522497539473408 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 81448146141) (alpha := 206158430208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1133 (z : Nat) :
    Floor LowDonors (787088528974210544434 + 1992248359960631574528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_35506)
    .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2545254564) (alpha := 6442450944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1134 (z : Nat) :
    Floor LowDonors (1049451371966608270642 + 2656331146614175432704 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6787345509) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1136 (z : Nat) :
    Floor LowDonors (664105946322950147890 + 1680959553716782891008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2199099945765) (alpha := 5566277615616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1137 (z : Nat) :
    Floor LowDonors (15938542711751004965170 + 40343029289202789384192 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1649324959324) (alpha := 4174708211712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1139 (z : Nat) :
    Floor LowDonors (255016683387959671063090 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 824662479660) (alpha := 2087354105856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1140 (z : Nat) :
    Floor LowDonors (1147575075246061871452210 + 2904698108822600835661824 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 29687849267852) (alpha := 75144747810816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1141 (z : Nat) :
    Floor LowDonors (53792581652159671710514 + 136157723851059414171648 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2783235868859) (alpha := 7044820107264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1142 (z : Nat) :
    Floor LowDonors (2582043919304426232366898 + 6535570744850851880239104 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 66797660852688) (alpha := 169075682574336)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1145 (z : Nat) :
    Floor LowDonors (2049709710953926450 + 5188146770730811392 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6787345510) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1146 (z : Nat) :
    Floor LowDonors (4482715137673481982514 + 11346476987588284514304 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3710981158475) (alpha := 9393093476352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1147 (z : Nat) :
    Floor LowDonors (13448145413044556662834 + 34039430962764853542912 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 44531773901794) (alpha := 112717121716224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1150 (z : Nat) :
    Floor LowDonors (272324944614054553864498 + 689298476995988284243968 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 450884210755516) (alpha := 1141260857376768)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1152 (z : Nat) :
    Floor LowDonors (363099926152073149244722 + 919064635994651045658624 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 601178947674022) (alpha := 1521681143169024)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1153 (z : Nat) :
    Floor LowDonors (645510979825907257872946 + 1633892686212712970059776 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 534381286821353) (alpha := 1352605460594688)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1154 (z : Nat) :
    Floor LowDonors (255016683387646315893298 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 211113594793317) (alpha := 534362651099136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1155 (z : Nat) :
    Floor LowDonors (1020066733550580825625138 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 844454379173268) (alpha := 2137450604396544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1156 (z : Nat) :
    Floor LowDonors (1721362612866622362355762 + 4357047163233901253492736 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5700067059419625) (alpha := 14427791579676672)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1158 (z : Nat) :
    Floor LowDonors (151120997563048164889138 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470112) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1160 (z : Nat) :
    Floor LowDonors (1611957307339181084587570 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411684) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1161 (z : Nat) :
    Floor LowDonors (226681496344572587439922 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 375313057410338) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1162 (z : Nat) :
    Floor LowDonors (340022244516861529854514 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 281484793057756) (alpha := 712483534798848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1163 (z : Nat) :
    Floor LowDonors (28335187043071908680242 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23457066088145) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1165 (z : Nat) :
    Floor LowDonors (604483990252200234369586 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15638044058762) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1166 (z : Nat) :
    Floor LowDonors (63754170846910692346162 + 161372117156811157536768 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7819022029380) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1167 (z : Nat) :
    Floor LowDonors (100747331708699798322994 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2606340676458) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1168 (z : Nat) :
    Floor LowDonors (42502780564607828005426 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 35185599132218) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1169 (z : Nat) :
    Floor LowDonors (1813451970759604920174898 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528705482) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1170 (z : Nat) :
    Floor LowDonors (2295150150492625323575602 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 281484793058222) (alpha := 712483534798848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1171 (z : Nat) :
    Floor LowDonors (805978653670935842807602 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_3762)
    .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5212681352928) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1172 (z : Nat) :
    Floor LowDonors (37780249390825216559410 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235159) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1174 (z : Nat) :
    Floor LowDonors (151120997563300628435506 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470321) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1177 (z : Nat) :
    Floor LowDonors (2656423785290084983090 + 6723838214867131564032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 54298764091) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1178 (z : Nat) :
    Floor LowDonors (805978653669428177191474 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411679) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1179 (z : Nat) :
    Floor LowDonors (16791221951449724129842 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607789) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1180 (z : Nat) :
    Floor LowDonors (42502780564690060838962 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396529150) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1181 (z : Nat) :
    Floor LowDonors (2361265586924869273906 + 5976745079881894723584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3909511014692) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1185 (z : Nat) :
    Floor LowDonors (12593416463599363411762 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823409) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1186 (z : Nat) :
    Floor LowDonors (100747331708801812316722 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2606340676461) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1187 (z : Nat) :
    Floor LowDonors (2720177956137987906619186 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 70371198264518) (alpha := 178120883699712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1188 (z : Nat) :
    Floor LowDonors (18890124695402938405426 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15638044058781) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1189 (z : Nat) :
    Floor LowDonors (268659551223582440050738 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803904) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1190 (z : Nat) :
    Floor LowDonors (906725985379610161056562 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23457066088178) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1191 (z : Nat) :
    Floor LowDonors (537319102447056133900594 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1737560450973) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1192 (z : Nat) :
    Floor LowDonors (537319102447335945926962 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803905) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1193 (z : Nat) :
    Floor LowDonors (906725985378485156582194 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_113842)
    .b124416_113842Path
    (r := Row314JointInterior.b124416_113842[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2932133261016) (alpha := 7421703487488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1195 (z : Nat) :
    Floor LowDonors (382525025082019293841714 + 968232702940866945220608 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 633340784380863) (alpha := 1603087953297408)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1196 (z : Nat) :
    Floor LowDonors (47815628135267081986354 + 121029087867608368152576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 977377753673) (alpha := 2473901162496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1197 (z : Nat) :
    Floor LowDonors (1147575075246637275990322 + 2904698108822600835661824 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 118751397071471) (alpha := 300578991243264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1198 (z : Nat) :
    Floor LowDonors (7083796760773559956018 + 17930235239645684170752 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 868780225485) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1199 (z : Nat) :
    Floor LowDonors (4482715137678584990002 + 11346476987588284514304 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13194599674595) (alpha := 33397665693696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1200 (z : Nat) :
    Floor LowDonors (765050050164030360908338 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 158335196095213) (alpha := 400771988324352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1201 (z : Nat) :
    Floor LowDonors (805978653670756553213746 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411714) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1202 (z : Nat) :
    Floor LowDonors (340022244517351662912562 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 70371198264538) (alpha := 178120883699712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1203 (z : Nat) :
    Floor LowDonors (33582443902948516573234 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803903) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1205 (z : Nat) :
    Floor LowDonors (2417935961013021746279218 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470331) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1207 (z : Nat) :
    Floor LowDonors (1208967980505879232530226 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117565) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1208 (z : Nat) :
    Floor LowDonors (113340748172426431563826 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 375313057410803) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1209 (z : Nat) :
    Floor LowDonors (1530100100328098076856882 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1266681568761746) (alpha := 3206175906594816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1210 (z : Nat) :
    Floor LowDonors (21251390282340900311602 + 53790705718937052512256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 17592799566138) (alpha := 44530220924928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1211 (z : Nat) :
    Floor LowDonors (1360088978067441379480114 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172231025) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1212 (z : Nat) :
    Floor LowDonors (226681496344901042919730 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5864266522044) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1214 (z : Nat) :
    Floor LowDonors (25186832927223220260658 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646901) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1215 (z : Nat) :
    Floor LowDonors (4298552819577411186345778 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862483) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1217 (z : Nat) :
    Floor LowDonors (402989326835502512468530 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646887) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1218 (z : Nat) :
    Floor LowDonors (50373665854422809446450 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293726) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1219 (z : Nat) :
    Floor LowDonors (151120997563313403594802 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409881330) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1221 (z : Nat) :
    Floor LowDonors (67164887805929949744946 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737725077) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1222 (z : Nat) :
    Floor LowDonors (2149276409788067658574642 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_41138)
    .b41472_41138Path
    (r := Row314JointInterior.b41472_41138[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215611) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1225 (z : Nat) :
    Floor LowDonors (4080266934208246102509874 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6755635033395960) (alpha := 17099604835172352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1228 (z : Nat) :
    Floor LowDonors (1074638204893859213887282 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215607) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1229 (z : Nat) :
    Floor LowDonors (805978653671005537210930 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213175108) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1230 (z : Nat) :
    Floor LowDonors (134329775611752223642162 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862449) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1231 (z : Nat) :
    Floor LowDonors (1813451970758822400872242 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6005008918572869) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1232 (z : Nat) :
    Floor LowDonors (151120997563266887993650 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940586) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1235 (z : Nat) :
    Floor LowDonors (113340748172485083941170 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587552) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1236 (z : Nat) :
    Floor LowDonors (4298552819576465375586610 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724920) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1237 (z : Nat) :
    Floor LowDonors (604483990253074561929778 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409881182) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1238 (z : Nat) :
    Floor LowDonors (906725985379601389228594 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821765) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1239 (z : Nat) :
    Floor LowDonors (33582443902960169781298 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862522) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1240 (z : Nat) :
    Floor LowDonors (67164887805923448939826 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862526) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1241 (z : Nat) :
    Floor LowDonors (3223914614684524015589170 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411723) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1242 (z : Nat) :
    Floor LowDonors (2149276409789451924839986 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607813) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1243 (z : Nat) :
    Floor LowDonors (16791221951480424812338 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431261) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1246 (z : Nat) :
    Floor LowDonors (100747331708881302491698 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646892) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1247 (z : Nat) :
    Floor LowDonors (255016683388106551952434 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 52778398698422) (alpha := 133590662774784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1248 (z : Nat) :
    Floor LowDonors (50373665854441130999602 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1303170338230) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1249 (z : Nat) :
    Floor LowDonors (604483990253282698223410 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_3762)
    .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3909511014696) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1252 (z : Nat) :
    Floor LowDonors (67164887805896428867378 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724966) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1253 (z : Nat) :
    Floor LowDonors (67164887805896320747570 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724966) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1254 (z : Nat) :
    Floor LowDonors (393544264487673827890 + 996124179980315787264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 325792584557) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1255 (z : Nat) :
    Floor LowDonors (1611957307341512131218226 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823429) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1256 (z : Nat) :
    Floor LowDonors (226681496344900285548850 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23457066088179) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1259 (z : Nat) :
    Floor LowDonors (302241995126533499832370 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1737560450974) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1260 (z : Nat) :
    Floor LowDonors (151120997563266967401010 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117572) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_1056
end CollatzConjecture.R201ReceiptsInterior6
