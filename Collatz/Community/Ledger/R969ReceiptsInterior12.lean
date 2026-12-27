-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R969ReceiptsInteriorCore

namespace CollatzConjecture.R969ReceiptsInterior12
open CollatzConjecture.R969ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_1095 (z : Nat) :
    Floor LowDonors (271833196962069131440690 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4688229497417) (alpha := 4947802324992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1096 (z : Nat) :
    Floor LowDonors (60407377102706471744050 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777202) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1097 (z : Nat) :
    Floor LowDonors (483259016821315827020338 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217630) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1098 (z : Nat) :
    Floor LowDonors (7732144269140449310159410 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 133354083482112) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1099 (z : Nat) :
    Floor LowDonors (10067896183815161399602 + 10625324586456701730816 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194300) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1100 (z : Nat) :
    Floor LowDonors (1288690711523496949860658 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 33338520870529) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1101 (z : Nat) :
    Floor LowDonors (6803503438065688154674 + 7180192468708211294208 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5632227856305) (alpha := 5944066965504)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1102 (z : Nat) :
    Floor LowDonors (4535668958706153591346 + 4786794979138807529472 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3754818570866) (alpha := 3962711310336)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1103 (z : Nat) :
    Floor LowDonors (29495789601619218994 + 31128880624384868352 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24417861965) (alpha := 25769803776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1104 (z : Nat) :
    Floor LowDonors (117983158402944897586 + 124515522497539473408 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 97671447861) (alpha := 103079215104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1105 (z : Nat) :
    Floor LowDonors (1061848425631983637042 + 1120639702477855260672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 879043030764) (alpha := 927712935936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1106 (z : Nat) :
    Floor LowDonors (1061848425634399556146 + 1120639702477855260672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 879043030766) (alpha := 927712935936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1107 (z : Nat) :
    Floor LowDonors (2123696851267219132978 + 2241279404955710521344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1758086061532) (alpha := 1855425871872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1108 (z : Nat) :
    Floor LowDonors (38226543322774629028402 + 40343029289202789384192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31645549107569) (alpha := 33397665693696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1109 (z : Nat) :
    Floor LowDonors (943865267230618718770 + 996124179980315787264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 781371582903) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1110 (z : Nat) :
    Floor LowDonors (1887730534460865417778 + 1992248359960631574528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1562743165807) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1111 (z : Nat) :
    Floor LowDonors (3775461068914111058482 + 3984496719921263149056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3125486331609) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1112 (z : Nat) :
    Floor LowDonors (2516974045946891244082 + 2656331146614175432704 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554409) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1113 (z : Nat) :
    Floor LowDonors (7550922137835097854514 + 7968993439842526298112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6250972663225) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1114 (z : Nat) :
    Floor LowDonors (15101844275667407770162 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12501945326449) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1115 (z : Nat) :
    Floor LowDonors (120814754205322162508338 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 100015562611587) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1116 (z : Nat) :
    Floor LowDonors (15101844275939156863282 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 48835723930) (alpha := 51539607552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1117 (z : Nat) :
    Floor LowDonors (241629508411043745802546 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 781371582902) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1118 (z : Nat) :
    Floor LowDonors (21502430619452488843570 + 22692953975176569028608 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_16050)
    .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46355784824) (alpha := 48922361856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1119 (z : Nat) :
    Floor LowDonors (181222131308386885599538 + 191255842556220631154688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_16050)
    .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 390685791450) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1120 (z : Nat) :
    Floor LowDonors (3866072134569858339733810 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_16050)
    .b41472_16050Path
    (r := Row314JointInterior.b41472_16050[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217629) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1121 (z : Nat) :
    Floor LowDonors (3261998363545064496706354 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_1714)
    .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374353) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1122 (z : Nat) :
    Floor LowDonors (966518033642387441699122 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_1714)
    .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6250972663221) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1123 (z : Nat) :
    Floor LowDonors (28669907492038683468082 + 30257271966902092038144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777200) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1124 (z : Nat) :
    Floor LowDonors (3261998363543581104087346 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 66677041741055) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1125 (z : Nat) :
    Floor LowDonors (1511889652902994774066 + 1595598326379602509824 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5006424761158) (alpha := 5283615080448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1126 (z : Nat) :
    Floor LowDonors (29495789601106823218 + 31128880624384868352 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 97671447862) (alpha := 103079215104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1127 (z : Nat) :
    Floor LowDonors (353949475211202136114 + 373546567492618420224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374354) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1128 (z : Nat) :
    Floor LowDonors (943865267228898363442 + 996124179980315787264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3125486331610) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1129 (z : Nat) :
    Floor LowDonors (2831595801686975842354 + 2988372539940947361792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9376458994834) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1130 (z : Nat) :
    Floor LowDonors (3775461068916014581810 + 3984496719921263149056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12501945326446) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1131 (z : Nat) :
    Floor LowDonors (3775461068916920551474 + 3984496719921263149056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12501945326449) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1132 (z : Nat) :
    Floor LowDonors (22652766413497997330482 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 75011671958690) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1133 (z : Nat) :
    Floor LowDonors (5033948091888066234418 + 5312662293228350865408 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16669260435262) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1134 (z : Nat) :
    Floor LowDonors (10067896183777480804402 + 10625324586456701730816 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 33338520870530) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1135 (z : Nat) :
    Floor LowDonors (4247393702530140377650 + 4482558809911421042688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3516172123062) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1136 (z : Nat) :
    Floor LowDonors (12742181107591489032754 + 13447676429734263128064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10548516369189) (alpha := 11132555231232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1137 (z : Nat) :
    Floor LowDonors (22652766413495791817266 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18752917989670) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1138 (z : Nat) :
    Floor LowDonors (45305532826993929523762 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 37505835979343) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1139 (z : Nat) :
    Floor LowDonors (322172677880857372693042 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 266708166964233) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1140 (z : Nat) :
    Floor LowDonors (688077779810474222092594 + 726174527205650208915456 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2344114748708) (alpha := 2473901162496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1141 (z : Nat) :
    Floor LowDonors (8698662302783049642652210 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 66677041741055) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1142 (z : Nat) :
    Floor LowDonors (271833196961834494893874 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3516172123059) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1143 (z : Nat) :
    Floor LowDonors (1791869218255501774642 + 1891079497931380752384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5933540457669) (alpha := 6262062317568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1144 (z : Nat) :
    Floor LowDonors (530924212816981511986 + 560319851238927630336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1758086061532) (alpha := 1855425871872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1145 (z : Nat) :
    Floor LowDonors (19113271661388304207666 + 20171514644601394692096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 63291098215142) (alpha := 66795331387392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1146 (z : Nat) :
    Floor LowDonors (157310877871776190258 + 166020696663385964544 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388601) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1147 (z : Nat) :
    Floor LowDonors (1415797900843827842866 + 1494186269970473680896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4688229497417) (alpha := 4947802324992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1148 (z : Nat) :
    Floor LowDonors (60407377102660862988082 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 200031125223174) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1149 (z : Nat) :
    Floor LowDonors (40271584735107734556466 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 133354083482117) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1150 (z : Nat) :
    Floor LowDonors (4778317915367243138866 + 5042878661150348673024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 123615426200) (alpha := 130459631616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1151 (z : Nat) :
    Floor LowDonors (28669907492131050768178 + 30257271966902092038144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 741692557208) (alpha := 782757789696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1152 (z : Nat) :
    Floor LowDonors (2516974045972114065202 + 2656331146614175432704 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 65114298574) (alpha := 68719476736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1153 (z : Nat) :
    Floor LowDonors (15101844275721621620530 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 390685791451) (alpha := 412316860416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1154 (z : Nat) :
    Floor LowDonors (45305532827089515988786 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374355) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1155 (z : Nat) :
    Floor LowDonors (1449777050463879832946482 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 37505835979344) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1156 (z : Nat) :
    Floor LowDonors (322172677880805588092722 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217629) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1157 (z : Nat) :
    Floor LowDonors (193521875571610055317810 + 204236585776589121257472 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5006424761159) (alpha := 5283615080448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1158 (z : Nat) :
    Floor LowDonors (45305532827021942954290 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374354) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1159 (z : Nat) :
    Floor LowDonors (90611065654035129801010 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2344114748709) (alpha := 2473901162496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1160 (z : Nat) :
    Floor LowDonors (60407377102589926021426 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1562743165803) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1161 (z : Nat) :
    Floor LowDonors (11326383206765481761074 + 11953490159763789447168 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374354) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1162 (z : Nat) :
    Floor LowDonors (5033948091881064306994 + 5312662293228350865408 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388599) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1163 (z : Nat) :
    Floor LowDonors (8494787405049886519858 + 8965117619822842085376 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777200) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1164 (z : Nat) :
    Floor LowDonors (25484362215180737557042 + 26895352859468526256128 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3125486331609) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1165 (z : Nat) :
    Floor LowDonors (2174665575695767177114162 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 266708166964229) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1166 (z : Nat) :
    Floor LowDonors (20135792367525656936242 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1041828777200) (alpha := 1099511627776)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_1095
end CollatzConjecture.R969ReceiptsInterior12
