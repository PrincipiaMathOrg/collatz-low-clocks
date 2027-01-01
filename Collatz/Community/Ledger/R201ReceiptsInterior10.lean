-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R201ReceiptsInteriorCore

namespace CollatzConjecture.R201ReceiptsInterior10
open CollatzConjecture.R201ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_1961 (z : Nat) :
    Floor LowDonors (1611957307341161741992498 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823420) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1965 (z : Nat) :
    Floor LowDonors (1813451970758806034592562 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 93828264352698) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1966 (z : Nat) :
    Floor LowDonors (1208967980505870301993522 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15638044058781) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1967 (z : Nat) :
    Floor LowDonors (2098902743935768891954 + 5312662293228350865408 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1737560450976) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1968 (z : Nat) :
    Floor LowDonors (402989326835668076249650 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362705863) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1969 (z : Nat) :
    Floor LowDonors (3626903941521014539457074 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459289224) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1971 (z : Nat) :
    Floor LowDonors (31877085423524564422450 + 80686058578405578768384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 105556797396885) (alpha := 267181325549568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1972 (z : Nat) :
    Floor LowDonors (1074638204895116240130610 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950900510) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1973 (z : Nat) :
    Floor LowDonors (100747331708917028882482 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587690) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1974 (z : Nat) :
    Floor LowDonors (906725985380252981120818 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459289221) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1976 (z : Nat) :
    Floor LowDonors (3223914614685349184311858 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852701534) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1977 (z : Nat) :
    Floor LowDonors (340022244517595103978802 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116727) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1978 (z : Nat) :
    Floor LowDonors (153182781345516149147698 + 387730393310243409887232 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 507244737100322) (alpha := 1283918464548864)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1979 (z : Nat) :
    Floor LowDonors (402989326835668040798002 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426350764) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1980 (z : Nat) :
    Floor LowDonors (1611957307342673268216370 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426350765) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1982 (z : Nat) :
    Floor LowDonors (1611957307341201629024818 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349546) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1983 (z : Nat) :
    Floor LowDonors (4080266934207416847435826 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13511270066789178) (alpha := 34199209670344704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1984 (z : Nat) :
    Floor LowDonors (28335187043102040834610 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 733033315253) (alpha := 1855425871872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1985 (z : Nat) :
    Floor LowDonors (453362992689631202993458 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821483) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1987 (z : Nat) :
    Floor LowDonors (2417935961011355618773042 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558095810) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1988 (z : Nat) :
    Floor LowDonors (67164887805871967686450 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724885) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1989 (z : Nat) :
    Floor LowDonors (17930860550714587066930 + 45385907950353138057216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 244344438417) (alpha := 618475290624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1990 (z : Nat) :
    Floor LowDonors (3223914614681654956133170 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646825) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1992 (z : Nat) :
    Floor LowDonors (201494663417612445979186 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293661) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1994 (z : Nat) :
    Floor LowDonors (16791221951467843523122 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607804) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1996 (z : Nat) :
    Floor LowDonors (16791221951466123167794 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431214) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1998 (z : Nat) :
    Floor LowDonors (906725985379281781641010 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459286005) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2000 (z : Nat) :
    Floor LowDonors (1208967980505589322237746 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117558) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2001 (z : Nat) :
    Floor LowDonors (12593416463599983669298 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2606340676461) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2004 (z : Nat) :
    Floor LowDonors (1074638204893949955183154 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899545) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2005 (z : Nat) :
    Floor LowDonors (67164887805872069972530 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431220) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2006 (z : Nat) :
    Floor LowDonors (1074638204894039560150834 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3475120901949) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2007 (z : Nat) :
    Floor LowDonors (2417935961011010612930866 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7819022029387) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2008 (z : Nat) :
    Floor LowDonors (680044489034390716757554 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8796399783062) (alpha := 22265110462464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2009 (z : Nat) :
    Floor LowDonors (33582443902932899107378 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215607) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2012 (z : Nat) :
    Floor LowDonors (9445062347701510883122 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 244344438417) (alpha := 618475290624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2015 (z : Nat) :
    Floor LowDonors (4298552819575715358934066 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899526) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2016 (z : Nat) :
    Floor LowDonors (765050050163747354839858 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9895949755945) (alpha := 25048249270272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2018 (z : Nat) :
    Floor LowDonors (95631256270468767584818 + 242058175735216736305152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 79167598047577) (alpha := 200385994162176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2020 (z : Nat) :
    Floor LowDonors (402989326835227841827378 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587326) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2022 (z : Nat) :
    Floor LowDonors (134329775611745360300338 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724887) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2023 (z : Nat) :
    Floor LowDonors (2720177956137757330674226 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2251878344464431) (alpha := 5699868278390784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2024 (z : Nat) :
    Floor LowDonors (2988476758452131893810 + 7564317991725523009536 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2473987438985) (alpha := 6262062317568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2026 (z : Nat) :
    Floor LowDonors (2149276409787881266368562 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431220) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2027 (z : Nat) :
    Floor LowDonors (5043054529888056545842 + 12764786611036820078592 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4174853803289) (alpha := 10567230160896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2028 (z : Nat) :
    Floor LowDonors (100747331708807850379570 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293663) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2031 (z : Nat) :
    Floor LowDonors (3060200200655020862808370 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819761982) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2032 (z : Nat) :
    Floor LowDonors (1074638204894003105403442 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899589) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2034 (z : Nat) :
    Floor LowDonors (75560498781612147511858 + 191255842556220631154688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235128) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2035 (z : Nat) :
    Floor LowDonors (4590300300982938198231346 + 11618792435290403342647296 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116164) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2036 (z : Nat) :
    Floor LowDonors (85005561129293923614514 + 215162822875748210049024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 274887493218) (alpha := 695784701952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2038 (z : Nat) :
    Floor LowDonors (134329775611742047569970 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449766) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2040 (z : Nat) :
    Floor LowDonors (113340748172408163336754 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 733033315253) (alpha := 1855425871872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2041 (z : Nat) :
    Floor LowDonors (286893768811408670197810 + 726174527205650208915456 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 950011176570946) (alpha := 2404631929946112)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2042 (z : Nat) :
    Floor LowDonors (3626903941517035520692786 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459285930) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2043 (z : Nat) :
    Floor LowDonors (201494663417613283379506 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587324) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2044 (z : Nat) :
    Floor LowDonors (191262512540937634780978 + 484116351470433472610304 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1236993719491) (alpha := 3131031158784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2045 (z : Nat) :
    Floor LowDonors (75560498781605099458354 + 191255842556220631154688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940493) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2046 (z : Nat) :
    Floor LowDonors (11953907033808622945330 + 30257271966902092038144 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2473987438984) (alpha := 6262062317568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2047 (z : Nat) :
    Floor LowDonors (302241995126420596888114 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940494) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2048 (z : Nat) :
    Floor LowDonors (121033308717312524296498 + 306354878664883681886208 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_115378)
    .b124416_115378Path
    (r := Row314JointInterior.b124416_115378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 782785088114) (alpha := 1981355655168)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2050 (z : Nat) :
    Floor LowDonors (170011122258612004397362 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431219) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2051 (z : Nat) :
    Floor LowDonors (1530100100327508188319538 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5066726275045036) (alpha := 12824703626379264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2052 (z : Nat) :
    Floor LowDonors (1208967980505688217260594 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819761984) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2053 (z : Nat) :
    Floor LowDonors (604483990252844143645234 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409880991) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2054 (z : Nat) :
    Floor LowDonors (2040133467103342039028530 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 70371198264512) (alpha := 178120883699712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2055 (z : Nat) :
    Floor LowDonors (4590300300982526845686322 + 11618792435290403342647296 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3800044706283779) (alpha := 9618527719784448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2056 (z : Nat) :
    Floor LowDonors (805978653670459539493426 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174656) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2057 (z : Nat) :
    Floor LowDonors (2417935961011357421553970 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279047906) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2059 (z : Nat) :
    Floor LowDonors (3626903941517047165949746 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23457066088169) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2063 (z : Nat) :
    Floor LowDonors (2417935961011363382395954 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409880987) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2064 (z : Nat) :
    Floor LowDonors (1721362612868442363826738 + 4357047163233901253492736 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1425016764856412) (alpha := 3606947894919168)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2065 (z : Nat) :
    Floor LowDonors (906725985379262789994802 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229642970) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2067 (z : Nat) :
    Floor LowDonors (37780249390802786882098 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117561) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2068 (z : Nat) :
    Floor LowDonors (1208967980505678937999666 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639523952) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2070 (z : Nat) :
    Floor LowDonors (1360088978068893648851506 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232227) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2071 (z : Nat) :
    Floor LowDonors (1208967980505683769837874 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639523960) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2072 (z : Nat) :
    Floor LowDonors (805978653670454790080818 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349304) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2074 (z : Nat) :
    Floor LowDonors (95631256270469152000306 + 242058175735216736305152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 158335196095155) (alpha := 400771988324352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2077 (z : Nat) :
    Floor LowDonors (1813451970758533773972274 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1303170338229) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2079 (z : Nat) :
    Floor LowDonors (340022244517223211016498 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803900) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2081 (z : Nat) :
    Floor LowDonors (215170326608555233271602 + 544630895404237656686592 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_3762)
    .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1391617934428) (alpha := 3522410053632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2082 (z : Nat) :
    Floor LowDonors (2149276409787877956907570 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449767) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2084 (z : Nat) :
    Floor LowDonors (1074638204893938328980274 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899534) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2085 (z : Nat) :
    Floor LowDonors (85005561129305693575474 + 215162822875748210049024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2199099945765) (alpha := 5566277615616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2087 (z : Nat) :
    Floor LowDonors (2149276409787876850321714 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724883) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2088 (z : Nat) :
    Floor LowDonors (201494663417613509609266 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5212681352925) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2089 (z : Nat) :
    Floor LowDonors (805978653670454707655218 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174652) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2092 (z : Nat) :
    Floor LowDonors (2149276409787880049881906 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803900) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2099 (z : Nat) :
    Floor LowDonors (2582043919302663661720114 + 6535570744850851880239104 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2137525147284619) (alpha := 5410421842378752)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2100 (z : Nat) :
    Floor LowDonors (3191307944694760023346 + 8077716527296737705984 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20658)
    .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41279682379) (alpha := 104485552128)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2103 (z : Nat) :
    Floor LowDonors (747119189613160993330 + 1891079497931380752384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 618496859745) (alpha := 1565515579392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2105 (z : Nat) :
    Floor LowDonors (170011122258639176434738 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 35185599132260) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2106 (z : Nat) :
    Floor LowDonors (2720177956138231546382386 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9007513377859298) (alpha := 22799473113563136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2108 (z : Nat) :
    Floor LowDonors (4590300300983270578211122 + 11618792435290403342647296 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7600089412568790) (alpha := 19237055439568896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2109 (z : Nat) :
    Floor LowDonors (3060200200655507560860466 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 79167598047589) (alpha := 200385994162176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2111 (z : Nat) :
    Floor LowDonors (340022244517279185339442 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 70371198264523) (alpha := 178120883699712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2112 (z : Nat) :
    Floor LowDonors (2040133467103671341315890 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516697231) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2114 (z : Nat) :
    Floor LowDonors (906725985379406084196658 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643207) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2116 (z : Nat) :
    Floor LowDonors (1611957307341166338675250 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349518) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2118 (z : Nat) :
    Floor LowDonors (860681306434358112793138 + 2178523581616950626746368 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3909511014693) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2120 (z : Nat) :
    Floor LowDonors (805978653670562216055346 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174741) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2121 (z : Nat) :
    Floor LowDonors (63754170846987857153842 + 161372117156811157536768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 211113594793569) (alpha := 534362651099136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2122 (z : Nat) :
    Floor LowDonors (860681306434335836212018 + 2178523581616950626746368 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 22265886950882) (alpha := 56358560858112)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2123 (z : Nat) :
    Floor LowDonors (2417935961011686590531890 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279048451) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2124 (z : Nat) :
    Floor LowDonors (1208967980505843401279794 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470263) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2125 (z : Nat) :
    Floor LowDonors (2040133467103610810796082 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6755635033394265) (alpha := 17099604835172352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2126 (z : Nat) :
    Floor LowDonors (612731125381475414647090 + 1550921573240973639548928 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 22265886950882) (alpha := 56358560858112)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2128 (z : Nat) :
    Floor LowDonors (382525025081875655885362 + 968232702940866945220608 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1236993719491) (alpha := 3131031158784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2129 (z : Nat) :
    Floor LowDonors (100747331708806793414962 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293661) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2130 (z : Nat) :
    Floor LowDonors (402989326835227329431602 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349305) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2131 (z : Nat) :
    Floor LowDonors (1020066733551669288765490 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516696681) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2132 (z : Nat) :
    Floor LowDonors (268659551223484788598066 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449766) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2133 (z : Nat) :
    Floor LowDonors (1208967980505682479452722 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819761979) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2135 (z : Nat) :
    Floor LowDonors (4590300300982511786878258 + 11618792435290403342647296 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7600089412567533) (alpha := 19237055439568896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2136 (z : Nat) :
    Floor LowDonors (1813451970758521812813874 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6005008918571874) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2137 (z : Nat) :
    Floor LowDonors (1530100100327503666754098 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 26389199349190) (alpha := 66795331387392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2140 (z : Nat) :
    Floor LowDonors (510033366775834263046450 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 844454379174168) (alpha := 2137450604396544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2142 (z : Nat) :
    Floor LowDonors (90774981537984220891186 + 229766158998662761414656 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 300589473836898) (alpha := 760840571584512)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2143 (z : Nat) :
    Floor LowDonors (408487416920929212042034 + 1033947715493982426365952 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5283799344787) (alpha := 13374150672384)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2144 (z : Nat) :
    Floor LowDonors (204243708460464512321842 + 516973857746991213182976 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 338163158066510) (alpha := 855945643032576)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2147 (z : Nat) :
    Floor LowDonors (201494663417613653938738 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293662) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2149 (z : Nat) :
    Floor LowDonors (4722531173855476630066 + 11953490159763789447168 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 122172219207) (alpha := 309237645312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2150 (z : Nat) :
    Floor LowDonors (80688872478296337322546 + 204236585776589121257472 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 66797660852716) (alpha := 169075682574336)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2151 (z : Nat) :
    Floor LowDonors (2720177956140756181846066 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9007513377867658) (alpha := 22799473113563136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2153 (z : Nat) :
    Floor LowDonors (37780249390843857506866 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117595) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2154 (z : Nat) :
    Floor LowDonors (1813451970760505173428274 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5864266522047) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2157 (z : Nat) :
    Floor LowDonors (33582443902972249376818 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862562) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2158 (z : Nat) :
    Floor LowDonors (645510979826370857027890 + 1633892686212712970059776 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1900022353143957) (alpha := 4809263859892224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2160 (z : Nat) :
    Floor LowDonors (286893768811720201694002 + 726174527205650208915456 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_8882)
    .b13824_8882Path
    (r := Row314JointInterior.b13824_8882[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 26389199349219) (alpha := 66795331387392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2161 (z : Nat) :
    Floor LowDonors (5976953516910837535282 + 15128635983451046019072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4947974877978) (alpha := 12524124635136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2162 (z : Nat) :
    Floor LowDonors (18890124695421906518578 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 122172219207) (alpha := 309237645312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2163 (z : Nat) :
    Floor LowDonors (2417935961014006896119602 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558104589) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2164 (z : Nat) :
    Floor LowDonors (2019499558754359099186 + 5111679989929966829568 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 52244598011) (alpha := 132239526912)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2165 (z : Nat) :
    Floor LowDonors (1208967980507003582926642 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279052294) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2166 (z : Nat) :
    Floor LowDonors (42502780564699288474162 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 35185599132293) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2167 (z : Nat) :
    Floor LowDonors (50373665854458200084530 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1303170338232) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2169 (z : Nat) :
    Floor LowDonors (1208967980506999759344178 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819763069) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2170 (z : Nat) :
    Floor LowDonors (2417935961014009312038706 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558104597) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2171 (z : Nat) :
    Floor LowDonors (107585163304396009445170 + 272315447702118828343296 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_79026)
    .b124416_79026Path
    (r := Row314JointInterior.b124416_79026[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 115968161200) (alpha := 293534171136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2172 (z : Nat) :
    Floor LowDonors (134329775611882985263666 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862557) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2173 (z : Nat) :
    Floor LowDonors (2098902743935730108722 + 5312662293228350865408 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 217195056371) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2176 (z : Nat) :
    Floor LowDonors (1074638204895113220231730 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950900508) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2177 (z : Nat) :
    Floor LowDonors (191262512541142516273714 + 484116351470433472610304 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 158335196095325) (alpha := 400771988324352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2180 (z : Nat) :
    Floor LowDonors (537319102447556494135858 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475450253) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2181 (z : Nat) :
    Floor LowDonors (127508341694097944348722 + 322744234313622315073536 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189587545) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_1961
end CollatzConjecture.R201ReceiptsInterior10
