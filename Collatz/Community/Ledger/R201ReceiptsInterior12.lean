-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R201ReceiptsInteriorCore

namespace CollatzConjecture.R201ReceiptsInterior12
open CollatzConjecture.R201ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_2391 (z : Nat) :
    Floor LowDonors (453362992689631253891122 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229642970) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2393 (z : Nat) :
    Floor LowDonors (1452399704607744115967026 + 3676258543978604182634496 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 300589473836896) (alpha := 760840571584512)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2394 (z : Nat) :
    Floor LowDonors (1208967980505679088994610 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639523953) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2395 (z : Nat) :
    Floor LowDonors (430340653217109360022066 + 1089261790808475313373184 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 356254191214101) (alpha := 901736973729792)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2396 (z : Nat) :
    Floor LowDonors (680044489034444443521586 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116111) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2398 (z : Nat) :
    Floor LowDonors (286893768811406254278706 + 726174527205650208915456 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 950011176570938) (alpha := 2404631929946112)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2401 (z : Nat) :
    Floor LowDonors (2720177956137777646422322 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4503756688928896) (alpha := 11399736556781568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2402 (z : Nat) :
    Floor LowDonors (1813451970758516980975666 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6005008918571858) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2403 (z : Nat) :
    Floor LowDonors (1611957307340904211452466 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349301) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2404 (z : Nat) :
    Floor LowDonors (1360088978068887911043634 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232222) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2405 (z : Nat) :
    Floor LowDonors (268659551223484041645874 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899533) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2406 (z : Nat) :
    Floor LowDonors (906725985379258722289714 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459285929) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2407 (z : Nat) :
    Floor LowDonors (402989326835226229591858 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349301) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2408 (z : Nat) :
    Floor LowDonors (3626903941517034971935282 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229642963) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2410 (z : Nat) :
    Floor LowDonors (2417935961011356632862514 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558095813) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2411 (z : Nat) :
    Floor LowDonors (537319102446967998269746 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899532) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2414 (z : Nat) :
    Floor LowDonors (2720177956137774242107954 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2251878344464445) (alpha := 5699868278390784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2416 (z : Nat) :
    Floor LowDonors (2582043919302653627484466 + 6535570744850851880239104 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7600089412567506) (alpha := 19237055439568896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2417 (z : Nat) :
    Floor LowDonors (1020066733551665471016754 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516696668) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2418 (z : Nat) :
    Floor LowDonors (90774981537983918901298 + 229766158998662761414656 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 300589473836897) (alpha := 760840571584512)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2419 (z : Nat) :
    Floor LowDonors (4080266934206661678845746 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13511270066786677) (alpha := 34199209670344704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2420 (z : Nat) :
    Floor LowDonors (1611957307340892131856946 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349291) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2421 (z : Nat) :
    Floor LowDonors (21251390282326227700018 + 53790705718937052512256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 35185599132254) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2423 (z : Nat) :
    Floor LowDonors (3223914614681787213582898 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852698586) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2426 (z : Nat) :
    Floor LowDonors (604483990252834781958706 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409880983) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2427 (z : Nat) :
    Floor LowDonors (3442725225736849324806706 + 8714094326467802506985472 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2850033529712796) (alpha := 7213895789838336)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2432 (z : Nat) :
    Floor LowDonors (67164887805880223699506 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431227) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2433 (z : Nat) :
    Floor LowDonors (3223914614682250164081202 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852698969) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2435 (z : Nat) :
    Floor LowDonors (4080266934207219556454962 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516697130) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2437 (z : Nat) :
    Floor LowDonors (402989326835280008057650 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_113842)
    .b124416_113842Path
    (r := Row314JointInterior.b124416_113842[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1303170338229) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2440 (z : Nat) :
    Floor LowDonors (35861721101430472341298 + 90771815900706276114432 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 59375698535689) (alpha := 150289495621632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2441 (z : Nat) :
    Floor LowDonors (268659551223519096895282 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449823) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2442 (z : Nat) :
    Floor LowDonors (4590300300983095190655538 + 11618792435290403342647296 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3800044706284249) (alpha := 9618527719784448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2443 (z : Nat) :
    Floor LowDonors (680044489034532665255218 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232368) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2444 (z : Nat) :
    Floor LowDonors (24596516529790292530 + 62257761248769736704 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20362036533) (alpha := 51539607552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2445 (z : Nat) :
    Floor LowDonors (1574177057942387691826 + 3984496719921263149056 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_86194)
    .b124416_86194Path
    (r := Row314JointInterior.b124416_86194[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5090509131) (alpha := 12884901888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2447 (z : Nat) :
    Floor LowDonors (295158198366761273650 + 747093134985236840448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 488688876836) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2448 (z : Nat) :
    Floor LowDonors (16397677687056991282 + 41505174165846491136 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3393672753) (alpha := 8589934592)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2449 (z : Nat) :
    Floor LowDonors (664105946323052433970 + 1680959553716782891008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 549774986440) (alpha := 1391569403904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2450 (z : Nat) :
    Floor LowDonors (25186832927214958413874 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646874) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2451 (z : Nat) :
    Floor LowDonors (8395610975738335629874 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803905) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2452 (z : Nat) :
    Floor LowDonors (340022244517403601703474 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 281484793058205) (alpha := 712483534798848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2453 (z : Nat) :
    Floor LowDonors (201494663417719652389426 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293750) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2454 (z : Nat) :
    Floor LowDonors (1208967980506317866177074 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762505) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2455 (z : Nat) :
    Floor LowDonors (537319102447254202257970 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475450003) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2456 (z : Nat) :
    Floor LowDonors (805978653670885004462386 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646875) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2457 (z : Nat) :
    Floor LowDonors (2149276409789017101999922 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215624) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2458 (z : Nat) :
    Floor LowDonors (201494663417720558359090 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293750) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2459 (z : Nat) :
    Floor LowDonors (3223914614683524802953010 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293749) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2461 (z : Nat) :
    Floor LowDonors (191262512541039278049586 + 484116351470433472610304 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23457066088181) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2462 (z : Nat) :
    Floor LowDonors (402989326835443462607410 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587504) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2464 (z : Nat) :
    Floor LowDonors (402989326835440600368946 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362705858) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2465 (z : Nat) :
    Floor LowDonors (1813451970759500972150578 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6005008918575116) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2468 (z : Nat) :
    Floor LowDonors (1360088978069891121451570 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172233053) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2469 (z : Nat) :
    Floor LowDonors (1208967980506566494671666 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823444) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2471 (z : Nat) :
    Floor LowDonors (8395610975740045283122 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215629) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2474 (z : Nat) :
    Floor LowDonors (3626903941519698165535282 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459288134) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2476 (z : Nat) :
    Floor LowDonors (226681496344981182799666 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15638044058790) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2477 (z : Nat) :
    Floor LowDonors (100747331708880596225842 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587569) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2478 (z : Nat) :
    Floor LowDonors (604483990257736077840946 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409885041) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2479 (z : Nat) :
    Floor LowDonors (2040133467104972289330994 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6755635033398773) (alpha := 17099604835172352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2480 (z : Nat) :
    Floor LowDonors (1074638204892793256048434 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901797175) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2485 (z : Nat) :
    Floor LowDonors (3541898380390316151346 + 8965117619822842085376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2932133261022) (alpha := 7421703487488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2486 (z : Nat) :
    Floor LowDonors (3060200200657230490634290 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10133452550097406) (alpha := 25649407252758528)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2487 (z : Nat) :
    Floor LowDonors (31877085423512820533554 + 80686058578405578768384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 52778398698422) (alpha := 133590662774784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2488 (z : Nat) :
    Floor LowDonors (302241995126641249210162 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762709) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2489 (z : Nat) :
    Floor LowDonors (2720177956139772678838066 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 17592799566139) (alpha := 44530220924928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2490 (z : Nat) :
    Floor LowDonors (2149276409789443612643890 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901800369) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2493 (z : Nat) :
    Floor LowDonors (4298552819578898490716722 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950900186) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2494 (z : Nat) :
    Floor LowDonors (805978653671042822845234 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823444) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2495 (z : Nat) :
    Floor LowDonors (3873065878956822860800306 + 9803356117276277820358656 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_115378)
    .b124416_115378Path
    (r := Row314JointInterior.b124416_115378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25049122819757) (alpha := 63403380965376)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2496 (z : Nat) :
    Floor LowDonors (3873065878956823596336178 + 9803356117276277820358656 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 801571930232315) (alpha := 2028908190892032)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2497 (z : Nat) :
    Floor LowDonors (2149276409789449652441650 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901800374) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2499 (z : Nat) :
    Floor LowDonors (37780249390830165675826 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470337) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2500 (z : Nat) :
    Floor LowDonors (2295150150492931256388658 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12466)
    .b13824_12466Path
    (r := Row314JointInterior.b13824_12466[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7421962316963) (alpha := 18786186952704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2501 (z : Nat) :
    Floor LowDonors (121033308717400443300658 + 306354878664883681886208 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_41138)
    .b41472_41138Path
    (r := Row314JointInterior.b41472_41138[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1565570176233) (alpha := 3962711310336)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2504 (z : Nat) :
    Floor LowDonors (268659551223451620608050 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899426) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2506 (z : Nat) :
    Floor LowDonors (151120997563191541516594 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940462) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2507 (z : Nat) :
    Floor LowDonors (453362992689574621628722 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821390) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2508 (z : Nat) :
    Floor LowDonors (2417935961011064793352498 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279047422) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2509 (z : Nat) :
    Floor LowDonors (906725985379149534492466 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229642782) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2510 (z : Nat) :
    Floor LowDonors (537319102468469451540274 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483608360) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2511 (z : Nat) :
    Floor LowDonors (3626903941518447323419186 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287098) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2512 (z : Nat) :
    Floor LowDonors (3223914614683068254687794 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852699646) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2513 (z : Nat) :
    Floor LowDonors (134329775611813006035250 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724999) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2514 (z : Nat) :
    Floor LowDonors (453362992689870378984754 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821879) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2515 (z : Nat) :
    Floor LowDonors (1208967980506323393579058 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279050042) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2517 (z : Nat) :
    Floor LowDonors (16791221951476683655474 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215623) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2520 (z : Nat) :
    Floor LowDonors (1360088978069613894734386 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232823) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2523 (z : Nat) :
    Floor LowDonors (3223914614683531205186098 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852700029) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2525 (z : Nat) :
    Floor LowDonors (17930860550722447566130 + 45385907950353138057216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 29687849267855) (alpha := 75144747810816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2527 (z : Nat) :
    Floor LowDonors (2417935961012646835950130 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639525020) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2528 (z : Nat) :
    Floor LowDonors (67164887805906798809650 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431249) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2529 (z : Nat) :
    Floor LowDonors (35861721101444895132466 + 90771815900706276114432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 29687849267855) (alpha := 75144747810816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2530 (z : Nat) :
    Floor LowDonors (4080266934208841544143410 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516698473) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2531 (z : Nat) :
    Floor LowDonors (2295150150492470854091314 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7421962316962) (alpha := 18786186952704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2532 (z : Nat) :
    Floor LowDonors (3626903941518970110232882 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475450002) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2533 (z : Nat) :
    Floor LowDonors (680044489034805705853234 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232820) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2534 (z : Nat) :
    Floor LowDonors (16791221951478008893234 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431253) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2536 (z : Nat) :
    Floor LowDonors (201494663417736111246130 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293762) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2537 (z : Nat) :
    Floor LowDonors (21251390282339354965810 + 53790705718937052512256 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 35185599132276) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2538 (z : Nat) :
    Floor LowDonors (2040133467104578075248946 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516698732) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2539 (z : Nat) :
    Floor LowDonors (1208967980506430209885234 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940647) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2540 (z : Nat) :
    Floor LowDonors (170011122258715969980466 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116458) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2541 (z : Nat) :
    Floor LowDonors (3223914614683801184145970 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852700253) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2543 (z : Nat) :
    Floor LowDonors (286893768811583978189362 + 726174527205650208915456 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044090) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2544 (z : Nat) :
    Floor LowDonors (302241995126607418294834 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 977377753672) (alpha := 2473901162496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2545 (z : Nat) :
    Floor LowDonors (3626903941519281419489842 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287789) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2546 (z : Nat) :
    Floor LowDonors (2149276409789187223228978 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901800157) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2547 (z : Nat) :
    Floor LowDonors (402989326835474869555762 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587530) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2548 (z : Nat) :
    Floor LowDonors (604483990253213210712370 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235160) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2550 (z : Nat) :
    Floor LowDonors (906725985379818115682098 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287781) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2551 (z : Nat) :
    Floor LowDonors (1074638204894601262964530 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607811) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2554 (z : Nat) :
    Floor LowDonors (134329775611822786989874 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475450033) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2555 (z : Nat) :
    Floor LowDonors (4298552819578364882392882 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215625) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2556 (z : Nat) :
    Floor LowDonors (537319102447296782832178 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475450038) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2557 (z : Nat) :
    Floor LowDonors (1813451970759636901316914 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287782) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2558 (z : Nat) :
    Floor LowDonors (402989326835475473535538 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587531) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2560 (z : Nat) :
    Floor LowDonors (3223914614683779138884146 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852700235) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2561 (z : Nat) :
    Floor LowDonors (805978653670945441223218 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213175058) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2562 (z : Nat) :
    Floor LowDonors (340022244517432222173490 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116458) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2563 (z : Nat) :
    Floor LowDonors (3223914614683803726566194 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646882) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2564 (z : Nat) :
    Floor LowDonors (1813451970759642799278130 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6005008918575586) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2567 (z : Nat) :
    Floor LowDonors (255016683388074317990194 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189587343) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2569 (z : Nat) :
    Floor LowDonors (3223914614683812509174578 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852700261) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2572 (z : Nat) :
    Floor LowDonors (2098902743934903608626 + 5312662293228350865408 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3475120901951) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2573 (z : Nat) :
    Floor LowDonors (2417935961013009223815730 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639525320) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2575 (z : Nat) :
    Floor LowDonors (3223914614684011942995250 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3475120901951) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2576 (z : Nat) :
    Floor LowDonors (906725985379878513659698 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287981) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2578 (z : Nat) :
    Floor LowDonors (1074638204893806509986354 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899426) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2580 (z : Nat) :
    Floor LowDonors (1208967980505355163100466 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639523416) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2581 (z : Nat) :
    Floor LowDonors (34040618076734884479538 + 86162309624498535530496 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_51378)
    .b124416_51378Path
    (r := Row314JointInterior.b124416_51378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 110079153014) (alpha := 278628139008)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2582 (z : Nat) :
    Floor LowDonors (537319102446391206742066 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901797158) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2583 (z : Nat) :
    Floor LowDonors (67164887805798910555954 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862320) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2585 (z : Nat) :
    Floor LowDonors (113340748171931880247090 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 375313057409165) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2586 (z : Nat) :
    Floor LowDonors (1074638204889428566049842 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737723948) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2587 (z : Nat) :
    Floor LowDonors (107585163303749832280114 + 272315447702118828343296 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 356254191212354) (alpha := 901736973729792)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2588 (z : Nat) :
    Floor LowDonors (151120997562468845997874 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409878533) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2589 (z : Nat) :
    Floor LowDonors (2149276409777335109100850 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20658)
    .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215472) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_2391
end CollatzConjecture.R201ReceiptsInterior12
