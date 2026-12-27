-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R201ReceiptsInteriorCore

namespace CollatzConjecture.R201ReceiptsInterior4
open CollatzConjecture.R201ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_602 (z : Nat) :
    Floor LowDonors (680044489034740778027314 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232713) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_603 (z : Nat) :
    Floor LowDonors (1813451970759308747564338 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287238) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_606 (z : Nat) :
    Floor LowDonors (63754170847006942335538 + 161372117156811157536768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 52778398698406) (alpha := 133590662774784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_607 (z : Nat) :
    Floor LowDonors (1208967980506206733898290 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762413) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_608 (z : Nat) :
    Floor LowDonors (6296708231803154739250 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1303170338230) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_611 (z : Nat) :
    Floor LowDonors (453362992689827689154866 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821809) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_612 (z : Nat) :
    Floor LowDonors (14360885751132644516146 + 36349724372835319676928 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 293544408042) (alpha := 743008370688)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_613 (z : Nat) :
    Floor LowDonors (2149276409788812151788082 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799846) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_614 (z : Nat) :
    Floor LowDonors (3626903941518620665614898 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287242) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_616 (z : Nat) :
    Floor LowDonors (4080266934208449458982706 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13511270066792597) (alpha := 34199209670344704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_620 (z : Nat) :
    Floor LowDonors (56670374086228609958962 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044088) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_623 (z : Nat) :
    Floor LowDonors (201494663417702530549810 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174946) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_624 (z : Nat) :
    Floor LowDonors (268659551223598296109618 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724977) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_627 (z : Nat) :
    Floor LowDonors (42502780564671639455794 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396529089) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_628 (z : Nat) :
    Floor LowDonors (12593416463606503049266 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823433) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_629 (z : Nat) :
    Floor LowDonors (302241995126549444284210 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762405) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_630 (z : Nat) :
    Floor LowDonors (3541898380389259594546 + 8965117619822842085376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2932133261020) (alpha := 7421703487488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_631 (z : Nat) :
    Floor LowDonors (1074638204894404792640818 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799843) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_632 (z : Nat) :
    Floor LowDonors (2098902743934385443634 + 5312662293228350865408 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 54298764092) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_634 (z : Nat) :
    Floor LowDonors (340022244517366368807730 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_41138)
    .b41472_41138Path
    (r := Row314JointInterior.b41472_41138[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4398199891532) (alpha := 11132555231232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_636 (z : Nat) :
    Floor LowDonors (537319102447198114564402 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899913) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_637 (z : Nat) :
    Floor LowDonors (906725985379654896661042 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 375313057410903) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_638 (z : Nat) :
    Floor LowDonors (2149276409788792522445362 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799830) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_639 (z : Nat) :
    Floor LowDonors (680044489034739185652274 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116355) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_642 (z : Nat) :
    Floor LowDonors (2149276409788794265815346 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803599664) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_643 (z : Nat) :
    Floor LowDonors (1813451970759323243078962 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287262) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_644 (z : Nat) :
    Floor LowDonors (1208967980506205842049842 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117573) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_646 (z : Nat) :
    Floor LowDonors (402989326835402089992754 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587470) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_647 (z : Nat) :
    Floor LowDonors (1074638204894406051498034 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803599694) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_648 (z : Nat) :
    Floor LowDonors (1611957307341609096537394 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852699769) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_649 (z : Nat) :
    Floor LowDonors (286893768811531639900978 + 726174527205650208915456 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 237502794142836) (alpha := 601157982486528)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_650 (z : Nat) :
    Floor LowDonors (5043054529890222589234 + 12764786611036820078592 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 32616045336) (alpha := 82556485632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_652 (z : Nat) :
    Floor LowDonors (3223914614683212911313970 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174939) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_653 (z : Nat) :
    Floor LowDonors (3060200200656312199203634 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2533363137523589) (alpha := 6412351813189632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_654 (z : Nat) :
    Floor LowDonors (9573923834088424309810 + 24233149581890213117952 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1981424754294) (alpha := 5015306502144)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_655 (z : Nat) :
    Floor LowDonors (906725985379656249102130 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287245) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_657 (z : Nat) :
    Floor LowDonors (2040133467104234932310578 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1688908758349082) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_658 (z : Nat) :
    Floor LowDonors (1611957307341618315251506 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705399572) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_659 (z : Nat) :
    Floor LowDonors (100747331708851103502898 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646867) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_661 (z : Nat) :
    Floor LowDonors (1074638204894411921848114 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799855) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_663 (z : Nat) :
    Floor LowDonors (4298552819577662586262066 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803599726) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_664 (z : Nat) :
    Floor LowDonors (1074638204894414456317234 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799859) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_665 (z : Nat) :
    Floor LowDonors (3626903941518646836449074 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12010017837149058) (alpha := 30399297484750848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_666 (z : Nat) :
    Floor LowDonors (805978653670814167205938 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852699802) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_668 (z : Nat) :
    Floor LowDonors (3060200200656866199245362 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2533363137524049) (alpha := 6412351813189632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_670 (z : Nat) :
    Floor LowDonors (2149276409789303832012082 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803600507) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_672 (z : Nat) :
    Floor LowDonors (14167593521560366128946 + 35860470479291368341504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 108597528184) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_673 (z : Nat) :
    Floor LowDonors (2149276409789304250976050 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431256) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_674 (z : Nat) :
    Floor LowDonors (2417935961012969150744626 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558101153) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_675 (z : Nat) :
    Floor LowDonors (33582443902950167753266 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607809) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_676 (z : Nat) :
    Floor LowDonors (56670374086228406978866 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 54298764092) (alpha := 137438953472)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_677 (z : Nat) :
    Floor LowDonors (2417935961012412043436338 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235148) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_678 (z : Nat) :
    Floor LowDonors (215170326608648482886194 + 544630895404237656686592 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 178127095607127) (alpha := 450868486864896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_680 (z : Nat) :
    Floor LowDonors (3223914614683227603062578 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10675571410799116) (alpha := 27021597764222976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_681 (z : Nat) :
    Floor LowDonors (3626903941518630528995122 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12010017837149004) (alpha := 30399297484750848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_683 (z : Nat) :
    Floor LowDonors (1360088978069486756991538 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232718) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_685 (z : Nat) :
    Floor LowDonors (1813451970759317162594866 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643626) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_686 (z : Nat) :
    Floor LowDonors (1074638204894410572187954 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799853) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_688 (z : Nat) :
    Floor LowDonors (31877085423503609841970 + 80686058578405578768384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 52778398698406) (alpha := 133590662774784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_692 (z : Nat) :
    Floor LowDonors (2417935961012420156152114 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235150) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_695 (z : Nat) :
    Floor LowDonors (805978653670969800118066 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852700317) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_696 (z : Nat) :
    Floor LowDonors (3060200200656963488260402 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235162) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_698 (z : Nat) :
    Floor LowDonors (2149276409789252810256946 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950900104) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_699 (z : Nat) :
    Floor LowDonors (1611957307341939632492338 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705400636) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_703 (z : Nat) :
    Floor LowDonors (42502780564680048265522 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470325) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_704 (z : Nat) :
    Floor LowDonors (805978653670969766763058 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431254) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_705 (z : Nat) :
    Floor LowDonors (2720177956139523065549362 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2251878344465893) (alpha := 5699868278390784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_709 (z : Nat) :
    Floor LowDonors (90774981538044813165106 + 229766158998662761414656 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 309248429872) (alpha := 782757789696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_710 (z : Nat) :
    Floor LowDonors (765050050164262520883250 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2533363137524201) (alpha := 6412351813189632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_711 (z : Nat) :
    Floor LowDonors (4080266934209400317020210 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13511270066795746) (alpha := 34199209670344704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_712 (z : Nat) :
    Floor LowDonors (170011122259957056836146 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396530141) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_713 (z : Nat) :
    Floor LowDonors (402989326838417012705074 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362705935) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_715 (z : Nat) :
    Floor LowDonors (1813451970772873386381106 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6005008918619397) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_716 (z : Nat) :
    Floor LowDonors (968266469746162483480882 + 2450839029319069455089664 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 950011176578459) (alpha := 2404631929946112)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_717 (z : Nat) :
    Floor LowDonors (2720177956138803423646258 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2251878344465297) (alpha := 5699868278390784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_718 (z : Nat) :
    Floor LowDonors (2149276409788684410065458 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799741) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_722 (z : Nat) :
    Floor LowDonors (26896290826085997889330 + 68078861925529707085824 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 695808967214) (alpha := 1761205026816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_723 (z : Nat) :
    Floor LowDonors (408487416921174609531442 + 1033947715493982426365952 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 338163158066714) (alpha := 855945643032576)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_724 (z : Nat) :
    Floor LowDonors (56670374086465222231858 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1466066630516) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_729 (z : Nat) :
    Floor LowDonors (1089299778455952267240754 + 2757193907983953136975872 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1803536843021629) (alpha := 4565043429507072)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_731 (z : Nat) :
    Floor LowDonors (430340653217186377965874 + 1089261790808475313373184 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396529051) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_733 (z : Nat) :
    Floor LowDonors (3626903941517693187834418 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 93828264352700) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_734 (z : Nat) :
    Floor LowDonors (127508341693975034464306 + 322744234313622315073536 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189587138) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_736 (z : Nat) :
    Floor LowDonors (9445062347701854916402 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117564) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_737 (z : Nat) :
    Floor LowDonors (201494663417642500638514 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5212681352926) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_739 (z : Nat) :
    Floor LowDonors (67164887805878717219890 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607804) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_740 (z : Nat) :
    Floor LowDonors (4080266934207340352410162 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516697230) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_741 (z : Nat) :
    Floor LowDonors (170011122258642796843570 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396529053) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_742 (z : Nat) :
    Floor LowDonors (2040133467103572973945906 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189587131) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_743 (z : Nat) :
    Floor LowDonors (4080266934207204614620978 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 105556797396783) (alpha := 267181325549568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_744 (z : Nat) :
    Floor LowDonors (1020066733551846966939442 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516697269) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_745 (z : Nat) :
    Floor LowDonors (4298552819576548685026354 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607805) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_747 (z : Nat) :
    Floor LowDonors (765050050163853275318578 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 93828264352696) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_748 (z : Nat) :
    Floor LowDonors (170011122258637258739506 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116197) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_750 (z : Nat) :
    Floor LowDonors (5312847570582419313202 + 13447676429734263128064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4398199891531) (alpha := 11132555231232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_752 (z : Nat) :
    Floor LowDonors (170011122258639172964914 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396529050) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_753 (z : Nat) :
    Floor LowDonors (573787537622918755503922 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1900022353142229) (alpha := 4809263859892224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_754 (z : Nat) :
    Floor LowDonors (85005561129320678462002 + 215162822875748210049024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 70371198264525) (alpha := 178120883699712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_757 (z : Nat) :
    Floor LowDonors (302241995126460550370098 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362705853) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_758 (z : Nat) :
    Floor LowDonors (268659551223523241505586 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607805) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_761 (z : Nat) :
    Floor LowDonors (765050050163876266658098 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1266681568761459) (alpha := 3206175906594816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_762 (z : Nat) :
    Floor LowDonors (1147575075246335860295986 + 2904698108822600835661824 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1900022353143054) (alpha := 4809263859892224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_763 (z : Nat) :
    Floor LowDonors (1813451970759641892541234 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235160) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_764 (z : Nat) :
    Floor LowDonors (1813451970759642974706994 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470322) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_765 (z : Nat) :
    Floor LowDonors (805978653674170654443826 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901647215) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_767 (z : Nat) :
    Floor LowDonors (1360088978075256658217266 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2251878344474990) (alpha := 5699868278390784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_768 (z : Nat) :
    Floor LowDonors (1074638204894127841348402 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215613) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_769 (z : Nat) :
    Floor LowDonors (604483990252949236126258 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409881078) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_772 (z : Nat) :
    Floor LowDonors (100747331708825365793074 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293692) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_773 (z : Nat) :
    Floor LowDonors (2417935961011784956809778 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639524307) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_774 (z : Nat) :
    Floor LowDonors (226681496344857037492018 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821621) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_775 (z : Nat) :
    Floor LowDonors (1611957307341060041704498 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587355) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_776 (z : Nat) :
    Floor LowDonors (906725985379426736787250 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459286485) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_778 (z : Nat) :
    Floor LowDonors (2417935961011684959373618 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940527) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_779 (z : Nat) :
    Floor LowDonors (151120997563238047959346 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940539) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_780 (z : Nat) :
    Floor LowDonors (805978653674171761029682 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803294431) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_781 (z : Nat) :
    Floor LowDonors (510033366778186530853426 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189589031) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_782 (z : Nat) :
    Floor LowDonors (151120997563907072747314 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 868780225489) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_783 (z : Nat) :
    Floor LowDonors (765050050167279650956594 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1266681568767094) (alpha := 3206175906594816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_784 (z : Nat) :
    Floor LowDonors (537319102447063820542258 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_115378)
    .b124416_115378Path
    (r := Row314JointInterior.b124416_115378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3475120901949) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_785 (z : Nat) :
    Floor LowDonors (805978653670596200755762 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293691) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_786 (z : Nat) :
    Floor LowDonors (1992317838968453948722 + 5042878661150348673024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3298649918647) (alpha := 8349416423424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_787 (z : Nat) :
    Floor LowDonors (2149276409788256042033458 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431228) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_789 (z : Nat) :
    Floor LowDonors (35861721101432148305458 + 90771815900706276114432 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2473987438985) (alpha := 6262062317568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_790 (z : Nat) :
    Floor LowDonors (4590300300983318141618482 + 11618792435290403342647296 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7600089412568868) (alpha := 19237055439568896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_791 (z : Nat) :
    Floor LowDonors (2836718173062503221042 + 7180192468708211294208 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 73386102009) (alpha := 185752092672)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_793 (z : Nat) :
    Floor LowDonors (53792581652148254920498 + 136157723851059414171648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 178127095607081) (alpha := 450868486864896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_794 (z : Nat) :
    Floor LowDonors (30258327179333394123058 + 76588719666220920471552 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 89063547803539) (alpha := 225434243432448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_795 (z : Nat) :
    Floor LowDonors (4080266934207218094776626 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646841) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_797 (z : Nat) :
    Floor LowDonors (3442725225737340329880370 + 8714094326467802506985472 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 105556797396783) (alpha := 267181325549568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_798 (z : Nat) :
    Floor LowDonors (1147575075245780089250098 + 2904698108822600835661824 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 375313057410790) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_800 (z : Nat) :
    Floor LowDonors (2241357568848402616882 + 5673238493794142257152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1855490579246) (alpha := 4696546738176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_801 (z : Nat) :
    Floor LowDonors (510033366777947516695090 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 105556797397207) (alpha := 267181325549568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_803 (z : Nat) :
    Floor LowDonors (242066617435627482624562 + 612709757329767363772416 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9895949755986) (alpha := 25048249270272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_808 (z : Nat) :
    Floor LowDonors (191262512540966758158898 + 484116351470433472610304 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 158335196095179) (alpha := 400771988324352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_809 (z : Nat) :
    Floor LowDonors (14167593521553096460594 + 35860470479291368341504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607805) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_810 (z : Nat) :
    Floor LowDonors (8395610975735165143858 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803901) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_811 (z : Nat) :
    Floor LowDonors (161377744956440744387890 + 408473171553178242514944 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 267190643410615) (alpha := 676302730297344)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_815 (z : Nat) :
    Floor LowDonors (80688872478222349799986 + 204236585776589121257472 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 66797660852655) (alpha := 169075682574336)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_816 (z : Nat) :
    Floor LowDonors (1291021959651557543905330 + 3267785372425425940119552 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4275050294569986) (alpha := 10820843684757504)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_817 (z : Nat) :
    Floor LowDonors (2040133467103695578370610 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1688908758348635) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_818 (z : Nat) :
    Floor LowDonors (510033366775924222316338 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1688908758348636) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_821 (z : Nat) :
    Floor LowDonors (33582443902941210494770 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 868780225486) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_822 (z : Nat) :
    Floor LowDonors (18890124695404002035506 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 488688876835) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_823 (z : Nat) :
    Floor LowDonors (1611957307341166194345778 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823421) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_824 (z : Nat) :
    Floor LowDonors (42502780564659969532210 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 868780225486) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_602
end CollatzConjecture.R201ReceiptsInterior4
