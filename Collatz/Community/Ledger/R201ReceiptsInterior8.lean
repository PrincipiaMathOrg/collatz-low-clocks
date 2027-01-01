-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R201ReceiptsInteriorCore

namespace CollatzConjecture.R201ReceiptsInterior8
open CollatzConjecture.R201ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_1474 (z : Nat) :
    Floor LowDonors (170011122258586022744626 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396529006) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1476 (z : Nat) :
    Floor LowDonors (340022244517181419571506 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116042) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1478 (z : Nat) :
    Floor LowDonors (805978653670332306159922 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362705850) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1480 (z : Nat) :
    Floor LowDonors (1611957307340711835647794 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823408) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1481 (z : Nat) :
    Floor LowDonors (680044489034343661324594 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232055) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1482 (z : Nat) :
    Floor LowDonors (1208967980505532413921586 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117556) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1483 (z : Nat) :
    Floor LowDonors (56670374086196897550898 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132176336) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1484 (z : Nat) :
    Floor LowDonors (3626903941518404229681970 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_42162)
    .b124416_42162Path
    (r := Row314JointInterior.b124416_42162[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470292) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1485 (z : Nat) :
    Floor LowDonors (573787537623028679823154 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1900022353142593) (alpha := 4809263859892224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1489 (z : Nat) :
    Floor LowDonors (17930860550719658150194 + 45385907950353138057216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 52778398698403) (alpha := 133590662774784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1491 (z : Nat) :
    Floor LowDonors (2295150150492116267184946 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 118751397071410) (alpha := 300578991243264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1494 (z : Nat) :
    Floor LowDonors (47815628135255407104562 + 121029087867608368152576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 39583799023805) (alpha := 100192997081088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1496 (z : Nat) :
    Floor LowDonors (2295150150492558541492786 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1900022353142961) (alpha := 4809263859892224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1498 (z : Nat) :
    Floor LowDonors (127508341694057811878194 + 322744234313622315073536 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823446) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1501 (z : Nat) :
    Floor LowDonors (56670374086253369659954 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132176382) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1502 (z : Nat) :
    Floor LowDonors (1574177057951482775602 + 3984496719921263149056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5212681352930) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1504 (z : Nat) :
    Floor LowDonors (3060200200657679458013746 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2533363137524722) (alpha := 6412351813189632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1505 (z : Nat) :
    Floor LowDonors (1208967980506755619166002 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7819022029395) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1507 (z : Nat) :
    Floor LowDonors (1208967980515281992060722 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803955) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1510 (z : Nat) :
    Floor LowDonors (1360088978122945768605490 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 35185599133654) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1512 (z : Nat) :
    Floor LowDonors (680044489033717896537394 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172231019) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1513 (z : Nat) :
    Floor LowDonors (3626903941513175039625010 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 93828264352584) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1514 (z : Nat) :
    Floor LowDonors (255016683387645148620082 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189586632) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1515 (z : Nat) :
    Floor LowDonors (15938542711727790527026 + 40343029289202789384192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13194599674581) (alpha := 33397665693696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1516 (z : Nat) :
    Floor LowDonors (63754170846911176144690 + 161372117156811157536768 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 105556797396656) (alpha := 267181325549568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1517 (z : Nat) :
    Floor LowDonors (1721362612866605098034482 + 4357047163233901253492736 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2850033529709782) (alpha := 7213895789838336)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1518 (z : Nat) :
    Floor LowDonors (4080266934202323394400818 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516693077) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1520 (z : Nat) :
    Floor LowDonors (31877085423455813014066 + 80686058578405578768384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 26389199349163) (alpha := 66795331387392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1521 (z : Nat) :
    Floor LowDonors (151120997563049730060850 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235055) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1522 (z : Nat) :
    Floor LowDonors (161377744956245105838130 + 408473171553178242514944 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 534381286820586) (alpha := 1352605460594688)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1525 (z : Nat) :
    Floor LowDonors (18890124695396192341810 + 47813960639055157788672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235105) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1527 (z : Nat) :
    Floor LowDonors (4722531173848899686962 + 11953490159763789447168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3909511014693) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1528 (z : Nat) :
    Floor LowDonors (134329775611705348375090 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_44722)
    .b124416_44722Path
    (r := Row314JointInterior.b124416_44722[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3475120901948) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1529 (z : Nat) :
    Floor LowDonors (50373665854388291015218 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823402) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1531 (z : Nat) :
    Floor LowDonors (50373665854387890241330 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 325792584555) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1532 (z : Nat) :
    Floor LowDonors (25186832927193945120562 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 325792584555) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1533 (z : Nat) :
    Floor LowDonors (16791221951463274891570 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1737560450974) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1534 (z : Nat) :
    Floor LowDonors (765050050163516816265778 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 633340784380432) (alpha := 1603087953297408)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1535 (z : Nat) :
    Floor LowDonors (840509088314422814002 + 2127464435172803346432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1391617934427) (alpha := 3522410053632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1536 (z : Nat) :
    Floor LowDonors (1147575075245272828868914 + 2904698108822600835661824 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14843924633914) (alpha := 37572373905408)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1541 (z : Nat) :
    Floor LowDonors (2720177956137022768507186 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396528988) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1544 (z : Nat) :
    Floor LowDonors (50373665854397200124722 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823408) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1546 (z : Nat) :
    Floor LowDonors (1936532939476757843669554 + 4901678058638138910179328 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 400785965115815) (alpha := 1014454095446016)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1547 (z : Nat) :
    Floor LowDonors (1360088978068723945720114 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_73906)
    .b124416_73906Path
    (r := Row314JointInterior.b124416_73906[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4398199891529) (alpha := 11132555231232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1548 (z : Nat) :
    Floor LowDonors (322755489912793113858610 + 816946343106356485029888 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 267190643410542) (alpha := 676302730297344)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1549 (z : Nat) :
    Floor LowDonors (3267899335367030597259826 + 8271581723951859410927616 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2705305264531762) (alpha := 6847565144260608)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1553 (z : Nat) :
    Floor LowDonors (191262512540914713612082 + 484116351470433472610304 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 633340784380549) (alpha := 1603087953297408)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1557 (z : Nat) :
    Floor LowDonors (10625695141161906358066 + 26895352859468526256128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 274887493219) (alpha := 695784701952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1558 (z : Nat) :
    Floor LowDonors (2295150150490975602083890 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7600089412566606) (alpha := 19237055439568896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1561 (z : Nat) :
    Floor LowDonors (113340748172377115628082 + 286883763834330946732032 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 93828264352659) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1562 (z : Nat) :
    Floor LowDonors (71723442202831937064754 + 181543631801412552228864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 237502794142668) (alpha := 601157982486528)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1565 (z : Nat) :
    Floor LowDonors (226681496344746611479090 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528705313) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1568 (z : Nat) :
    Floor LowDonors (170011122258624165054514 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116154) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1569 (z : Nat) :
    Floor LowDonors (42502780564656044101426 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396529037) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1570 (z : Nat) :
    Floor LowDonors (604483990253067577379122 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235146) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1571 (z : Nat) :
    Floor LowDonors (255016683388012875067954 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117571) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1577 (z : Nat) :
    Floor LowDonors (86165314506791603442226 + 218098346237011918061568 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 71331291154681) (alpha := 180551034077184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1578 (z : Nat) :
    Floor LowDonors (573787537623034551841330 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7819022029392) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1581 (z : Nat) :
    Floor LowDonors (151120997563268619348274 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_1714)
    .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 217195056370) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1584 (z : Nat) :
    Floor LowDonors (3060200200656193213190194 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20146)
    .b124416_20146Path
    (r := Row314JointInterior.b124416_20146[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 79167598047608) (alpha := 200385994162176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1585 (z : Nat) :
    Floor LowDonors (20172218119559867830834 + 51059146444147280314368 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16699415213166) (alpha := 42268920643584)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1586 (z : Nat) :
    Floor LowDonors (373559594806664220466 + 945539748965690376192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1236993719492) (alpha := 3131031158784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1588 (z : Nat) :
    Floor LowDonors (3873065878955493629399602 + 9803356117276277820358656 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3206287720928169) (alpha := 8115632763568128)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1590 (z : Nat) :
    Floor LowDonors (906725985379614241560370 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_32946)
    .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044088) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1591 (z : Nat) :
    Floor LowDonors (255016683388016597813554 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117572) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1593 (z : Nat) :
    Floor LowDonors (1936532939477754404086066 + 4901678058638138910179328 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 50098245639500) (alpha := 126806761930752)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1594 (z : Nat) :
    Floor LowDonors (201494663417692297810738 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5212681352928) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1599 (z : Nat) :
    Floor LowDonors (315190908118123444018 + 797799163189801254912 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 521856725409) (alpha := 1320903770112)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1600 (z : Nat) :
    Floor LowDonors (453362992689807120780082 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_32946)
    .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044088) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1601 (z : Nat) :
    Floor LowDonors (191262512541012358631986 + 484116351470433472610304 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 158335196095217) (alpha := 400771988324352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1602 (z : Nat) :
    Floor LowDonors (31554680605514491186 + 79869999842655731712 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 52244598011) (alpha := 132239526912)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1603 (z : Nat) :
    Floor LowDonors (3223914614683057556955442 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_115378)
    .b124416_115378Path
    (r := Row314JointInterior.b124416_115378[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411713) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1606 (z : Nat) :
    Floor LowDonors (860681306434551744860722 + 2178523581616950626746368 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 712508382428479) (alpha := 1803473947459584)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1607 (z : Nat) :
    Floor LowDonors (8395610975737127670322 + 21250649172913403461632 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803904) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1609 (z : Nat) :
    Floor LowDonors (63109361211028982578 + 159739999685311463424 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 52244598011) (alpha := 132239526912)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1611 (z : Nat) :
    Floor LowDonors (75560498781634192773682 + 191255842556220631154688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235146) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1612 (z : Nat) :
    Floor LowDonors (4080266934208244208144946 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516697978) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1614 (z : Nat) :
    Floor LowDonors (3060200200656183491692594 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10133452550093939) (alpha := 25649407252758528)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1615 (z : Nat) :
    Floor LowDonors (680044489034707778703922 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116329) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1618 (z : Nat) :
    Floor LowDonors (680044489034708990133298 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396529080) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1619 (z : Nat) :
    Floor LowDonors (3541898380389108191794 + 8965117619822842085376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2932133261021) (alpha := 7421703487488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1620 (z : Nat) :
    Floor LowDonors (3442725225738213159412018 + 8714094326467802506985472 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232660) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1621 (z : Nat) :
    Floor LowDonors (382525025082023741264434 + 968232702940866945220608 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 316670392190435) (alpha := 801543976648704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1622 (z : Nat) :
    Floor LowDonors (31877085423501974393650 + 80686058578405578768384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_1714)
    .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 217195056370) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1624 (z : Nat) :
    Floor LowDonors (4080266934208252722381106 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_1714)
    .b41472_1714Path
    (r := Row314JointInterior.b41472_1714[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 217195056370) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1625 (z : Nat) :
    Floor LowDonors (3060200200656189554514226 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 79167598047608) (alpha := 200385994162176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1626 (z : Nat) :
    Floor LowDonors (1147575075246068759398450 + 2904698108822600835661824 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3800044706285226) (alpha := 9618527719784448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1628 (z : Nat) :
    Floor LowDonors (402989326835382976490290 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_41138)
    .b41472_41138Path
    (r := Row314JointInterior.b41472_41138[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5212681352927) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1630 (z : Nat) :
    Floor LowDonors (1208967980506150889212210 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117572) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1636 (z : Nat) :
    Floor LowDonors (1530100100328096264917554 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1266681568761745) (alpha := 3206175906594816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1637 (z : Nat) :
    Floor LowDonors (6296708231802870188338 + 15937986879685052596224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362705856) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1638 (z : Nat) :
    Floor LowDonors (1208967980506150173649714 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_41138)
    .b41472_41138Path
    (r := Row314JointInterior.b41472_41138[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15638044058785) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1639 (z : Nat) :
    Floor LowDonors (906725985379613287123762 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044088) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1640 (z : Nat) :
    Floor LowDonors (484133234869436944785202 + 1225419514659534727544832 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6262280704935) (alpha := 15850845241344)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1641 (z : Nat) :
    Floor LowDonors (363099926152077542816050 + 919064635994651045658624 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[16]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4696710528701) (alpha := 11888133931008)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1642 (z : Nat) :
    Floor LowDonors (3223914614683069536430642 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362705856) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1644 (z : Nat) :
    Floor LowDonors (430340653217298248188210 + 1089261790808475313373184 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[17]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3475120901950) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1646 (z : Nat) :
    Floor LowDonors (340022244517371590775346 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 281484793058178) (alpha := 712483534798848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1647 (z : Nat) :
    Floor LowDonors (1360088978069485851021874 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232717) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1648 (z : Nat) :
    Floor LowDonors (322755489912976093628722 + 816946343106356485029888 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 534381286821390) (alpha := 1352605460594688)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1649 (z : Nat) :
    Floor LowDonors (3223914614683237434285874 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_3762)
    .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411715) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1650 (z : Nat) :
    Floor LowDonors (98386066121928512050 + 249031044995078946816 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 81448146137) (alpha := 206158430208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1653 (z : Nat) :
    Floor LowDonors (2040133467104309747939122 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516698288) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1655 (z : Nat) :
    Floor LowDonors (322755489912986485076530 + 816946343106356485029888 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 133595321705350) (alpha := 338151365148672)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1656 (z : Nat) :
    Floor LowDonors (897555359445827544370 + 2271857773302207479808 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1486068565720) (alpha := 3761479876608)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1657 (z : Nat) :
    Floor LowDonors (906725985379690596535090 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044089) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1660 (z : Nat) :
    Floor LowDonors (4080266934208932141109810 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516698548) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1663 (z : Nat) :
    Floor LowDonors (510033366776077735465522 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189587285) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1667 (z : Nat) :
    Floor LowDonors (3267899335369406164326706 + 8271581723951859410927616 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_8370)
    .b124416_8370Path
    (r := Row314JointInterior.b124416_8370[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 84540789516678) (alpha := 213986410758144)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1668 (z : Nat) :
    Floor LowDonors (2295150150492641894171698 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 475005588285755) (alpha := 1202315964973056)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1670 (z : Nat) :
    Floor LowDonors (9445062347706686754610 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117580) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1672 (z : Nat) :
    Floor LowDonors (2040133467104644430598706 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1688908758349421) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1675 (z : Nat) :
    Floor LowDonors (2040133467104682193455922 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 52778398698418) (alpha := 133590662774784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1676 (z : Nat) :
    Floor LowDonors (573787537623194876547634 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 475005588285785) (alpha := 1202315964973056)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1678 (z : Nat) :
    Floor LowDonors (11346872692255777147186 + 28720769874832845176832 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1174177632175) (alpha := 2972033482752)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1680 (z : Nat) :
    Floor LowDonors (544649889228277393727794 + 1378596953991976568487936 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 178127095607171) (alpha := 450868486864896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1682 (z : Nat) :
    Floor LowDonors (3442725225739233795156274 + 8714094326467802506985472 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11132943475446) (alpha := 28179280429056)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1686 (z : Nat) :
    Floor LowDonors (75560498781656540025394 + 191255842556220631154688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235165) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1687 (z : Nat) :
    Floor LowDonors (3223914614684010528399154 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_3762)
    .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411720) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1688 (z : Nat) :
    Floor LowDonors (906725985379878015435826 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528705496) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1689 (z : Nat) :
    Floor LowDonors (1020066733552367322980146 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_15538)
    .b41472_15538Path
    (r := Row314JointInterior.b41472_15538[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 70371198264560) (alpha := 178120883699712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1693 (z : Nat) :
    Floor LowDonors (42502780564680154991410 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 35185599132277) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1696 (z : Nat) :
    Floor LowDonors (510033366776161740768562 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_27314)
    .b124416_27314Path
    (r := Row314JointInterior.b124416_27314[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3298649918649) (alpha := 8349416423424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1697 (z : Nat) :
    Floor LowDonors (1813451970759684537917746 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132176370) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1699 (z : Nat) :
    Floor LowDonors (645510979826078879713330 + 1633892686212712970059776 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2137525147285986) (alpha := 5410421842378752)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1701 (z : Nat) :
    Floor LowDonors (2720177956139526905409586 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116472) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1702 (z : Nat) :
    Floor LowDonors (2040133467104692748980786 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1688908758349461) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1703 (z : Nat) :
    Floor LowDonors (255016683388086657836338 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189587363) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1704 (z : Nat) :
    Floor LowDonors (215170326608702727522610 + 544630895404237656686592 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 17180468324) (alpha := 43486543872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1705 (z : Nat) :
    Floor LowDonors (161377744956527072809522 + 408473171553178242514944 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 133595321705379) (alpha := 338151365148672)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1706 (z : Nat) :
    Floor LowDonors (1721362612869621834043186 + 4357047163233901253492736 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5700067059429557) (alpha := 14427791579676672)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1708 (z : Nat) :
    Floor LowDonors (816974833842418202431282 + 2067895430987964852731904 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2705305264533949) (alpha := 6847565144260608)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1715 (z : Nat) :
    Floor LowDonors (1813451970759844301298226 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470336) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1716 (z : Nat) :
    Floor LowDonors (3060200200657237242531634 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10133452550097428) (alpha := 25649407252758528)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1717 (z : Nat) :
    Floor LowDonors (510033366776206948354354 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 52778398698423) (alpha := 133590662774784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1722 (z : Nat) :
    Floor LowDonors (1530100100328620358251314 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 79167598047634) (alpha := 200385994162176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1723 (z : Nat) :
    Floor LowDonors (860681306441068644837682 + 2178523581616950626746368 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2783235868880) (alpha := 7044820107264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1725 (z : Nat) :
    Floor LowDonors (151120997564412555203122 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352471241) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1728 (z : Nat) :
    Floor LowDonors (1530100100339678229373234 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[7]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31276088117809) (alpha := 79164837199872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1729 (z : Nat) :
    Floor LowDonors (430340653234198164049714 + 1089261790808475313373184 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 51541404978) (alpha := 130459631616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1731 (z : Nat) :
    Floor LowDonors (56670374088470881407538 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132178218) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1732 (z : Nat) :
    Floor LowDonors (71723442205721872173106 + 181543631801412552228864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 237502794152238) (alpha := 601157982486528)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1734 (z : Nat) :
    Floor LowDonors (3442725225874650371286322 + 8714094326467802506985472 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5700067059653747) (alpha := 14427791579676672)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1735 (z : Nat) :
    Floor LowDonors (10625695141720071451186 + 26895352859468526256128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 81448146141) (alpha := 206158430208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1736 (z : Nat) :
    Floor LowDonors (1074638204893690745573170 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803597325) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1741 (z : Nat) :
    Floor LowDonors (4298552819579435266904626 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803601193) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_1474
end CollatzConjecture.R201ReceiptsInterior8
