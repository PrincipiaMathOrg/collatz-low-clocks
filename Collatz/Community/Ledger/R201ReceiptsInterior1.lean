-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R201ReceiptsInteriorCore

namespace CollatzConjecture.R201ReceiptsInterior1
open CollatzConjecture.R201ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_0 (z : Nat) :
    Floor LowDonors (12298258265236775218 + 31128880624384868352 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 318156818) (alpha := 805306368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1 (z : Nat) :
    Floor LowDonors (604483990252940515428658 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1954755507345) (alpha := 4947802324992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2 (z : Nat) :
    Floor LowDonors (1074638204894116492489522 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431228) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_3 (z : Nat) :
    Floor LowDonors (16791221951476299239986 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607811) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_5 (z : Nat) :
    Floor LowDonors (3541898380389869831986 + 8965117619822842085376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 91629164405) (alpha := 231928233984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_7 (z : Nat) :
    Floor LowDonors (20753310822597169714 + 52529986053649465344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 17180468325) (alpha := 43486543872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_8 (z : Nat) :
    Floor LowDonors (9445062347706445244722 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 30543054800) (alpha := 77309411328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_9 (z : Nat) :
    Floor LowDonors (1891145448715840473394 + 4786794979138807529472 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6115508498) (alpha := 15479341056)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_13 (z : Nat) :
    Floor LowDonors (67164887806149135577906 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_35506)
    .b41472_35506Path
    (r := Row314JointInterior.b41472_35506[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 217195056370) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_14 (z : Nat) :
    Floor LowDonors (100747331708869854311986 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1303170338231) (alpha := 3298534883328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_16 (z : Nat) :
    Floor LowDonors (1611957307347577365013810 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_20658)
    .b124416_20658Path
    (r := Row314JointInterior.b124416_20658[11]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411792) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_18 (z : Nat) :
    Floor LowDonors (201494663418446710806322 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_32946)
    .b124416_32946Path
    (r := Row314JointInterior.b124416_32946[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2606340676472) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_19 (z : Nat) :
    Floor LowDonors (75560498781890924864818 + 191255842556220631154688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470718) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_20 (z : Nat) :
    Floor LowDonors (16791221951537392781362 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431450) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_21 (z : Nat) :
    Floor LowDonors (4298552819590046743208242 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862809) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_22 (z : Nat) :
    Floor LowDonors (604483990255345979280178 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409883061) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_23 (z : Nat) :
    Floor LowDonors (2149276409788153209852466 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799301) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_24 (z : Nat) :
    Floor LowDonors (3984635677936715163442 + 10085757322300697346048 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 318156818) (alpha := 805306368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_26 (z : Nat) :
    Floor LowDonors (4298552819576308857178162 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14234095214394425) (alpha := 36028797018963968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_27 (z : Nat) :
    Floor LowDonors (5043054529888660525618 + 12764786611036820078592 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4174853803289) (alpha := 10567230160896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_28 (z : Nat) :
    Floor LowDonors (215170326608582810923570 + 544630895404237656686592 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 44531773901767) (alpha := 112717121716224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_29 (z : Nat) :
    Floor LowDonors (16791221951469957452338 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607806) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_30 (z : Nat) :
    Floor LowDonors (47815628135242364990002 + 121029087867608368152576 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1954755507345) (alpha := 4947802324992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_31 (z : Nat) :
    Floor LowDonors (4482715137680929005874 + 11346476987588284514304 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[6]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 91629164405) (alpha := 231928233984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_32 (z : Nat) :
    Floor LowDonors (6724072706521393508914 + 17019715481382426771456 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 91629164405) (alpha := 231928233984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_33 (z : Nat) :
    Floor LowDonors (340022244517427503887922 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_2738)
    .b4608_2738Path
    (r := Row314JointInterior.b4608_2738[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1466066630509) (alpha := 3710851743744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_35 (z : Nat) :
    Floor LowDonors (996158919484664146738 + 2521439330575174336512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_13490)
    .b41472_13490Path
    (r := Row314JointInterior.b41472_13490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 30543054800) (alpha := 77309411328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_36 (z : Nat) :
    Floor LowDonors (151120997563303126780210 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940646) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_38 (z : Nat) :
    Floor LowDonors (402989326835474934816562 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_3762)
    .b41472_3762Path
    (r := Row314JointInterior.b41472_3762[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2606340676463) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_40 (z : Nat) :
    Floor LowDonors (4080266934209193376484146 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 105556797396834) (alpha := 267181325549568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_41 (z : Nat) :
    Floor LowDonors (1721362612870435997836594 + 4357047163233901253492736 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_77490)
    .b124416_77490Path
    (r := Row314JointInterior.b124416_77490[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11132943475451) (alpha := 28179280429056)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_42 (z : Nat) :
    Floor LowDonors (604483990253540748308530 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470390) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_43 (z : Nat) :
    Floor LowDonors (2417935961014166147076658 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639526278) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_44 (z : Nat) :
    Floor LowDonors (2149276409790369871827250 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_86194)
    .b124416_86194Path
    (r := Row314JointInterior.b124416_86194[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803908) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_45 (z : Nat) :
    Floor LowDonors (2361265586927898331186 + 5976745079881894723584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7819022029398) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_46 (z : Nat) :
    Floor LowDonors (63754170847053038668594 + 161372117156811157536768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 52778398698444) (alpha := 133590662774784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_48 (z : Nat) :
    Floor LowDonors (28335187043134722576946 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23457066088197) (alpha := 59373627899904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_50 (z : Nat) :
    Floor LowDonors (107585163304395398546482 + 272315447702118828343296 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 22265886950903) (alpha := 56358560858112)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_51 (z : Nat) :
    Floor LowDonors (63754170847049161101106 + 161372117156811157536768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 211113594793772) (alpha := 534362651099136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_52 (z : Nat) :
    Floor LowDonors (3060200200658360485897522 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5066726275050572) (alpha := 12824703626379264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_53 (z : Nat) :
    Floor LowDonors (226681496345063700861490 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528705575) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_54 (z : Nat) :
    Floor LowDonors (2582043919305489882795826 + 6535570744850851880239104 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8550100589147837) (alpha := 21641687369515008)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_55 (z : Nat) :
    Floor LowDonors (340022244517595154876466 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172233458) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_56 (z : Nat) :
    Floor LowDonors (1530100100329180851483442 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 79167598047663) (alpha := 200385994162176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_57 (z : Nat) :
    Floor LowDonors (151120997563836070628146 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3909511014709) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_59 (z : Nat) :
    Floor LowDonors (2720177956149052816115506 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_30052)
    .b41472_30052Path
    (r := Row314JointInterior.b41472_30052[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 70371198264804) (alpha := 178120883699712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_60 (z : Nat) :
    Floor LowDonors (4080266934207199927112242 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516697114) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_61 (z : Nat) :
    Floor LowDonors (4080266934207200082731314 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 105556797396782) (alpha := 267181325549568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_62 (z : Nat) :
    Floor LowDonors (1208967980506408765133362 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762580) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_63 (z : Nat) :
    Floor LowDonors (1813451970759613195110706 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3002504459287742) (alpha := 7599824371187712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_64 (z : Nat) :
    Floor LowDonors (3626903941517513864429362 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_29874)
    .b41472_29874Path
    (r := Row314JointInterior.b41472_29874[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 93828264352695) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_66 (z : Nat) :
    Floor LowDonors (134329775611759855814962 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724911) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_67 (z : Nat) :
    Floor LowDonors (2149276409788158203523634 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449825) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_69 (z : Nat) :
    Floor LowDonors (5976953516905099727410 + 15128635983451046019072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4947974877973) (alpha := 12524124635136)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_72 (z : Nat) :
    Floor LowDonors (20172218119554993525298 + 51059146444147280314368 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16699415213161) (alpha := 42268920643584)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_74 (z : Nat) :
    Floor LowDonors (12593416463602685300530 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41701450823420) (alpha := 105553116266496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_75 (z : Nat) :
    Floor LowDonors (37780249390806795176242 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235128) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_77 (z : Nat) :
    Floor LowDonors (170011122258636244650034 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116194) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_78 (z : Nat) :
    Floor LowDonors (75560498781616114066738 + 191255842556220631154688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470263) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_80 (z : Nat) :
    Floor LowDonors (2040133467103566930678322 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1688908758348529) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_81 (z : Nat) :
    Floor LowDonors (2720177956138090566398770 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396529042) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_82 (z : Nat) :
    Floor LowDonors (340022244517272538092082 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 281484793058096) (alpha := 712483534798848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_83 (z : Nat) :
    Floor LowDonors (604483990252929062177842 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12466)
    .b13824_12466Path
    (r := Row314JointInterior.b13824_12466[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1954755507345) (alpha := 4947802324992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_84 (z : Nat) :
    Floor LowDonors (2988476758452554058034 + 7564317991725523009536 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8796399783063) (alpha := 22265110462464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_85 (z : Nat) :
    Floor LowDonors (226681496344841527887922 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821570) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_86 (z : Nat) :
    Floor LowDonors (805978653670572181721650 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174749) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_87 (z : Nat) :
    Floor LowDonors (100747331708817976199218 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587362) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_88 (z : Nat) :
    Floor LowDonors (3223914614682242755212082 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293683) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_89 (z : Nat) :
    Floor LowDonors (4080266934207214017913138 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646840) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_90 (z : Nat) :
    Floor LowDonors (1813451970758726066097970 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6005008918572550) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_91 (z : Nat) :
    Floor LowDonors (2720177956138180116517426 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2251878344464781) (alpha := 5699868278390784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_92 (z : Nat) :
    Floor LowDonors (268659551223514987586866 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449816) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_93 (z : Nat) :
    Floor LowDonors (1074638204894094910329394 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899665) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_94 (z : Nat) :
    Floor LowDonors (4298552819576332784628274 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899655) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_95 (z : Nat) :
    Floor LowDonors (1074638204894059801638706 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799272) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_96 (z : Nat) :
    Floor LowDonors (2149276409788190697284914 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803598664) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_97 (z : Nat) :
    Floor LowDonors (1074638204894096317992754 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803598668) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_98 (z : Nat) :
    Floor LowDonors (134329775611760275083058 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449826) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_100 (z : Nat) :
    Floor LowDonors (1020066733551802978701874 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 844454379174280) (alpha := 2137450604396544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_101 (z : Nat) :
    Floor LowDonors (42502780564658460020530 + 107581411437874105024512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 140742396529045) (alpha := 356241767399424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_103 (z : Nat) :
    Floor LowDonors (302241995126460006976306 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940525) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_104 (z : Nat) :
    Floor LowDonors (1360088978069070697351474 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2251878344464748) (alpha := 5699868278390784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_105 (z : Nat) :
    Floor LowDonors (1208967980505840644290354 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639524220) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_107 (z : Nat) :
    Floor LowDonors (21251390282328863183410 + 53790705718937052512256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 17592799566129) (alpha := 44530220924928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_108 (z : Nat) :
    Floor LowDonors (1530100100327679736454962 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044085) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_109 (z : Nat) :
    Floor LowDonors (67164887805878869369138 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1737560450973) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_110 (z : Nat) :
    Floor LowDonors (1360088978069047389140530 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23218)
    .b41472_23218Path
    (r := Row314JointInterior.b41472_23218[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 17592799566129) (alpha := 44530220924928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_112 (z : Nat) :
    Floor LowDonors (2295150150491589957198130 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132176347) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_113 (z : Nat) :
    Floor LowDonors (573787537622897557386034 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 29687849267844) (alpha := 75144747810816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_114 (z : Nat) :
    Floor LowDonors (573787537622897508091954 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1900022353142159) (alpha := 4809263859892224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_115 (z : Nat) :
    Floor LowDonors (322755489912879456864562 + 816946343106356485029888 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 534381286821230) (alpha := 1352605460594688)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_116 (z : Nat) :
    Floor LowDonors (25186832927306067776050 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411793) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_117 (z : Nat) :
    Floor LowDonors (906725985379401471922738 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821599) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_119 (z : Nat) :
    Floor LowDonors (107585163304294174419250 + 272315447702118828343296 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 231936322403) (alpha := 587068342272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_120 (z : Nat) :
    Floor LowDonors (1611957307341158184948274 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349511) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_122 (z : Nat) :
    Floor LowDonors (537319102447052789123890 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607805) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_125 (z : Nat) :
    Floor LowDonors (302241995126768791228978 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940782) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_126 (z : Nat) :
    Floor LowDonors (3223914614685548589221938 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10675571410806802) (alpha := 27021597764222976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_127 (z : Nat) :
    Floor LowDonors (805978653671382420591154 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213175420) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_128 (z : Nat) :
    Floor LowDonors (2521527264946932191794 + 6382393305518410039296 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2087426901646) (alpha := 5283615080448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_129 (z : Nat) :
    Floor LowDonors (226681496345075176477234 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528705585) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_130 (z : Nat) :
    Floor LowDonors (100747331708922826509106 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646925) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_131 (z : Nat) :
    Floor LowDonors (2149276409790366191751730 + 5440166188265831286177792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901801133) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_132 (z : Nat) :
    Floor LowDonors (537319102447588294658098 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901801122) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_134 (z : Nat) :
    Floor LowDonors (2295150150493918963470898 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1900022353144086) (alpha := 4809263859892224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_135 (z : Nat) :
    Floor LowDonors (3626903941519273578141490 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_79026)
    .b124416_79026Path
    (r := Row314JointInterior.b124416_79026[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3909511014695) (alpha := 9895604649984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_136 (z : Nat) :
    Floor LowDonors (2295150150492666249158962 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_26596)
    .b41472_26596Path
    (r := Row314JointInterior.b41472_26596[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132176369) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_137 (z : Nat) :
    Floor LowDonors (453362992689909796687666 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643892) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_138 (z : Nat) :
    Floor LowDonors (53792581652171912417842 + 136157723851059414171648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 44531773901789) (alpha := 112717121716224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_139 (z : Nat) :
    Floor LowDonors (537319102447300104720946 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475450041) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_141 (z : Nat) :
    Floor LowDonors (1813451970759639153861682 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46914132176369) (alpha := 118747255799808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_142 (z : Nat) :
    Floor LowDonors (1020066733552297034158642 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 844454379174689) (alpha := 2137450604396544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_144 (z : Nat) :
    Floor LowDonors (134329775611825094789170 + 340010386766614455386112 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475450041) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_146 (z : Nat) :
    Floor LowDonors (268659551223650238370354 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737725020) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_148 (z : Nat) :
    Floor LowDonors (340022244517432290742834 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 281484793058229) (alpha := 712483534798848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_149 (z : Nat) :
    Floor LowDonors (268659551223650320795954 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475450040) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_150 (z : Nat) :
    Floor LowDonors (3223914614683800662591794 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705400505) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_151 (z : Nat) :
    Floor LowDonors (2417935961012852875479346 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279050382) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_152 (z : Nat) :
    Floor LowDonors (840509088315590087218 + 2127464435172803346432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 695808967214) (alpha := 1761205026816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_154 (z : Nat) :
    Floor LowDonors (2720177956140766055928370 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2251878344466922) (alpha := 5699868278390784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_155 (z : Nat) :
    Floor LowDonors (1074638204895115265591602 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901801020) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_157 (z : Nat) :
    Floor LowDonors (268659551223778886062642 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737725126) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_158 (z : Nat) :
    Floor LowDonors (1360088978069088665749810 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2251878344464778) (alpha := 5699868278390784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_159 (z : Nat) :
    Floor LowDonors (2295150150491587342012978 + 5809396217645201671323648 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1900022353142157) (alpha := 4809263859892224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_160 (z : Nat) :
    Floor LowDonors (1074638204894094832465714 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799330) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_161 (z : Nat) :
    Floor LowDonors (1208967980505857029607986 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762123) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_162 (z : Nat) :
    Floor LowDonors (3442725225737381479260466 + 8714094326467802506985472 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172232388) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_163 (z : Nat) :
    Floor LowDonors (4298552819576378882470450 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799330) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_164 (z : Nat) :
    Floor LowDonors (1530100100327724908939314 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5066726275045754) (alpha := 12824703626379264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_166 (z : Nat) :
    Floor LowDonors (23907814067620412946226 + 60514543933804184076288 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 39583799023792) (alpha := 100192997081088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_170 (z : Nat) :
    Floor LowDonors (7083796760776416839986 + 17930235239645684170752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044085) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_172 (z : Nat) :
    Floor LowDonors (322755489912875467216690 + 816946343106356485029888 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17074)
    .b41472_17074Path
    (r := Row314JointInterior.b41472_17074[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2087426901643) (alpha := 5283615080448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_173 (z : Nat) :
    Floor LowDonors (604483990252921508278834 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_37554)
    .b124416_37554Path
    (r := Row314JointInterior.b124416_37554[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940526) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_174 (z : Nat) :
    Floor LowDonors (4298552819576324322697522 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862454) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_177 (z : Nat) :
    Floor LowDonors (3626903941517523694012210 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 93828264352696) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_179 (z : Nat) :
    Floor LowDonors (226681496344845503050546 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044085) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_181 (z : Nat) :
    Floor LowDonors (56670374086211324496178 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 93828264352696) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_182 (z : Nat) :
    Floor LowDonors (107585163304291812545074 + 272315447702118828343296 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 89063547803536) (alpha := 225434243432448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_183 (z : Nat) :
    Floor LowDonors (4298552819576323563098674 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803598617) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_184 (z : Nat) :
    Floor LowDonors (1074638204894080808388658 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803598617) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_185 (z : Nat) :
    Floor LowDonors (2417935961011672053278002 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279048427) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_187 (z : Nat) :
    Floor LowDonors (537319102447038781181746 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799302) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_189 (z : Nat) :
    Floor LowDonors (1813451970758756928885298 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643161) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_190 (z : Nat) :
    Floor LowDonors (1813451970758753649463858 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643159) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_191 (z : Nat) :
    Floor LowDonors (453362992689688933959730 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643161) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_192 (z : Nat) :
    Floor LowDonors (453362992689689235949618 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643162) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_0
end CollatzConjecture.R201ReceiptsInterior1
