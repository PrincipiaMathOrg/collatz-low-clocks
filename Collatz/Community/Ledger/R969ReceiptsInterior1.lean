-- R=969 mod1024 forest bridge discharge (part lean-b13272598d5a;
-- payload n-5ae19bbac0, chunks n-b61902a33d, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R969ReceiptsInteriorCore

namespace CollatzConjecture.R969ReceiptsInterior1
open CollatzConjecture.R969ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_0 (z : Nat) :
    Floor LowDonors (2551313789256821022514 + 2692572175765579235328 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8250333771) (alpha := 8707129344)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1 (z : Nat) :
    Floor LowDonors (18665304357957967666 + 19698744770118549504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 60359092) (alpha := 63700992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2 (z : Nat) :
    Floor LowDonors (2687803827394770542386 + 2836619246897071128576 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8691709652) (alpha := 9172942848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_3 (z : Nat) :
    Floor LowDonors (96760937785902263082802 + 102118292888294560628736 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 312901547570) (alpha := 330225942528)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_4 (z : Nat) :
    Floor LowDonors (387043751143149593075506 + 408473171553178242514944 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1251606190287) (alpha := 1320903770112)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_5 (z : Nat) :
    Floor LowDonors (78655438941635911474 + 83010348331692982272 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 254352726) (alpha := 268435456)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_6 (z : Nat) :
    Floor LowDonors (344038889904912891813682 + 363087263602825104457728 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1112538835810) (alpha := 1174136684544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_7 (z : Nat) :
    Floor LowDonors (458718519873441015963442 + 484116351470433472610304 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1483385114415) (alpha := 1565515579392)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_8 (z : Nat) :
    Floor LowDonors (2516974045920088989490 + 2656331146614175432704 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8139287319) (alpha := 8589934592)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_9 (z : Nat) :
    Floor LowDonors (67958299240602066394930 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 219760757689) (alpha := 231928233984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_10 (z : Nat) :
    Floor LowDonors (135916598480947900489522 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 439521515380) (alpha := 463856467968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_11 (z : Nat) :
    Floor LowDonors (30203688551314889023282 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 97671447860) (alpha := 103079215104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_12 (z : Nat) :
    Floor LowDonors (60407377102682783391538 + 63751947518740210384896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 195342895723) (alpha := 206158430208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_13 (z : Nat) :
    Floor LowDonors (362444262616052489428786 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374352) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_14 (z : Nat) :
    Floor LowDonors (80543169470158300421938 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194298) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_15 (z : Nat) :
    Floor LowDonors (1933036067285018333060914 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6250972663221) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_16 (z : Nat) :
    Floor LowDonors (3866072134570398909112114 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12501945326446) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_17 (z : Nat) :
    Floor LowDonors (20619051384374659746275122 + 21760664753063325144711168 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 66677041741055) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_18 (z : Nat) :
    Floor LowDonors (7550922137839774986034 + 7968993439842526298112 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16278574641) (alpha := 17179869184)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_19 (z : Nat) :
    Floor LowDonors (4535668958717087822386 + 4786794979138807529472 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4889086678) (alpha := 5159780352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_20 (z : Nat) :
    Floor LowDonors (6371090553768361046578 + 6723838214867131564032 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6867523675) (alpha := 7247757312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_21 (z : Nat) :
    Floor LowDonors (11811637913550211378 + 12465611924840644608 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1448618273) (alpha := 1528823808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_22 (z : Nat) :
    Floor LowDonors (318914223661424724274 + 336571521970697404416 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 39112693444) (alpha := 41278242816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_23 (z : Nat) :
    Floor LowDonors (31497701102411991346 + 33241631799575052288 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3862982066) (alpha := 4076863488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_24 (z : Nat) :
    Floor LowDonors (4666326089263630642 + 4924686192529637376 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 572293637) (alpha := 603979776)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_25 (z : Nat) :
    Floor LowDonors (9332652179924863282 + 9849372385059274752 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1144587277) (alpha := 1207959552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_26 (z : Nat) :
    Floor LowDonors (83993869606043404594 + 88644351465533472768 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10301285514) (alpha := 10871635968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_27 (z : Nat) :
    Floor LowDonors (6803503438062710573362 + 7180192468708211294208 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 834404126857) (alpha := 880602513408)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_28 (z : Nat) :
    Floor LowDonors (12443536237647776050 + 13132496513412366336 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1526116370) (alpha := 1610612736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_29 (z : Nat) :
    Floor LowDonors (335975478420212697394 + 354577405862133891072 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 41205142064) (alpha := 43486543872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_30 (z : Nat) :
    Floor LowDonors (2015852870536417921330 + 2127464435172803346432 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 247230852400) (alpha := 260919263232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_31 (z : Nat) :
    Floor LowDonors (8063411482149864491314 + 8509857740691213385728 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 988923409609) (alpha := 1043677052928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_32 (z : Nat) :
    Floor LowDonors (265462106409827191090 + 280159925619463815168 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 32557149285) (alpha := 34359738368)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_33 (z : Nat) :
    Floor LowDonors (796386319224123050290 + 840479776858391445504 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 97671447860) (alpha := 103079215104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_34 (z : Nat) :
    Floor LowDonors (9556635830696696498482 + 10085757322300697346048 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374352) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_35 (z : Nat) :
    Floor LowDonors (258029167428749298387250 + 272315447702118828343296 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 31645549107570) (alpha := 33397665693696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_36 (z : Nat) :
    Floor LowDonors (2123696851263939561778 + 2241279404955710521344 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194298) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_37 (z : Nat) :
    Floor LowDonors (16989574810121299708210 + 17930235239645684170752 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554405) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_38 (z : Nat) :
    Floor LowDonors (67958299240489391638834 + 71720940958582736683008 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217629) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_39 (z : Nat) :
    Floor LowDonors (2612545320220504925441842 + 2757193907983953136975872 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 61807713098) (alpha := 65229815808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_40 (z : Nat) :
    Floor LowDonors (516058334856349774810930 + 544630895404237656686592 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12208930980) (alpha := 12884901888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_41 (z : Nat) :
    Floor LowDonors (3826970683913006781490 + 4038858263648368852992 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12375500658) (alpha := 13060694016)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_42 (z : Nat) :
    Floor LowDonors (290282813357195597222962 + 306354878664883681886208 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 938704642714) (alpha := 990677827584)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_43 (z : Nat) :
    Floor LowDonors (21502430618911999038514 + 22692953975176569028608 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 69533677235) (alpha := 73383542784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_44 (z : Nat) :
    Floor LowDonors (43004861238184968492082 + 45385907950353138057216 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 139067354474) (alpha := 146767085568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_45 (z : Nat) :
    Floor LowDonors (3185545276911955776562 + 3361919107433565782016 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10301285514) (alpha := 10871635968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_46 (z : Nat) :
    Floor LowDonors (28669907492002988856370 + 30257271966902092038144 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 92711569648) (alpha := 97844723712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_47 (z : Nat) :
    Floor LowDonors (19113271661421160862770 + 20171514644601394692096 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 61807713098) (alpha := 65229815808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_48 (z : Nat) :
    Floor LowDonors (172019444952585834632242 + 181543631801412552228864 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 556269417904) (alpha := 587068342272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_49 (z : Nat) :
    Floor LowDonors (4644525013717451735340082 + 4901678058638138910179328 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 15019274283474) (alpha := 15850845241344)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_50 (z : Nat) :
    Floor LowDonors (38226543322894054495282 + 40343029289202789384192 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 123615426199) (alpha := 130459631616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_51 (z : Nat) :
    Floor LowDonors (114679629968476391380018 + 121029087867608368152576 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 370846278602) (alpha := 391378894848)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_52 (z : Nat) :
    Floor LowDonors (76453086645530604114994 + 80686058578405578768384 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 247230852400) (alpha := 260919263232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_53 (z : Nat) :
    Floor LowDonors (16989574810112035165234 + 17930235239645684170752 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 54940189420) (alpha := 57982058496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_54 (z : Nat) :
    Floor LowDonors (50968724430439571035186 + 53790705718937052512256 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 164820568266) (alpha := 173946175488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_55 (z : Nat) :
    Floor LowDonors (305812346582277614769202 + 322744234313622315073536 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 988923409609) (alpha := 1043677052928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_56 (z : Nat) :
    Floor LowDonors (611624693164297724662834 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1977846819220) (alpha := 2087354105856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_57 (z : Nat) :
    Floor LowDonors (135916598480949173064754 + 143441881917165473366016 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 439521515380) (alpha := 463856467968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_58 (z : Nat) :
    Floor LowDonors (30203688551316161598514 + 31875973759370105192448 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 97671447860) (alpha := 103079215104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_59 (z : Nat) :
    Floor LowDonors (90611065654051950335026 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 293014343586) (alpha := 309237645312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_60 (z : Nat) :
    Floor LowDonors (14678992635946499909129266 + 15491723247053871123529728 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 47468323661356) (alpha := 50096498540544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_61 (z : Nat) :
    Floor LowDonors (362444262616053762004018 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1172057374352) (alpha := 1236950581248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_62 (z : Nat) :
    Floor LowDonors (80543169470159572997170 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 260457194298) (alpha := 274877906944)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_63 (z : Nat) :
    Floor LowDonors (241629508410582184530994 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 781371582900) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_64 (z : Nat) :
    Floor LowDonors (161086338940370878764082 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388599) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_65 (z : Nat) :
    Floor LowDonors (644345355761638713365554 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2083657554405) (alpha := 2199023255552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_66 (z : Nat) :
    Floor LowDonors (1288690711523329159500850 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4167315108813) (alpha := 4398046511104)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_67 (z : Nat) :
    Floor LowDonors (11598216403710685535310898 + 12240373923598120393900032 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 37505835979342) (alpha := 39582418599936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_68 (z : Nat) :
    Floor LowDonors (7732144269140542858499122 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103602)
    .b124416_103602Path
    (r := Row314JointInterior.b124416_103602[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 25003890652894) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_69 (z : Nat) :
    Floor LowDonors (5102627578565610025522 + 5385144351531158470656 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 23177892410) (alpha := 24461180928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_70 (z : Nat) :
    Floor LowDonors (10205255157162613518898 + 10770288703062316941312 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 46355784823) (alpha := 48922361856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_71 (z : Nat) :
    Floor LowDonors (335975478422831739442 + 354577405862133891072 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1526116370) (alpha := 1610612736)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_72 (z : Nat) :
    Floor LowDonors (114679629968296813376050 + 121029087867608368152576 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 520914388599) (alpha := 549755813888)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_73 (z : Nat) :
    Floor LowDonors (1032116669714922468127282 + 1089261790808475313373184 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4688229497415) (alpha := 4947802324992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_74 (z : Nat) :
    Floor LowDonors (1834874079493219916034610 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8334630217629) (alpha := 8796093022208)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_75 (z : Nat) :
    Floor LowDonors (774087502287866252617522 + 816946343106356485029888 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 61807713098) (alpha := 65229815808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_76 (z : Nat) :
    Floor LowDonors (6192700018290383348164402 + 6535570744850851880239104 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 494461704803) (alpha := 521838526464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_77 (z : Nat) :
    Floor LowDonors (2752311119244744465966898 + 2904698108822600835661824 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 219760757689) (alpha := 231928233984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_78 (z : Nat) :
    Floor LowDonors (611624693169675983775538 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 48835723929) (alpha := 51539607552)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_79 (z : Nat) :
    Floor LowDonors (19571990181259561361860402 + 20655630996071828164706304 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1562743165803) (alpha := 1649267441664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_80 (z : Nat) :
    Floor LowDonors (1275656894649401024818 + 1346286087882789617664 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 33001335093) (alpha := 34828517376)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_81 (z : Nat) :
    Floor LowDonors (188986206614325502258 + 199449790797450313728 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4889086678) (alpha := 5159780352)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_82 (z : Nat) :
    Floor LowDonors (15307882735660172517682 + 16155433054593475411968 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 396016021144) (alpha := 417942208512)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_83 (z : Nat) :
    Floor LowDonors (1133917239674859102514 + 1196698744784701882368 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 29334520082) (alpha := 30958682112)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_84 (z : Nat) :
    Floor LowDonors (3023779305795926303026 + 3191196652759205019648 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 78225386890) (alpha := 82556485632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_85 (z : Nat) :
    Floor LowDonors (18142675834841773318450 + 19147179916555230117888 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 469352321356) (alpha := 495338913792)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_86 (z : Nat) :
    Floor LowDonors (12095117223238896394546 + 12764786611036820078592 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 312901547570) (alpha := 330225942528)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_87 (z : Nat) :
    Floor LowDonors (72570703339344975044914 + 76588719666220920471552 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1877409285432) (alpha := 1981355655168)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_88 (z : Nat) :
    Floor LowDonors (265462106408128553266 + 280159925619463815168 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6867523675) (alpha := 7247757312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_89 (z : Nat) :
    Floor LowDonors (21502430619074183766322 + 22692953975176569028608 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 556269417904) (alpha := 587068342272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_90 (z : Nat) :
    Floor LowDonors (64507291857194920911154 + 68078861925529707085824 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1668808253717) (alpha := 1761205026816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_91 (z : Nat) :
    Floor LowDonors (58991579201814077746 + 62257761248769736704 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_106674)
    .b124416_106674Path
    (r := Row314JointInterior.b124416_106674[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1526116370) (alpha := 1610612736)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_0
end CollatzConjecture.R969ReceiptsInterior1
