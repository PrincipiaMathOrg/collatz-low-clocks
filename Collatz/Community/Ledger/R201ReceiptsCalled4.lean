-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R201ReceiptsCalledCore

namespace CollatzConjecture.R201ReceiptsCalled4
open CollatzConjecture.R201ReceiptsCalled (called_floor direct_floor floor127_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_1028 (z : Nat) :
    Floor LowDonors (2417935961011810158415666 + 6120186961799060196950016 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21351142821592844) (alpha := 54043195528445952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1029 (z : Nat) :
    Floor LowDonors (805978653670604329094962 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7117047607197622) (alpha := 18014398509481984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1032 (z : Nat) :
    Floor LowDonors (50373665854414253950258 + 127503895037480420769792 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10675571410796748) (alpha := 27021597764222976)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1035 (z : Nat) :
    Floor LowDonors (4298552819576407722785842 + 10880332376531662572355584 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 455491046860632124) (alpha := 1152921504606846976)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1044 (z : Nat) :
    Floor LowDonors (2417935961011761840033586 + 6120186961799060196950016 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21351142821592417) (alpha := 54043195528445952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1052 (z : Nat) :
    Floor LowDonors (4298552819576452417289266 + 10880332376531662572355584 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 455491046860636860) (alpha := 1152921504606846976)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1054 (z : Nat) :
    Floor LowDonors (2149276409788226210767666 + 5440166188265831286177792 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 455491046860636860) (alpha := 1152921504606846976)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1055 (z : Nat) :
    Floor LowDonors (75560498781617407426354 + 191255842556220631154688 * z) :=
  floor127_floor
    (footgs := Row314FootRank.b729_105) .of729_105
    (fg := Row314FootRank.b729_105[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 910982093721274684) (alpha := 2305843009213693952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1058 (z : Nat) :
    Floor LowDonors (4298552819576405514717490 + 10880332376531662572355584 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7117047607197372) (alpha := 18014398509481984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1060 (z : Nat) :
    Floor LowDonors (63754170846988397874994 + 161372117156811157536768 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116193) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1065 (z : Nat) :
    Floor LowDonors (1681018176629591999794 + 4254928870345606692864 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 356254191214156) (alpha := 901736973729792)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1067 (z : Nat) :
    Floor LowDonors (6724072706518327136050 + 17019715481382426771456 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 59375698535692) (alpha := 150289495621632)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1071 (z : Nat) :
    Floor LowDonors (3223914614682306772635442 + 8160249282398746929266688 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28468190428789516) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1075 (z : Nat) :
    Floor LowDonors (302241995126464219877170 + 765023370224882524618752 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_157) .of243_157
    (fg := Row314FootRank.b243_157[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852698998) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1081 (z : Nat) :
    Floor LowDonors (906725985379402123786546 + 2295070110674647573856256 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24020035674291242) (alpha := 60798594969501696)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1085 (z : Nat) :
    Floor LowDonors (2417935961011718353489714 + 6120186961799060196950016 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21351142821592033) (alpha := 54043195528445952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1087 (z : Nat) :
    Floor LowDonors (2417935961011722738697522 + 6120186961799060196950016 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 512427427718209740) (alpha := 1297036692682702848)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1090 (z : Nat) :
    Floor LowDonors (402989326835288002755634 + 1020031160299843366158336 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_153) .of729_153
    (fg := Row314FootRank.b729_153[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 42702285643184237) (alpha := 108086391056891904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1093 (z : Nat) :
    Floor LowDonors (268659551223526515768370 + 680020773533228910772224 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_257) .of729_257
    (fg := Row314FootRank.b729_257[17]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28468190428789616) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1095 (z : Nat) :
    Floor LowDonors (3060200200655452550648626 + 7745861623526935561764864 * z) :=
  called_floor (f := ⟨470098, 419904⟩)
    (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10133452550091519) (alpha := 25649407252758528)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1096 (z : Nat) :
    Floor LowDonors (15938542711747154508850 + 40343029289202789384192 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_206) .of243_206
    (fg := Row314FootRank.b243_206[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1688908758348586) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1099 (z : Nat) :
    Floor LowDonors (302241995126467397125426 + 765023370224882524618752 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 64053428464776652) (alpha := 162129586585337856)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1103 (z : Nat) :
    Floor LowDonors (67164887805881336167474 + 170005193383307227693056 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7117047607197372) (alpha := 18014398509481984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1115 (z : Nat) :
    Floor LowDonors (442737297548413249330 + 1120639702477855260672 * z) :=
  called_floor (f := ⟨447634, 419904⟩)
    (gs := Row314JointCheap.book729_48) .of729_48
    (g := Row314JointCheap.book729_48[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_227) .of243_227
    (fg := Row314FootRank.b243_227[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2932133261020) (alpha := 7421703487488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1118 (z : Nat) :
    Floor LowDonors (18699069988426097458 + 47330370277129322496 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3962849508586) (alpha := 10030613004288)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1119 (z : Nat) :
    Floor LowDonors (2757290064217303134163762 + 6979147079584381377970176 * z) :=
  called_floor (f := ⟨470098, 419904⟩)
    (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9130405267799241) (alpha := 23110532361879552)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1120 (z : Nat) :
    Floor LowDonors (1147575075246279202650418 + 2904698108822600835661824 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b2187_2182) .of2187_2182
    (fg := Row314FootRank.b2187_2182[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 30400357650287394) (alpha := 76948221758275584)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1121 (z : Nat) :
    Floor LowDonors (322755489912953628840754 + 816946343106356485029888 * z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_386) .of729_386
    (fg := Row314FootRank.b729_386[9]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11400134118855568) (alpha := 28855583159353344)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1122 (z : Nat) :
    Floor LowDonors (1992317838965989147954 + 5042878661150348673024 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189586636) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1123 (z : Nat) :
    Floor LowDonors (226681496344572933362482 + 573767527668661893464064 * z) :=
  called_floor (f := ⟨470098, 419904⟩)
    (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114820681) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1126 (z : Nat) :
    Floor LowDonors (4080266934202366842691378 + 10327815498035914082353152 * z) :=
  called_floor (f := ⟨458578, 419904⟩)
    (gs := Row314JointCheap.book729_67) .of729_67
    (g := Row314JointCheap.book729_67[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172231037) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1128 (z : Nat) :
    Floor LowDonors (1813451970756581095956274 + 4590140221349295147712512 * z) :=
  called_floor (f := ⟨458578, 419904⟩)
    (gs := Row314JointCheap.book729_67) .of729_67
    (g := Row314JointCheap.book729_67[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409880453) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1132 (z : Nat) :
    Floor LowDonors (6296708231799649615666 + 15937986879685052596224 * z) :=
  called_floor (f := ⟨796114, 419904⟩)
    (gs := Row314JointCheap.book729_653) .of729_653
    (g := Row314JointCheap.book729_653[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 325792584556) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1135 (z : Nat) :
    Floor LowDonors (1574177057950223618866 + 3984496719921263149056 * z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431224) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1138 (z : Nat) :
    Floor LowDonors (340022244517514695728946 + 860651291502992840196096 * z) :=
  called_floor (f := ⟨458578, 419904⟩)
    (gs := Row314JointCheap.book729_67) .of729_67
    (g := Row314JointCheap.book729_67[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 93828264352765) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1143 (z : Nat) :
    Floor LowDonors (35861721101450473342258 + 90771815900706276114432 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7600089412572748) (alpha := 19237055439568896)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1144 (z : Nat) :
    Floor LowDonors (31877085423494906154802 + 80686058578405578768384 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 281484793058102) (alpha := 712483534798848)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1148 (z : Nat) :
    Floor LowDonors (2040133467104558471586610 + 5163907749017957041176576 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_83) .of243_83
    (fg := Row314FootRank.b243_83[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 432360642137433892) (alpha := 1094374709451030528)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1149 (z : Nat) :
    Floor LowDonors (15938542711751910849586 + 40343029289202789384192 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1688908758349090) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1151 (z : Nat) :
    Floor LowDonors (680044489034701228178482 + 1721302583005985680392192 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_573) .of729_573
    (fg := Row314FootRank.b729_573[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 72060107022889584) (alpha := 182395784908505088)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1157 (z : Nat) :
    Floor LowDonors (2098902743931230848306 + 5312662293228350865408 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449292) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1159 (z : Nat) :
    Floor LowDonors (1020066733550584584262450 + 2581953874508978520588288 * z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 36030053511392966) (alpha := 91197892454252544)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1164 (z : Nat) :
    Floor LowDonors (151120997563048212773170 + 382511685112441262309376 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279043626) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1173 (z : Nat) :
    Floor LowDonors (75560498781650314122034 + 191255842556220631154688 * z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b2187_747) .of2187_747
    (fg := Row314FootRank.b2187_747[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852700208) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1175 (z : Nat) :
    Floor LowDonors (10625695141169575526194 + 26895352859468526256128 * z) :=
  floor127_floor
    (footgs := Row314FootRank.b729_105) .of729_105
    (fg := Row314FootRank.b729_105[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 128106856929610044) (alpha := 324259173170675712)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1176 (z : Nat) :
    Floor LowDonors (85005561129356607063346 + 215162822875748210049024 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18015026755726412) (alpha := 45598946227126272)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1182 (z : Nat) :
    Floor LowDonors (67164887805896315621170 + 170005193383307227693056 * z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_189) .of243_189
    (fg := Row314FootRank.b243_189[24]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803599479) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1183 (z : Nat) :
    Floor LowDonors (302241995126683047613234 + 765023370224882524618752 * z) :=
  called_floor (f := ⟨377938, 419904⟩)
    (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_27) .of243_27
    (fg := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10675571410803725) (alpha := 27021597764222976)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1184 (z : Nat) :
    Floor LowDonors (226681496344798388195122 + 573767527668661893464064 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639523809) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1194 (z : Nat) :
    Floor LowDonors (537319102446874819265842 + 1360041547066457821544448 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_239) .of243_239
    (fg := Row314FootRank.b243_239[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 113872761715120700) (alpha := 288230376151711744)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1204 (z : Nat) :
    Floor LowDonors (402989326835501883100978 + 1020031160299843366158336 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803600574) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1206 (z : Nat) :
    Floor LowDonors (1074638204892787708463410 + 2720083094132915643088896 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_507) .of729_507
    (fg := Row314FootRank.b729_507[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901797167) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1213 (z : Nat) :
    Floor LowDonors (537319102447176375043378 + 1360041547066457821544448 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_131) .of243_131
    (fg := Row314FootRank.b243_131[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 113872761715184608) (alpha := 288230376151711744)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1216 (z : Nat) :
    Floor LowDonors (134329775611795098010930 + 340010386766614455386112 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28468190428796364) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1220 (z : Nat) :
    Floor LowDonors (3223914614684626054975282 + 8160249282398746929266688 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28468190428809996) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1223 (z : Nat) :
    Floor LowDonors (2417935961011558902828850 + 6120186961799060196950016 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21351142821590625) (alpha := 54043195528445952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1224 (z : Nat) :
    Floor LowDonors (680044489034561454154546 + 1721302583005985680392192 * z) :=
  floor127_floor
    (footgs := Row314FootRank.b243_104) .of243_104
    (fg := Row314FootRank.b243_104[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8198838843491529877) (alpha := 20752587082923245568)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1226 (z : Nat) :
    Floor LowDonors (805978653671004830120242 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21351142821603478) (alpha := 54043195528445952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1227 (z : Nat) :
    Floor LowDonors (4080266934210282631693618 + 10327815498035914082353152 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 864721284275114828) (alpha := 2188749418902061056)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1233 (z : Nat) :
    Floor LowDonors (67164887805897039641650 + 170005193383307227693056 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7117047607199036) (alpha := 18014398509481984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1234 (z : Nat) :
    Floor LowDonors (340022244517356367586098 + 860651291502992840196096 * z) :=
  floor127_floor
    (footgs := Row314FootRank.b243_104) .of243_104
    (fg := Row314FootRank.b243_104[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4099419421746676885) (alpha := 10376293541461622784)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1244 (z : Nat) :
    Floor LowDonors (4298552819578941317208370 + 10880332376531662572355584 * z) :=
  called_floor (f := ⟨5892562, 3779136⟩)
    (gs := Row314JointCheap.book6561_3669) .of6561_3669
    (g := Row314JointCheap.book6561_3669[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862523) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1245 (z : Nat) :
    Floor LowDonors (56670374086245352378162 + 143441881917165473366016 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409881356) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1250 (z : Nat) :
    Floor LowDonors (268659551223693772798258 + 680020773533228910772224 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7117047607201834) (alpha := 18014398509481984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1251 (z : Nat) :
    Floor LowDonors (170011122258675246206770 + 430325645751496420098048 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643532) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1257 (z : Nat) :
    Floor LowDonors (170011122258675335058226 + 430325645751496420098048 * z) :=
  floor127_floor
    (footgs := Row314FootRank.b729_719) .of729_719
    (fg := Row314FootRank.b729_719[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2049709710873304097) (alpha := 5188146770730811392)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1258 (z : Nat) :
    Floor LowDonors (906725985379601825977138 + 2295070110674647573856256 * z) :=
  called_floor (f := ⟨377938, 419904⟩)
    (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 32026714232395377) (alpha := 81064793292668928)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1268 (z : Nat) :
    Floor LowDonors (402989326835461586297650 + 1020031160299843366158336 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_72) .of729_72
    (fg := Row314FootRank.b729_72[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 85404571286405262) (alpha := 216172782113783808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1286 (z : Nat) :
    Floor LowDonors (3626903941518657462718258 + 9180280442698590295425024 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate0)
    (beta := 187656528705453) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1289 (z : Nat) :
    Floor LowDonors (8395610975737632138034 + 21250649172913403461632 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_25) .of81_25
    (fg := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799864) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1290 (z : Nat) :
    Floor LowDonors (805978653670813444028722 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21351142821598408) (alpha := 54043195528445952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1292 (z : Nat) :
    Floor LowDonors (1813451970831497784163378 + 4590140221349295147712512 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 192160285402032828) (alpha := 486388759756013568)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1293 (z : Nat) :
    Floor LowDonors (402989326834795528752946 + 1020031160299843366158336 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803594337) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1294 (z : Nat) :
    Floor LowDonors (604483990252194396164914 + 1530046740449765049237504 * z) :=
  called_floor (f := ⟨377938, 419904⟩)
    (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21351142821566065) (alpha := 54043195528445952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1295 (z : Nat) :
    Floor LowDonors (805978653669594688338226 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 21351142821566122) (alpha := 54043195528445952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1296 (z : Nat) :
    Floor LowDonors (1611957307339177871707954 + 4080124641199373464633344 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14234095214377313) (alpha := 36028797018963968)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1302 (z : Nat) :
    Floor LowDonors (75560498784604022279986 + 191255842556220631154688 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_383) .of729_383
    (fg := Row314FootRank.b729_383[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213201134) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1306 (z : Nat) :
    Floor LowDonors (2417935961107378178675506 + 6120186961799060196950016 * z) :=
  called_floor (f := ⟨377938, 419904⟩)
    (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_189) .of243_189
    (fg := Row314FootRank.b243_189[25]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 85404571289746961) (alpha := 216172782113783808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1308 (z : Nat) :
    Floor LowDonors (604483990252200205712434 + 1530046740449765049237504 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 64053428464698812) (alpha := 162129586585337856)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1315 (z : Nat) :
    Floor LowDonors (18890124695381224686898 + 47813960639055157788672 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279043668) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1318 (z : Nat) :
    Floor LowDonors (226681496344574696242738 + 573767527668661893464064 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279043668) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1320 (z : Nat) :
    Floor LowDonors (2417935961008803919133746 + 6120186961799060196950016 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 256213713858795580) (alpha := 648518346341351424)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1324 (z : Nat) :
    Floor LowDonors (2149276409787295222649650 + 5440166188265831286177792 * z) :=
  called_floor (f := ⟨470098, 419904⟩)
    (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_69) .of81_69
    (fg := Row314FootRank.b81_69[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7117047607194367) (alpha := 18014398509481984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1329 (z : Nat) :
    Floor LowDonors (2178599556911030932831282 + 5514387815967906273951744 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 230852715906676284) (alpha := 584325558976905216)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1331 (z : Nat) :
    Floor LowDonors (604483990252677349735474 + 1530046740449765049237504 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 64053428464749372) (alpha := 162129586585337856)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1334 (z : Nat) :
    Floor LowDonors (3148354115925413077810 + 7968993439842526298112 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_27) .of243_27
    (fg := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213179992) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1337 (z : Nat) :
    Floor LowDonors (432360642154560562 + 1094374709451030528 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 45814582204) (alpha := 115964116992)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1340 (z : Nat) :
    Floor LowDonors (1530100100328810216896818 + 3872930811763467780882432 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 40533810200394794) (alpha := 102597629011034112)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1341 (z : Nat) :
    Floor LowDonors (151120997563282115318578 + 382511685112441262309376 * z) :=
  called_floor (f := ⟨237970, 419904⟩)
    (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_184) .of243_184
    (fg := Row314FootRank.b243_184[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705399764) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1342 (z : Nat) :
    Floor LowDonors (4080266934208521482746162 + 10327815498035914082353152 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 108090160534342698) (alpha := 273593677362757632)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1344 (z : Nat) :
    Floor LowDonors (1360088978069507162821426 + 3442605166011971360784384 * z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_147) .of243_147
    (fg := Row314FootRank.b243_147[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 48040071348596754) (alpha := 121597189939003392)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1347 (z : Nat) :
    Floor LowDonors (4080266934208584083214130 + 10327815498035914082353152 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 36030053511448118) (alpha := 91197892454252544)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1348 (z : Nat) :
    Floor LowDonors (1147575075246146787703858 + 2904698108822600835661824 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 121601430601135548) (alpha := 307792887033102336)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1351 (z : Nat) :
    Floor LowDonors (4298552819577764933220658 + 10880332376531662572355584 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_452) .of729_452
    (fg := Row314FootRank.b729_452[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 113872761715193984) (alpha := 288230376151711744)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1357 (z : Nat) :
    Floor LowDonors (255016683388038630592306 + 645488468627244630147072 * z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_269) .of729_269
    (fg := Row314FootRank.b729_269[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13511270066793156) (alpha := 34199209670344704)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1358 (z : Nat) :
    Floor LowDonors (1074638204894425335694642 + 2720083094132915643088896 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_101) .of243_101
    (fg := Row314FootRank.b243_101[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 227745523430384600) (alpha := 576460752303423488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1362 (z : Nat) :
    Floor LowDonors (2720177956139026944047410 + 6885210332023942721568768 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 72060107022895466) (alpha := 182395784908505088)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1364 (z : Nat) :
    Floor LowDonors (13448145413040570159922 + 34039430962764853542912 * z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_328) .of729_328
    (fg := Row314FootRank.b729_328[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 475005588285677) (alpha := 1202315964973056)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1367 (z : Nat) :
    Floor LowDonors (4298552819577634160344114 + 10880332376531662572355584 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_348) .of729_348
    (fg := Row314FootRank.b729_348[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 455491046860762082) (alpha := 1152921504606846976)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1372 (z : Nat) :
    Floor LowDonors (37780249392305610264370 + 95627921278110315577344 * z) :=
  called_floor (f := ⟨495442, 419904⟩)
    (gs := Row314JointCheap.book729_131) .of729_131
    (g := Row314JointCheap.book729_131[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2606340676566) (alpha := 6597069766656)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1374 (z : Nat) :
    Floor LowDonors (805978653702052046081842 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_147) .of243_147
    (fg := Row314FootRank.b243_147[17]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7117047607475316) (alpha := 18014398509481984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1375 (z : Nat) :
    Floor LowDonors (56670374088479303193394 + 143441881917165473366016 * z) :=
  called_floor (f := ⟨470098, 419904⟩)
    (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528712905) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1376 (z : Nat) :
    Floor LowDonors (249039729872948072242 + 630359832643793584128 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2199099945782) (alpha := 5566277615616)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1382 (z : Nat) :
    Floor LowDonors (67164887805896747088946 + 170005193383307227693056 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_157) .of243_157
    (fg := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7117047607199005) (alpha := 18014398509481984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1384 (z : Nat) :
    Floor LowDonors (805978653670759709527858 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_206) .of243_206
    (fg := Row314FootRank.b243_206[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 42702285643193970) (alpha := 108086391056891904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1386 (z : Nat) :
    Floor LowDonors (191262512541010494394162 + 484116351470433472610304 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b2187_1587) .of2187_1587
    (fg := Row314FootRank.b2187_1587[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1688908758348981) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_1028
end CollatzConjecture.R201ReceiptsCalled4
