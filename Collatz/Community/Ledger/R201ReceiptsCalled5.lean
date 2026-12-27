-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R201ReceiptsCalledCore

namespace CollatzConjecture.R201ReceiptsCalled5
open CollatzConjecture.R201ReceiptsCalled (called_floor direct_floor floor127_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_1388 (z : Nat) :
    Floor LowDonors (226681496344899856797490 + 573767527668661893464064 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639524705) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1389 (z : Nat) :
    Floor LowDonors (3626903941518399037645618 + 9180280442698590295425024 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate5)
    (beta := 375313057410881) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1390 (z : Nat) :
    Floor LowDonors (2417935961012273980673842 + 6120186961799060196950016 * z) :=
  called_floor (f := ⟨526546, 419904⟩)
    (gs := Row314JointCheap.book729_185) .of729_185
    (g := Row314JointCheap.book729_185[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803904) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1391 (z : Nat) :
    Floor LowDonors (1813451970759205581628210 + 4590140221349295147712512 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 384320570788744942) (alpha := 972777519512027136)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1392 (z : Nat) :
    Floor LowDonors (1813451970759198617014066 + 4590140221349295147712512 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16013357116197644) (alpha := 40532396646334464)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1396 (z : Nat) :
    Floor LowDonors (14167593521556313614130 + 35860470479291368341504 * z) :=
  called_floor (f := ⟨447634, 419904⟩)
    (gs := Row314JointCheap.book729_48) .of729_48
    (g := Row314JointCheap.book729_48[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 93828264352720) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1398 (z : Nat) :
    Floor LowDonors (805978653670807368422194 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_7) .of243_7
    (fg := Row314FootRank.b243_7[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28468190428797663) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1400 (z : Nat) :
    Floor LowDonors (4080266934208462636065586 + 10327815498035914082353152 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate12)
    (beta := 52778398698407) (alpha := 133590662774784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1401 (z : Nat) :
    Floor LowDonors (21251390282336547689266 + 53790705718937052512256 * z) :=
  called_floor (f := ⟨377938, 419904⟩)
    (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b2187_21) .of2187_21
    (fg := Row314FootRank.b2187_21[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821841) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1410 (z : Nat) :
    Floor LowDonors (1020066733552155488473906 + 2581953874508978520588288 * z) :=
  called_floor (f := ⟨237970, 419904⟩)
    (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_86) .of729_86
    (fg := Row314FootRank.b729_86[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 36030053511448453) (alpha := 91197892454252544)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1411 (z : Nat) :
    Floor LowDonors (33582443902951529350450 + 85002596691653613846528 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_325) .of729_325
    (fg := Row314FootRank.b729_325[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7117047607199674) (alpha := 18014398509481984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1424 (z : Nat) :
    Floor LowDonors (1813451970759844231959346 + 4590140221349295147712512 * z) :=
  called_floor (f := ⟨377938, 419904⟩)
    (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_42) .of81_42
    (fg := Row314FootRank.b81_42[36]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 64053428464813381) (alpha := 162129586585337856)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1426 (z : Nat) :
    Floor LowDonors (3873065878956835506917170 + 9803356117276277820358656 * z) :=
  called_floor (f := ⟨485650, 419904⟩)
    (gs := Row314JointCheap.book729_114) .of729_114
    (g := Row314JointCheap.book729_114[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 34200402356578998) (alpha := 86566749478060032)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1428 (z : Nat) :
    Floor LowDonors (3223914614684177887235890 + 8160249282398746929266688 * z) :=
  called_floor (f := ⟨495442, 419904⟩)
    (gs := Row314JointCheap.book729_131) .of729_131
    (g := Row314JointCheap.book729_131[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737725046) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1431 (z : Nat) :
    Floor LowDonors (134329775611840346946610 + 340010386766614455386112 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b2187_20) .of2187_20
    (fg := Row314FootRank.b2187_20[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14234095214402976) (alpha := 36028797018963968)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1440 (z : Nat) :
    Floor LowDonors (1360088978068725274939186 + 3442605166011971360784384 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12010017837142284) (alpha := 30399297484750848)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1441 (z : Nat) :
    Floor LowDonors (3442725225736458427404082 + 8714094326467802506985472 * z) :=
  called_floor (f := ⟨796114, 419904⟩)
    (gs := Row314JointCheap.book729_653) .of729_653
    (g := Row314JointCheap.book729_653[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 325792584556) (alpha := 824633720832)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1443 (z : Nat) :
    Floor LowDonors (968266469738380113727282 + 2450839029319069455089664 * z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 51300603534824588) (alpha := 129850124217090048)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1444 (z : Nat) :
    Floor LowDonors (604483990252766171112754 + 1530046740449765049237504 * z) :=
  called_floor (f := ⟨427474, 419904⟩)
    (gs := Row314JointCheap.book729_13) .of729_13
    (g := Row314JointCheap.book729_13[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_0) .of243_0
    (fg := Row314FootRank.b243_0[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819761855) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1448 (z : Nat) :
    Floor LowDonors (268659551223451657667890 + 680020773533228910772224 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_47) .of729_47
    (fg := Row314FootRank.b729_47[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 56936380857563369) (alpha := 144115188075855872)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1451 (z : Nat) :
    Floor LowDonors (151120997563191707095858 + 382511685112441262309376 * z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b6561_1271) .of6561_1271
    (fg := Row314FootRank.b6561_1271[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705396570) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1455 (z : Nat) :
    Floor LowDonors (100747331708791519761202 + 255007790074960841539584 * z) :=
  called_floor (f := ⟨377938, 419904⟩)
    (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_184) .of243_184
    (fg := Row314FootRank.b243_184[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803597609) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1456 (z : Nat) :
    Floor LowDonors (510033366775757158649650 + 1290976937254489260294144 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4503756688928225) (alpha := 11399736556781568)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1457 (z : Nat) :
    Floor LowDonors (151120997563189374996274 + 382511685112441262309376 * z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558094732) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1458 (z : Nat) :
    Floor LowDonors (201494663417585485889074 + 510015580149921683079168 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3558523803597652) (alpha := 9007199254740992)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1462 (z : Nat) :
    Floor LowDonors (59098295272117077298 + 149587343098087735296 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12524561409868) (alpha := 31701690482688)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1470 (z : Nat) :
    Floor LowDonors (302241995126380469560114 + 765023370224882524618752 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_7) .of243_7
    (fg := Row314FootRank.b243_7[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 64053428464758229) (alpha := 162129586585337856)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1471 (z : Nat) :
    Floor LowDonors (226681496344787477123890 + 573767527668661893464064 * z) :=
  called_floor (f := ⟨377938, 419904⟩)
    (gs := Row314JointCheap.book729_656) .of729_656
    (g := Row314JointCheap.book729_656[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b2187_1618) .of2187_1618
    (fg := Row314FootRank.b2187_1618[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558094853) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1475 (z : Nat) :
    Floor LowDonors (537319102446898495497010 + 1360041547066457821544448 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_7) .of243_7
    (fg := Row314FootRank.b243_7[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 113872761715125717) (alpha := 288230376151711744)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1477 (z : Nat) :
    Floor LowDonors (42502780564646402073394 + 107581411437874105024512 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9007513377856444) (alpha := 22799473113563136)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1479 (z : Nat) :
    Floor LowDonors (453362992689562470286642 + 1147535055337323786928128 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_27) .of243_27
    (fg := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 96080142697135600) (alpha := 243194379878006784)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1486 (z : Nat) :
    Floor LowDonors (332052973161475177522 + 840479776858391445504 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b2187_492) .of2187_492
    (fg := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 35185599132269) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1487 (z : Nat) :
    Floor LowDonors (805978653670756878372658 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b59049_41082) .of59049_41082
    (fg := Row314FootRank.b59049_41082[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 42702285643193820) (alpha := 108086391056891904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1488 (z : Nat) :
    Floor LowDonors (21251390282334411360562 + 53790705718937052512256 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b2187_492) .of2187_492
    (fg := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 35185599132269) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1490 (z : Nat) :
    Floor LowDonors (2417935961012270626906930 + 6120186961799060196950016 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_189) .of243_189
    (fg := Row314FootRank.b243_189[25]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 512427427718325852) (alpha := 1297036692682702848)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1492 (z : Nat) :
    Floor LowDonors (340022244517371827403058 + 860651291502992840196096 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_132) .of729_132
    (fg := Row314FootRank.b729_132[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9007513377861759) (alpha := 22799473113563136)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1493 (z : Nat) :
    Floor LowDonors (765050050164086360999218 + 1936465405881733890441216 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 162135240801511628) (alpha := 410390516044136448)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1495 (z : Nat) :
    Floor LowDonors (1360088978069663939001394 + 3442605166011971360784384 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_157) .of243_157
    (fg := Row314FootRank.b243_157[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 144120214045806877) (alpha := 364791569817010176)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1497 (z : Nat) :
    Floor LowDonors (2417935961012736443254066 + 6120186961799060196950016 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_201) .of243_201
    (fg := Row314FootRank.b243_201[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 512427427718424572) (alpha := 1297036692682702848)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1499 (z : Nat) :
    Floor LowDonors (4298552819579098125457714 + 10880332376531662572355584 * z) :=
  called_floor (f := ⟨14828626, 11337408⟩)
    (gs := Row314JointCheap.book19683_6061) .of19683_6061
    (g := Row314JointCheap.book19683_6061[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_459) .of729_459
    (fg := Row314FootRank.b729_459[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431263) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1500 (z : Nat) :
    Floor LowDonors (226681496345013562344754 + 573767527668661893464064 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 48040071348617036) (alpha := 121597189939003392)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1503 (z : Nat) :
    Floor LowDonors (302241995126684924497714 + 765023370224882524618752 * z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_189) .of243_189
    (fg := Row314FootRank.b243_189[24]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16013357116205687) (alpha := 40532396646334464)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1506 (z : Nat) :
    Floor LowDonors (1611957307342336661850418 + 4080124641199373464633344 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_507) .of729_507
    (fg := Row314FootRank.b729_507[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852700975) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1508 (z : Nat) :
    Floor LowDonors (33582443903202321971506 + 85002596691653613846528 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950906602) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1509 (z : Nat) :
    Floor LowDonors (56670374086653837804850 + 143441881917165473366016 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12010017837239124) (alpha := 30399297484750848)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1511 (z : Nat) :
    Floor LowDonors (127508341699059381079858 + 322744234313622315073536 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1125939172277268) (alpha := 2849934139195392)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1519 (z : Nat) :
    Floor LowDonors (95631256270366972084018 + 242058175735216736305152 * z) :=
  floor127_floor
    (footgs := Row314FootRank.b729_105) .of729_105
    (fg := Row314FootRank.b729_105[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1152961712364570940) (alpha := 2918332558536081408)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1523 (z : Nat) :
    Floor LowDonors (113340748172287687752754 + 286883763834330946732032 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12010017837131042) (alpha := 30399297484750848)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1524 (z : Nat) :
    Floor LowDonors (63754170846911824536370 + 161372117156811157536768 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_238) .of729_238
    (fg := Row314FootRank.b729_238[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13511270066772422) (alpha := 34199209670344704)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1526 (z : Nat) :
    Floor LowDonors (747119189612839009330 + 1891079497931380752384 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 79167598047556) (alpha := 200385994162176)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1530 (z : Nat) :
    Floor LowDonors (805978653670207212392242 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7117047607194116) (alpha := 18014398509481984)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1537 (z : Nat) :
    Floor LowDonors (573787537622650185486130 + 1452349054411300417830912 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_157) .of243_157
    (fg := Row314FootRank.b243_157[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5066726275043577) (alpha := 12824703626379264)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1538 (z : Nat) :
    Floor LowDonors (113340748172377322126386 + 286883763834330946732032 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12010017837140540) (alpha := 30399297484750848)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1539 (z : Nat) :
    Floor LowDonors (402989326835117995643698 + 1020031160299843366158336 * z) :=
  called_floor (f := ⟨517906, 419904⟩)
    (gs := Row314JointCheap.book729_170) .of729_170
    (g := Row314JointCheap.book729_170[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_87) .of729_87
    (fg := Row314FootRank.b729_87[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14234095214388740) (alpha := 36028797018963968)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1540 (z : Nat) :
    Floor LowDonors (95631256270442222028082 + 242058175735216736305152 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20266905100174420) (alpha := 51298814505517056)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1542 (z : Nat) :
    Floor LowDonors (1208967980505532561589554 + 3060093480899530098475008 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_23) .of243_23
    (fg := Row314FootRank.b243_23[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 256213713859035186) (alpha := 648518346341351424)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1543 (z : Nat) :
    Floor LowDonors (85005561129295232337202 + 215162822875748210049024 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b2187_492) .of2187_492
    (fg := Row314FootRank.b2187_492[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18015026755713405) (alpha := 45598946227126272)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1545 (z : Nat) :
    Floor LowDonors (191262512540914259802418 + 484116351470433472610304 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5066726275044394) (alpha := 12824703626379264)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1550 (z : Nat) :
    Floor LowDonors (4080266934206176814925106 + 10327815498035914082353152 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 864721284274244692) (alpha := 2188749418902061056)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1551 (z : Nat) :
    Floor LowDonors (1208967980505533393457970 + 3060093480899530098475008 * z) :=
  called_floor (f := ⟨237970, 419904⟩)
    (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_33) .of243_33
    (fg := Row314FootRank.b243_33[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 42702285643172560) (alpha := 108086391056891904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1552 (z : Nat) :
    Floor LowDonors (25186832927198626959154 + 63751947518740210384896 * z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_255) .of729_255
    (fg := Row314FootRank.b729_255[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349142) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1554 (z : Nat) :
    Floor LowDonors (680044489034362803140914 + 1721302583005985680392192 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 18015026755713430) (alpha := 45598946227126272)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1555 (z : Nat) :
    Floor LowDonors (1813451970758300801077042 + 4590140221349295147712512 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16013357116189716) (alpha := 40532396646334464)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1556 (z : Nat) :
    Floor LowDonors (75560498781595757067826 + 191255842556220631154688 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[15]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349140) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1559 (z : Nat) :
    Floor LowDonors (2417935961011064608359730 + 6120186961799060196950016 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_7) .of243_7
    (fg := Row314FootRank.b243_7[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 512427427718070264) (alpha := 1297036692682702848)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1560 (z : Nat) :
    Floor LowDonors (1328211892645048230706 + 3361919107433565782016 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 281484793057980) (alpha := 712483534798848)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1563 (z : Nat) :
    Floor LowDonors (75560498781584268950578 + 191255842556220631154688 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558093628) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1564 (z : Nat) :
    Floor LowDonors (484133234869115616459826 + 1225419514659534727544832 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 51300603534816700) (alpha := 129850124217090048)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1566 (z : Nat) :
    Floor LowDonors (2040133467103087577234482 + 5163907749017957041176576 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 216180321068561084) (alpha := 547187354725515264)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1567 (z : Nat) :
    Floor LowDonors (1020066733551543790740274 + 2581953874508978520588288 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 216180321068561084) (alpha := 547187354725515264)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1572 (z : Nat) :
    Floor LowDonors (3060200200656154545524530 + 7745861623526935561764864 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27022540133583585) (alpha := 68398419340689408)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1573 (z : Nat) :
    Floor LowDonors (726199852304146023392050 + 1838129271989302091317248 * z) :=
  floor127_floor
    (footgs := Row314FootRank.b243_104) .of243_104
    (fg := Row314FootRank.b243_104[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8755303003281081493) (alpha := 22161087866383368192)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1574 (z : Nat) :
    Floor LowDonors (3442725225738172070069554 + 8714094326467802506985472 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 729608583606756436) (alpha := 1846757322198614016)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1575 (z : Nat) :
    Floor LowDonors (134329775611792722895666 + 340010386766614455386112 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate5)
    (beta := 13900483607809) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1576 (z : Nat) :
    Floor LowDonors (805978653670764541084978 + 2040062320599686732316672 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 170809142572776908) (alpha := 432345564227567616)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1579 (z : Nat) :
    Floor LowDonors (4298552819577411285012274 + 10880332376531662572355584 * z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_200) .of243_200
    (fg := Row314FootRank.b243_200[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 227745523430369232) (alpha := 576460752303423488)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1580 (z : Nat) :
    Floor LowDonors (3442725225738188434146610 + 8714094326467802506985472 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_218) .of729_218
    (fg := Row314FootRank.b729_218[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 729608583606759904) (alpha := 1846757322198614016)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1582 (z : Nat) :
    Floor LowDonors (42502780564669353304882 + 107581411437874105024512 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_28) .of81_28
    (fg := Row314FootRank.b81_28[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9007513377861308) (alpha := 22799473113563136)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1583 (z : Nat) :
    Floor LowDonors (85005561129338702363698 + 215162822875748210049024 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9007513377861308) (alpha := 22799473113563136)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1587 (z : Nat) :
    Floor LowDonors (1020066733552064402432818 + 2581953874508978520588288 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_25) .of81_25
    (fg := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 216180321068671416) (alpha := 547187354725515264)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1589 (z : Nat) :
    Floor LowDonors (255016683388015943320882 + 645488468627244630147072 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 54045080267167820) (alpha := 136796838681378816)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1592 (z : Nat) :
    Floor LowDonors (56670374086226025025330 + 143441881917165473366016 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409881185) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1595 (z : Nat) :
    Floor LowDonors (242066617434719164269874 + 612709757329767363772416 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_25) .of81_25
    (fg := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 51300603534850896) (alpha := 129850124217090048)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1596 (z : Nat) :
    Floor LowDonors (3626903941518467844181810 + 9180280442698590295425024 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_314) .of729_314
    (fg := Row314FootRank.b729_314[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 32026714232395912) (alpha := 81064793292668928)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1597 (z : Nat) :
    Floor LowDonors (9573923834088027116338 + 24233149581890213117952 * z) :=
  called_floor (f := ⟨237970, 419904⟩)
    (gs := Row314JointCheap.book729_413) .of729_413
    (g := Row314JointCheap.book729_413[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_184) .of243_184
    (fg := Row314FootRank.b243_184[13]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 338163158066644) (alpha := 855945643032576)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1598 (z : Nat) :
    Floor LowDonors (510033366776034542716210 + 1290976937254489260294144 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 108090160534336204) (alpha := 273593677362757632)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1604 (z : Nat) :
    Floor LowDonors (67164887805897032022322 + 170005193383307227693056 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b2187_805) .of2187_805
    (fg := Row314FootRank.b2187_805[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1779261901799758) (alpha := 4503599627370496)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1605 (z : Nat) :
    Floor LowDonors (268659551223588114911026 + 680020773533228910772224 * z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_189) .of243_189
    (fg := Row314FootRank.b243_189[24]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 14234095214398071) (alpha := 36028797018963968)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1608 (z : Nat) :
    Floor LowDonors (1813451970759220158478642 + 4590140221349295147712512 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_7) .of243_7
    (fg := Row314FootRank.b243_7[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 48040071348593503) (alpha := 121597189939003392)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1610 (z : Nat) :
    Floor LowDonors (1813451970759219945049906 + 4590140221349295147712512 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_77) .of243_77
    (fg := Row314FootRank.b243_77[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 16013357116197832) (alpha := 40532396646334464)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1613 (z : Nat) :
    Floor LowDonors (2582043919303655532957490 + 6535570744850851880239104 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 22800268237711372) (alpha := 57711166318706688)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1616 (z : Nat) :
    Floor LowDonors (1813451970759304119286834 + 4590140221349295147712512 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_25) .of81_25
    (fg := Row314FootRank.b81_25[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 192160285394382912) (alpha := 486388759756013568)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1617 (z : Nat) :
    Floor LowDonors (860681306434591655409970 + 2178523581616950626746368 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 22800268237712426) (alpha := 57711166318706688)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1623 (z : Nat) :
    Floor LowDonors (22693745384504822561842 + 57441539749665690353664 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2404715790696124) (alpha := 6086724572676096)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1627 (z : Nat) :
    Floor LowDonors (226681496344903248739378 + 573767527668661893464064 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_130) .of243_130
    (fg := Row314FootRank.b243_130[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 24020035674296828) (alpha := 60798594969501696)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1629 (z : Nat) :
    Floor LowDonors (18890124695408592801586 + 47813960639055157788672 * z) :=
  called_floor (f := ⟨542098, 419904⟩)
    (gs := Row314JointCheap.book729_212) .of729_212
    (g := Row314JointCheap.book729_212[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_22) .of243_22
    (fg := Row314FootRank.b243_22[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762366) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1631 (z : Nat) :
    Floor LowDonors (484133234869436933700658 + 1225419514659534727544832 * z) :=
  called_floor (f := ⟨546706, 419904⟩)
    (gs := Row314JointCheap.book729_220) .of729_220
    (g := Row314JointCheap.book729_220[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 51300603534850748) (alpha := 129850124217090048)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1632 (z : Nat) :
    Floor LowDonors (1530100100328095766698290 + 3872930811763467780882432 * z) :=
  called_floor (f := ⟨5892562, 3779136⟩)
    (gs := Row314JointCheap.book6561_3669) .of6561_3669
    (g := Row314JointCheap.book6561_3669[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 39583799023803) (alpha := 100192997081088)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1633 (z : Nat) :
    Floor LowDonors (1530100100328096532976434 + 3872930811763467780882432 * z) :=
  called_floor (f := ⟨470098, 419904⟩)
    (gs := Row314JointCheap.book729_87) .of729_87
    (g := Row314JointCheap.book729_87[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5066726275046985) (alpha := 12824703626379264)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1634 (z : Nat) :
    Floor LowDonors (23907814067626522412338 + 60514543933804184076288 * z) :=
  called_floor (f := ⟨463762, 419904⟩)
    (gs := Row314JointCheap.book729_76) .of729_76
    (g := Row314JointCheap.book729_76[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_64) .of81_64
    (fg := Row314FootRank.b81_64[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5066726275046988) (alpha := 12824703626379264)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1635 (z : Nat) :
    Floor LowDonors (127508341694008009577266 + 322744234313622315073536 * z) :=
  floor127_floor
    (footgs := Row314FootRank.b729_719) .of729_719
    (fg := Row314FootRank.b729_719[18]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1537282283154996257) (alpha := 3891110078048108544)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1643 (z : Nat) :
    Floor LowDonors (2040133467104129891312434 + 5163907749017957041176576 * z) :=
  called_floor (f := ⟨735634, 419904⟩)
    (gs := Row314JointCheap.book729_548) .of729_548
    (g := Row314JointCheap.book729_548[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_27) .of243_27
    (fg := Row314FootRank.b243_27[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 432360642137343064) (alpha := 1094374709451030528)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1645 (z : Nat) :
    Floor LowDonors (3060200200656342987214642 + 7745861623526935561764864 * z) :=
  called_floor (f := ⟨345682, 419904⟩)
    (gs := Row314JointCheap.book729_600) .of729_600
    (g := Row314JointCheap.book729_600[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b81_73) .of81_73
    (fg := Row314FootRank.b81_73[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27022540133585249) (alpha := 68398419340689408)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1651 (z : Nat) :
    Floor LowDonors (3626903941518773426835250 + 9180280442698590295425024 * z) :=
  direct_floor (donor := Row314DirectSupport.Donors.gate0)
    (beta := 187656528705459) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1652 (z : Nat) :
    Floor LowDonors (3223914614683354186813234 + 8160249282398746929266688 * z) :=
  called_floor (f := ⟨205714, 419904⟩)
    (gs := Row314JointCheap.book729_357) .of729_357
    (g := Row314JointCheap.book729_357[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b243_223) .of243_223
    (fg := Row314FootRank.b243_223[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 28468190428798765) (alpha := 72057594037927936)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_1654 (z : Nat) :
    Floor LowDonors (7969271355876208752946 + 20171514644601394692096 * z) :=
  called_floor (f := ⟨471826, 419904⟩)
    (gs := Row314JointCheap.book729_90) .of729_90
    (g := Row314JointCheap.book729_90[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (footgs := Row314FootRank.b729_491) .of729_491
    (fg := Row314FootRank.b729_491[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 211113594793642) (alpha := 534362651099136)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_1388
end CollatzConjecture.R201ReceiptsCalled5
